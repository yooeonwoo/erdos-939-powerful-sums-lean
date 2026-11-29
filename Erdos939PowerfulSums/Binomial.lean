module

public import Erdos939PowerfulSums.Powerful
import Mathlib.Tactic

namespace Erdos939
open Finset

private def odds (n : ℕ) := (range n).filter fun j => j % 2 = 1

private theorem cardOdds (n : ℕ) : (odds n).card = n/2 := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    unfold odds at ih ⊢
    by_cases h : n % 2 = 1 <;> simp [range_add_one, filter_insert, h, ih] <;> omega

private theorem binomial (r X Y : ℕ) (h : Y ≤ X) :
    (X-Y)^r + ∑ j ∈ odds (r+1), 2*r.choose j*Y^j*X^(r-j) = (X+Y)^r := by
  zify [h]
  unfold odds
  rw [add_comm (X : ℤ) Y, add_pow, sub_eq_neg_add, add_pow, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j % 2 = 1
  · rw [ite_eq_left hj, (Nat.odd_iff.mpr hj).neg_pow]; ring
  · rw [ite_eq_right hj, (Nat.even_iff.mpr (show j % 2 = 0 by omega)).neg_pow]; ring

private theorem digitLess {x a b i j : ℕ} (hx : 0 < x) (ha : a < x) (hb : 0 < b)
    (h : i < j) : a*x^i < b*x^j := calc
  a*x^i < x*x^i := Nat.mul_lt_mul_of_pos_right ha (pow_pos hx _)
  _ = x^(i+1) := by rw [pow_succ, mul_comm]
  _ ≤ x^j := Nat.pow_le_pow_right hx h
  _ ≤ b*x^j := Nat.le_mul_of_pos_left _ hb

private theorem witness (r : ℕ) (hr : 6 ≤ r) (N : ℕ) :
    ∃ S ∈ Erdos939Sums r, N < ∑ s ∈ S, s := by
  classical
  let O := odds (r+1)
  have h1 : 1 ∈ O := by simp [O, odds]; omega
  let k := r / 2 - 2
  have hk : 0 < k := by dsimp [k]; omega
  let I := (range k).disjSum (O.erase 1)
  let M := ∑ i ∈ range k, (i+1)
  have hM : 0 < M := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hk, by decide⟩
  let j : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 1) id
  let c : ℕ ⊕ ℕ → ℕ := Sum.elim (fun i => 2*r*(i+1)) (fun d => 2*r.choose d*M^d)
  have hj (i) (hi : i ∈ I) : 0 < j i ∧ j i ≤ r := by
    cases i with
    | inl i => change 0 < 1 ∧ 1 ≤ r; omega
    | inr d =>
      have hd : d ∈ O := (mem_erase.mp (inr_mem_disjSum.mp hi)).2
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      change 0 < d ∧ d ≤ r
      simp only [mem_range] at h₁
      omega
  have hc (i) (hi : i ∈ I) : 0 < c i := by
    cases i with
    | inl i => change 0 < 2*r*(i+1); positivity
    | inr d =>
      have := Nat.choose_pos (hj _ hi).2
      change 0 < 2*r.choose d*M^d
      positivity
  let B := 2 * ∏ i ∈ I, c i
  have hB : 1 < B := by have := prod_pos hc; dsimp [B]; omega
  have hcB (i) (hi : i ∈ I) : c i ∣ B := dvd_mul_of_dvd_right (dvd_prod_of_mem c hi) 2
  let Y := M*B^r
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hBY : B ∣ Y := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : r ≠ 0)) _
  let a (i) := c i * (B ^ j i)^r
  let L := N + Y + I.sup a + 1
  let q := 1 + L*Y
  let X := q^r
  have hLX : L < X := by
    have hL := Nat.le_mul_of_pos_right L hY
    have hq := Nat.le_self_pow (by omega : r ≠ 0) q
    dsimp [X,q] at *
    omega
  have hYX : Y < X := by dsimp [L] at hLX; omega
  have hx : 0 < X := by omega
  let v (i) := a i * X^(r-j i)
  let A := (X-Y)^r
  let S := insert A (I.image v)
  have hxa : X.Coprime Y := by
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_add_mul_right_left 1 Y L).mpr (Nat.coprime_one_left _)
  have hay : A.Coprime Y := ((Nat.coprime_sub_self_left hYX.le).mpr hxa).pow_left _
  have hax : A.Coprime X := ((Nat.coprime_self_sub_left hYX.le).mpr hxa.symm).pow_left _
  have hab := hay.of_dvd_right hBY
  have hvpos (i) (hi : i ∈ I) : 0 < a i := by
    have := hc i hi
    dsimp [a]
    positivity
  have hBj (i) (hi : i ∈ I) : B ∣ B^(j i) := dvd_pow_self _ (hj i hi).1.ne'
  have hBn : A ∉ I.image v := by
    rintro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have hBa : B ∣ a i := dvd_mul_of_dvd_right ((hBj i hi).pow (by omega : r ≠ 0)) _
    have hd : B ∣ A := e ▸ dvd_mul_of_dvd_left hBa _
    have := hab.symm.eq_one_of_dvd hd
    omega
  have hlt (i) (hi : i ∈ I) : a i < X := by
    have := le_sup (f := a) hi
    dsimp [L] at hLX
    omega
  have inj : Set.InjOn v (I : Set (ℕ ⊕ ℕ)) := by
    intro i hi l hl e
    have ej : j i = j l := by
      rcases lt_trichotomy (j i) (j l) with h | h | h
      · have := digitLess hx (hlt l hl) (hvpos i hi) (show r-j l < r-j i by have := hj l hl; omega)
        exact False.elim (this.ne e.symm)
      · exact h
      · have := digitLess hx (hlt i hi) (hvpos l hl) (show r-j i < r-j l by have := hj i hi; omega)
        exact False.elim (this.ne e)
    have ea : a i = a l := by
      change a i * X^(r-j i) = a l * X^(r-j l) at e
      rw [ej] at e
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hx _) e
    have ec : c i = c l := by
      dsimp only [a] at ea
      rw [ej] at ea
      exact Nat.eq_of_mul_eq_mul_right (by positivity) ea
    cases i with
    | inl i =>
      cases l with
      | inl l =>
        change 2*r*(i+1) = 2*r*(l+1) at ec
        have := Nat.eq_of_mul_eq_mul_left (by positivity) ec
        congr 1; omega
      | inr d =>
        have hd := (mem_erase.mp (inr_mem_disjSum.mp hl)).1
        exact False.elim (hd ej.symm)
    | inr d =>
      cases l with
      | inl l =>
        have hd := (mem_erase.mp (inr_mem_disjSum.mp hi)).1
        exact False.elim (hd ej)
      | inr l => exact congrArg Sum.inr ej
  have sumV : ∑ i ∈ I, v i = ∑ d ∈ O, 2*r.choose d*Y^d*X^(r-d) := by
    rw [sum_disjSum, ← sum_erase_add _ _ h1, add_comm]
    congr 1
    · apply sum_congr rfl
      intro d _
      change 2*r.choose d*M^d*(B^d)^r*X^(r-d) = _
      dsimp [Y]
      rw [mul_pow M (B^r), pow_right_comm B d r]
      ring
    · change (∑ i ∈ range k, 2*r*(i+1)*(B^1)^r*X^(r-1)) = _
      simp only [pow_one, Nat.choose_one_right]
      dsimp [Y,M]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
  have hsum : ∑ s ∈ S, s = (X+Y)^r := by
    rw [sum_insert hBn, sum_image inj, sumV]
    exact binomial r X Y hYX.le
  have hzero : Sum.inl (0 : ℕ) ∈ I := by simpa [I] using hk
  have hvfull (i) (hi : i ∈ I) : r.Full (v i) := by
    apply fullMul (fullScaled _ _ _ ((hcB i hi).trans (hBj i hi)))
    change r.Full ((q^r)^(r-j i))
    rw [pow_right_comm]
    exact fullPow _ _
  refine ⟨S, ⟨?_, ?_, hsum ▸ fullPow r (X+Y), ?_⟩, ?_⟩
  · rw [show S.card = (I.image v).card + 1 from card_insert_of_notMem hBn,
      card_image_of_injOn inj, card_disjSum, card_range, card_erase_of_mem h1]
    have := cardOdds (r+1)
    change k + ( (odds (r+1)).card - 1 ) + 1 = r-2
    dsimp [k]
    omega
  · apply coprimeFinset (a := A) (b := v (.inl 0)) (mem_insert_self ..) (mem_insert_of_mem (mem_image_of_mem v hzero))
    exact ((hab.of_dvd_right (hcB _ hzero)).mul_right ((hab.pow_right _).pow_right _)).mul_right (hax.pow_right _)
  · intro s hs
    rcases mem_insert.mp hs with rfl | h
    · exact ⟨pow_pos (by omega : 0 < X-Y) _,fullPow r (X-Y)⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨Nat.mul_pos (hvpos i hi) (pow_pos hx _), hvfull i hi⟩
  · rw [hsum]
    have := Nat.le_self_pow (by omega : r ≠ 0) (X+Y)
    dsimp [L] at hLX
    omega

public theorem abundantSums : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr hf
  obtain ⟨N,hN⟩ := (hf.image (fun S => ∑ s ∈ S, s)).bddAbove
  obtain ⟨S,hS,h⟩ := witness r hr N
  exact h.not_ge (hN ⟨S,hS,rfl⟩)

end Erdos939

