module

public import Erdos939PowerfulSums.Powerful
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int

namespace Erdos939

private structure Primitive (x y z : ℤ) : Prop where
  eqn : x^3 + y^3 = 1944 * z^3
  common : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → False
  x3 : ¬ (3 : ℤ) ∣ x
  y3 : ¬ (3 : ℤ) ∣ y

private theorem doublePoint {x y z : ℤ} (h : Primitive x y z) :
    Primitive (x * (x^3 + 2*y^3)) (-y * (2*x^3 + y^3)) (z * (x^3-y^3)) := by
  have h3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have e := h.eqn
  have hx : ¬ (3 : ℤ) ∣ x^3 := fun hd => h.x3 (h3.dvd_of_dvd_pow hd)
  have hy : ¬ (3 : ℤ) ∣ y^3 := fun hd => h.y3 (h3.dvd_of_dvd_pow hd)
  have hA : ¬ (3 : ℤ) ∣ x^3 + 2*y^3 := by omega
  have hB : ¬ (3 : ℤ) ∣ 2*x^3 + y^3 := by omega
  refine ⟨?_, ?_, fun hd => (h3.dvd_mul.mp hd).elim h.x3 hA, ?_⟩
  · calc
      _ = (x^3 + y^3) * (x^3 - y^3)^3 := by ring
      _ = _ := by rw [e]; ring
  · intro p hp hu hv
    have pr := Nat.prime_iff_prime_int.mp hp
    rw [neg_mul, dvd_neg] at hv
    rcases pr.dvd_mul.mp hu with px | pa <;> rcases pr.dvd_mul.mp hv with py | pb
    · exact h.common p hp px py
    · have hx' : (p : ℤ) ∣ 2*x^3 := dvd_mul_of_dvd_right (px.pow (by decide : 3 ≠ 0)) _
      exact h.common p hp px (pr.dvd_of_dvd_pow ((dvd_add_right hx').mp pb))
    · have hy' : (p : ℤ) ∣ 2*y^3 := dvd_mul_of_dvd_right (py.pow (by decide : 3 ≠ 0)) _
      exact h.common p hp (pr.dvd_of_dvd_pow ((dvd_add_left hy').mp pa)) py
    · have hl : (p : ℤ) ∣ 3*x^3 := by
        convert dvd_sub (dvd_mul_of_dvd_right pb (2 : ℤ)) pa using 1; ring
      rcases pr.dvd_mul.mp hl with p3 | px
      · have pp : p ∣ 3 := by exact_mod_cast p3
        have pe : p = 3 := (Nat.dvd_prime Nat.prime_three).mp pp |>.resolve_left hp.ne_one
        subst p
        exact hA pa
      · have px' := pr.dvd_of_dvd_pow px
        have d : (p : ℤ) ∣ 2*x^3 := dvd_mul_of_dvd_right px _
        exact h.common p hp px' (pr.dvd_of_dvd_pow ((dvd_add_right d).mp pb))
  · rw [neg_mul, dvd_neg]
    exact fun hd => (h3.dvd_mul.mp hd).elim h.y3 hB

private theorem points (n : ℕ) : ∃ x y z : ℤ, Primitive x y z ∧ n < z.natAbs := by
  induction n with
  | zero =>
    refine ⟨919, -271, 73, ⟨by decide, ?_, by decide, by decide⟩, by decide⟩
    intro p hp px py
    have hd : (p : ℤ) ∣ (1 : ℤ) := by
      convert dvd_add (dvd_mul_of_dvd_right px (248 : ℤ)) (dvd_mul_of_dvd_right py (841 : ℤ)) using 1; norm_num
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one hd
  | succ n ih =>
    obtain ⟨x,y,z,h,hz⟩ := ih
    refine ⟨_,_,_,doublePoint h, ?_⟩
    have e := h.eqn
    have hx : ¬ (3 : ℤ) ∣ x^3 := fun d => h.x3 ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow d)
    have hlarge : 2 ≤ (x^3-y^3).natAbs := by omega
    rw [Int.natAbs_mul]
    nlinarith

private theorem signedCube (x : ℤ) :
    x^3 = (x.natAbs^3 : ℕ) ∨ x^3 = -(x.natAbs^3 : ℕ) := by
  simp only [Nat.cast_pow]
  rcases x.natAbs_eq with e | e
  · exact Or.inl (congrArg (· ^ 3) e)
  · exact Or.inr ((congrArg (· ^ 3) e).trans (by ring))

public theorem abundantTriples :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite := by
  classical
  intro hf
  let weight : ℕ × ℕ × ℕ → ℕ := fun (a,b,c) => a+b+c
  obtain ⟨N,hN⟩ := (hf.image weight).bddAbove
  obtain ⟨x,y,z,h,hz⟩ := points N
  let u := x.natAbs^3
  let v := y.natAbs^3
  let w := 1944*z.natAbs^3
  have hx : x ≠ 0 := fun e => h.x3 (e ▸ dvd_zero 3)
  have hy : y ≠ 0 := fun e => h.y3 (e ▸ dvd_zero 3)
  have hu : 0 < u := pow_pos (Int.natAbs_pos.mpr hx) _
  have hv : 0 < v := pow_pos (Int.natAbs_pos.mpr hy) _
  have hw : N < w := by dsimp [w]; nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) z.natAbs]
  have hc : u.Coprime v := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    apply Nat.coprime_of_dvd
    intro p hp dx dy
    exact h.common p hp (Int.natAbs_dvd_natAbs.mp (by simpa using dx))
      (Int.natAbs_dvd_natAbs.mp (by simpa using dy))
  have fw : (3).Full w := fullMul (a := 1944) (by norm_num [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]) (fullPow _ _)
  have eqs : u+v=w ∨ w+u=v ∨ w+v=u := by
    have e := h.eqn
    rcases signedCube x with h1 | h1 <;> rcases signedCube y with h2 | h2 <;>
      rcases signedCube z with h3 | h3 <;> rw [h1,h2,h3] at e <;>
      dsimp [u,v,w] <;> omega
  have bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
      (fa : (3).Full a) (fb : (3).Full b) (fc : (3).Full c)
      (hab : a+b=c) (hcu : u ∈ ({a,b,c} : Finset ℕ)) (hcv : v ∈ ({a,b,c} : Finset ℕ)) :
      a+b+c ≤ N :=
    hN ⟨(a,b,c), ⟨coprimeFinset hcu hcv hc,ha,hb,fa,fb,fc,hab⟩,rfl⟩
  rcases eqs with e | e | e
  · have := bound u v w hu hv (fullPow _ _) (fullPow _ _) fw e (by simp) (by simp)
    omega
  · have := bound w u v (by omega) hu fw (fullPow _ _) (fullPow _ _) e (by simp) (by simp)
    omega
  · have := bound w v u (by omega) hv fw (fullPow _ _) (fullPow _ _) e (by simp) (by simp)
    omega

end Erdos939

