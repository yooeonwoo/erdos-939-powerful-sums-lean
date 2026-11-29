module

public import Erdos939PowerfulSums.Defs
import Mathlib.Tactic

namespace Erdos939

public theorem fullScaled (r c x : ℕ) (hc : c ∣ x) : r.Full (c * x ^ r) := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have hd := prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)
  have hx : p ∣ x := hd.elim (fun h => h.trans hc) prime.dvd_of_dvd_pow
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx r) c

public theorem fullPow (r x : ℕ) : r.Full (x ^ r) := by
  simpa using fullScaled r 1 x (one_dvd x)

public theorem fullMul {r a b : ℕ} (ha : r.Full a) (hb : r.Full b) : r.Full (a * b) := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have h0 := (Nat.mem_primeFactors.mp hp).2.2
  rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨prime,h,left_ne_zero_of_mul h0⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨prime,h,right_ne_zero_of_mul h0⟩)) a

public theorem coprimeFinset {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (h : a.Coprime b) : S.Coprime :=
  Nat.dvd_one.mp (h ▸ Nat.dvd_gcd (S.gcd_dvd ha : S.gcd id ∣ a) (S.gcd_dvd hb))

end Erdos939

