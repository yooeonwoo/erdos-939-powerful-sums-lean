module

public import Erdos939PowerfulSums.Binomial
public import Erdos939PowerfulSums.Triples

public section

open Nat

namespace Erdos939

theorem erdos_939.variants.infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  exact abundantSums

theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  intro h
  exact erdos_939.variants.infinite_of_six_le 6 (by decide) (h 6 (by decide))

theorem erdos_939.variants.triples :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite := by
  exact abundantTriples

theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  exact (erdos_939.variants.infinite_of_six_le 7 (by decide)).nonempty

theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty := by
  exact (erdos_939.variants.infinite_of_six_le 8 (by decide)).nonempty

end Erdos939
