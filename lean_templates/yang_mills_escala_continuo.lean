import Mathlib

namespace YangMillsEscalaContinuo

theorem sum_nonneg_over_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∑ x ∈ s, f x := by
  exact Finset.sum_nonneg hf

theorem sum_le_sum_of_subset {α : Type*} (s t : Finset α) (f : α → ℝ)
    (hst : s ⊆ t) (hf_nonneg : ∀ x ∈ t, 0 ≤ f x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ t, f x := by
  refine Finset.sum_le_sum_of_subset_of_nonneg hst ?_
  intro x hx _
  exact hf_nonneg x hx

theorem euclidean_time_monotone_in_steps (a : ℝ) (ha_nonneg : 0 ≤ a) {t1 t2 : ℕ}
    (ht : t1 ≤ t2) :
    (t1 : ℝ) * a ≤ (t2 : ℝ) * a := by
  have ht_real : (t1 : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast ht
  exact mul_le_mul_of_nonneg_right ht_real ha_nonneg

end YangMillsEscalaContinuo
