import OMAStatements.S_mo_338173
import Mathlib

open OMA.S_mo_338173 in
theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z
  have key : ∀ k : ℕ,
      P (x + y + z) (x * y + x * z + y * z) (x * y * z) k = x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) ∧
      P (x + y + z) (x * y + x * z + y * z) (x * y * z) (k + 1)
        = x ^ (k + 2) + y ^ (k + 2) + z ^ (k + 2) ∧
      P (x + y + z) (x * y + x * z + y * z) (x * y * z) (k + 2)
        = x ^ (k + 3) + y ^ (k + 3) + z ^ (k + 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · show P _ _ _ 0 = _
        simp only [P]; ring
      · show P _ _ _ 1 = _
        simp only [P]; ring
      · show P _ _ _ 2 = _
        simp only [P]; ring
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨h1, h2, ?_⟩
      show P _ _ _ (k + 3) = _
      rw [P, h0, h1, h2]
      ring
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa using (key k).1
