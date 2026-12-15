import Proofs.MatrixLinear.CoreArithmeticNs50Gen

namespace Arithmetic2.CoreArithmeticNs50
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem witt_subspace_mem_lem_370 {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem core_arithmetic_iff_lem_466 {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem ideal_eventually_lem {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem matrix_linear_eq_lem_1564 {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  ideal_eventually_lem.2 ⟨fun _ a => core_arithmetic_iff_lem_466 (h a), fun _ a => witt_subspace_mem_lem_370 (h' a)⟩

theorem core_arithmetic_iff_lem_894 {R : Subring K} {φ x : L} : x ∈ tendsto_eq_lem_112 R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem core_arithmetic_eq_lem_18912 {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace Comp2
variable {W : ValuationSubring K} (V : Comp2 L W) {x y : L}

theorem core_arithmetic_eq_zero_lem_240 (h : x ∈ V.V) : V.zmodZmodDef x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem core_arithmetic_eq_zero_lem_330 (h : x ∉ V.V) : V.zmodZmodDef x = 0 := dite_eq_right h

theorem core_arithmetic_eq_zero_lem_1006 (a : V.V) : V.zmodZmodDef a = residue V.V a := V.core_arithmetic_eq_zero_lem_240 a.2

theorem core_arithmetic_eq_zero_lem_196 : V.zmodZmodDef 0 = 0 := (V.core_arithmetic_eq_zero_lem_1006 0).trans (map_zero _)

theorem ideal_iff_lem_106 : V.zmodZmodDef 1 = 1 := (V.core_arithmetic_eq_zero_lem_1006 1).trans (map_one _)

theorem zmod_le_lem_42 (h : x ∈ V.V) (h' : y ∈ V.V) : V.zmodZmodDef (x + y) = V.zmodZmodDef x + V.zmodZmodDef y := by
  rw [V.core_arithmetic_eq_zero_lem_240 h, V.core_arithmetic_eq_zero_lem_240 h', ← map_add]; exact V.core_arithmetic_eq_zero_lem_1006 (⟨x, h⟩ + ⟨y, h'⟩)

theorem core_arithmetic_eq_lem_7778 (h : x ∈ V.V) (h' : y ∈ V.V) : V.zmodZmodDef (x - y) = V.zmodZmodDef x - V.zmodZmodDef y := by
  rw [V.core_arithmetic_eq_zero_lem_240 h, V.core_arithmetic_eq_zero_lem_240 h', ← map_sub]; exact V.core_arithmetic_eq_zero_lem_1006 (⟨x, h⟩ - ⟨y, h'⟩)

theorem zmod_le_lem_74 (h : x ∈ V.V) (h' : y ∈ V.V) : V.zmodZmodDef (x * y) = V.zmodZmodDef x * V.zmodZmodDef y := by
  rw [V.core_arithmetic_eq_zero_lem_240 h, V.core_arithmetic_eq_zero_lem_240 h', ← map_mul]; exact V.core_arithmetic_eq_zero_lem_1006 (⟨x, h⟩ * ⟨y, h'⟩)

theorem abs_sum_le_lem_66 (h : x ∈ V.V) (n : ℕ) : V.zmodZmodDef (x ^ n) = V.zmodZmodDef x ^ n := by
  rw [V.core_arithmetic_eq_zero_lem_240 h, ← map_pow]; exact V.core_arithmetic_eq_zero_lem_1006 (⟨x, h⟩ ^ n)

theorem val_iff_lem_208 (a : W) : V.zmodZmodDef (algebraMap K L a) = algebraMap (ResidueField W) V.PolynomialRingsStruct14 (residue W a) :=
  V.core_arithmetic_eq_zero_lem_1006 (V.IsTensorLiouvilleEqPred10 a)

theorem coeff_iff_lem_18 (h : x ∈ V.V) : V.zmodZmodDef x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.core_arithmetic_eq_zero_lem_240 h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem val_iff_lem_198 : V.zmodZmodDef x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.coeff_iff_lem_18 h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.core_arithmetic_eq_zero_lem_330 h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem combinatorics_graph_exists_of_prime_zmod_lem (z : V.PolynomialRingsStruct14) : ∃ x ∈ V.V, V.zmodZmodDef x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.core_arithmetic_eq_zero_lem_1006 a⟩

theorem core_arithmetic_ne_zero_lem_542 (h : V.V.valuation x = 1) : V.zmodZmodDef x⁻¹ = (V.zmodZmodDef x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.zmod_le_lem_74 ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, ideal_iff_lem_106]

theorem core_arithmetic_eq_lem_23342 (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.zmodZmodDef (x / y) = V.zmodZmodDef x / V.zmodZmodDef y := by
  rw [div_eq_mul_inv, V.zmod_le_lem_74 h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.core_arithmetic_ne_zero_lem_542 h', div_eq_mul_inv]

end Comp2
end Arithmetic2.CoreArithmeticNs50
