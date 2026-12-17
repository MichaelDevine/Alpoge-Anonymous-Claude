import Proofs.IntermediateField.IntermediateFieldDerivationPoly19

namespace aux_sym_5167.AuxNs99
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem aux_sym_6336 {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem alg_hom_mem_of_subring_lem {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem aux_lem_7105 {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem aux_lem_3770 {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  aux_lem_7105.2 ⟨fun _ a => alg_hom_mem_of_subring_lem (h a), fun _ a => aux_sym_6336 (h' a)⟩

theorem iff_of_subring_lem_4 {R : Subring K} {φ x : L} : x ∈ aux_sym_2147 R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem alg_hom_eq_of_subring_lem_4 {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace AuxNs5
variable {W : ValuationSubring K} (V : AuxNs5 L W) {x y : L}

theorem aux_eq_lem_3681 (h : x ∈ V.V) : V.aux_sym_27 x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem aux_eq_zero_lem_648 (h : x ∉ V.V) : V.aux_sym_27 x = 0 := dite_eq_right h

theorem aux_eq_lem_15568 (a : V.V) : V.aux_sym_27 a = residue V.V a := V.aux_eq_lem_3681 a.2

theorem aux_sym_2057 : V.aux_sym_27 0 = 0 := (V.aux_eq_lem_15568 0).trans (map_zero _)

theorem aux_lem_22769 : V.aux_sym_27 1 = 1 := (V.aux_eq_lem_15568 1).trans (map_one _)

theorem aux_sym_3771 (h : x ∈ V.V) (h' : y ∈ V.V) : V.aux_sym_27 (x + y) = V.aux_sym_27 x + V.aux_sym_27 y := by
  rw [V.aux_eq_lem_3681 h, V.aux_eq_lem_3681 h', ← map_add]; exact V.aux_eq_lem_15568 (⟨x, h⟩ + ⟨y, h'⟩)

theorem aux_eq_lem_5028 (h : x ∈ V.V) (h' : y ∈ V.V) : V.aux_sym_27 (x - y) = V.aux_sym_27 x - V.aux_sym_27 y := by
  rw [V.aux_eq_lem_3681 h, V.aux_eq_lem_3681 h', ← map_sub]; exact V.aux_eq_lem_15568 (⟨x, h⟩ - ⟨y, h'⟩)

theorem aux_sym_6601 (h : x ∈ V.V) (h' : y ∈ V.V) : V.aux_sym_27 (x * y) = V.aux_sym_27 x * V.aux_sym_27 y := by
  rw [V.aux_eq_lem_3681 h, V.aux_eq_lem_3681 h', ← map_mul]; exact V.aux_eq_lem_15568 (⟨x, h⟩ * ⟨y, h'⟩)

theorem aux_eq_lem_5221 (h : x ∈ V.V) (n : ℕ) : V.aux_sym_27 (x ^ n) = V.aux_sym_27 x ^ n := by
  rw [V.aux_eq_lem_3681 h, ← map_pow]; exact V.aux_eq_lem_15568 (⟨x, h⟩ ^ n)

theorem aux_sym_4371 (a : W) : V.aux_sym_27 (algebraMap K L a) = algebraMap (ResidueField W) V.auxDef_206 (residue W a) :=
  V.aux_eq_lem_15568 (V.aux_sym_362 a)

theorem aux_lem_5454 (h : x ∈ V.V) : V.aux_sym_27 x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.aux_eq_lem_3681 h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem aux_iff_lem_786 : V.aux_sym_27 x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.aux_lem_5454 h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.aux_eq_zero_lem_648 h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem aux_eq_lem_833 (z : V.auxDef_206) : ∃ x ∈ V.V, V.aux_sym_27 x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.aux_eq_lem_15568 a⟩

theorem aux_eq_lem_11444 (h : V.V.valuation x = 1) : V.aux_sym_27 x⁻¹ = (V.aux_sym_27 x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.aux_sym_6601 ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, aux_lem_22769]

theorem aux_eq_lem_15086 (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.aux_sym_27 (x / y) = V.aux_sym_27 x / V.aux_sym_27 y := by
  rw [div_eq_mul_inv, V.aux_sym_6601 h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.aux_eq_lem_11444 h', div_eq_mul_inv]

end AuxNs5
end aux_sym_5167.AuxNs99
