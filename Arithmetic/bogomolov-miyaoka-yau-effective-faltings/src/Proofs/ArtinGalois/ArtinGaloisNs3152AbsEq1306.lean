import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem abs_eq_lem_1306 (hC : LinearRecurrenceNs64) (x : Place k F) {u : F} (h : x.suppSumProdDef 1 u) (n : ℕ) : x.suppSumProdDef n (u ^ n) := by
  induction n with
  | zero => simpa using x.artin_galois_eq_lem_1500 hC.val_fld_270 1
  | succ n ih => simpa [pow_succ] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 ih h

theorem artin_galois_iff_lem_38 (hC : LinearRecurrenceNs64) (x : Place k F) {u : F} (hu : u ≠ 0) : ¬x.suppSumProdDef 0 u⁻¹ ↔ x.suppSumProdDef 1 u := by
  rw [x.matrix_linear_iff_lem_570 (inv_ne_zero hu), x.matrix_linear_iff_lem_570 hu, x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hu]
  omega

theorem artin_galois_prop_lem_204 (hC : LinearRecurrenceNs64) {u a : F} (hu : u ≠ 0) (ha : ∀ x : Place k F, x.suppSumProdDef 0 u⁻¹ → x.suppSumProdDef 0 a) :
    ∃ n : ℕ, ∀ x : Place k F, x.suppSumProdDef 0 u → x.suppSumProdDef 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.val_fld_6160 k F a a0).toFinset.sup fun x => (-x.nat_deg_exists_lem a).toNat, fun x hx => ?_⟩
  by_cases h : x.suppSumProdDef 0 a
  · simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 h (x.artin_galois_prop_lem_1450 hC hx _)
  · have h1 := Finset.le_sup (f := fun x : Place k F => (-x.nat_deg_exists_lem a).toNat)
      ((hC.val_fld_6160 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.sum_mem_lem_1812 ?_ (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Or.inr le_rfl)
      (abs_eq_lem_1306 hC x ((artin_galois_iff_lem_38 hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem artin_galois_iff_lem_208 (hC : LinearRecurrenceNs64) (x : Place k F) (f : F) (l : k) :
    x.suppSumProdDef 1 (f - algebraMap k F l) ↔ x.suppSumProdDef 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.core_arithmetic_eq_lem_11278 hC h.1⟩
  have h2 : x.suppSumProdDef 0 f := by
    simpa using hC.artinGaloisDef_482 _ _ x 0 _ _ (x.sum_mem_lem_1812 (by norm_num) h1) (x.artin_galois_eq_lem_1500 hC.val_fld_270 l)
  have h3 := (x.matrix_linear_iff_lem_4 hC (x.sum_mem_lem_1812 (by norm_num) h1)).2 h1
  rw [x.artin_galois_mem_lem_14 hC h2 (x.artin_galois_eq_lem_1500 hC.val_fld_270 l), x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem artin_galois_iff_lem_54 (hC : LinearRecurrenceNs64) (x : Place k F) (f : F) (l : k) : x.suppSumProdDef 0 (f - algebraMap k F l) ↔ x.suppSumProdDef 0 f :=
  ⟨fun h => by simpa using hC.artinGaloisDef_482 _ _ x 0 _ _ h (x.artin_galois_eq_lem_1500 hC.val_fld_270 l),
    fun h => x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h (x.artin_galois_eq_lem_1500 hC.val_fld_270 l)⟩

theorem artin_galois_iff_lem_646 (hC : LinearRecurrenceNs64) (x : Place k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.suppSumProdDef 0 f → x.suppSumProdDef 0 g)
    (h2 : x.suppSumProdDef 0 f⁻¹ → x.suppSumProdDef 0 (g * f⁻¹ ^ n)) : x.suppSumProdDef 0 (f ^ (n + 1) + g) ↔ x.suppSumProdDef 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.artinGaloisDef_482 _ _ x 0 _ _ (x.artin_galois_prop_lem_1450 hC h _) (h1 h)⟩
  have h3 : x.suppSumProdDef 0 f⁻¹ := x.sum_mem_lem_1812 (by norm_num) ((artin_galois_iff_lem_38 hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 h (x.artin_galois_prop_lem_1450 hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
