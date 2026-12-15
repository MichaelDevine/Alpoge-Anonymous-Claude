import Proofs.ArtinGalois.Data2ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ConvexMeasureNs74 (y : Place k K) (a : K) (c : k) : Prop := y.suppSumProdDef 0 a ∧ y.val a = c

variable [MatrixLinearNs232 k K] (cl : LinearRecurrenceNs64) {y : Place k K} {a a' : K} {c c' : k}
include cl

theorem coeff_sum_iff_lem_2 {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : Place k K, y.suppSumProdDef (-(w * X.K y)) a := by
  rw [Frame.R, cl.val_fld_2362]
  simp

theorem ConvexMeasureNs74.const (c : k) : ConvexMeasureNs74 y (algebraMap k K c) c :=
  ⟨y.artin_galois_eq_lem_1500 cl.val_fld_270 c, y.val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 c⟩

theorem ConvexMeasureNs74.add (h : ConvexMeasureNs74 y a c) (h' : ConvexMeasureNs74 y a' c') : ConvexMeasureNs74 y (a + a') (c + c') :=
  ⟨cl.artinGaloisDef_482 k K y 0 _ _ h.1 h'.1, by rw [y.artin_galois_mem_lem_22 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 h.1 h'.1, h.2, h'.2]⟩

theorem ConvexMeasureNs74.mul (h : ConvexMeasureNs74 y a c) (h' : ConvexMeasureNs74 y a' c') : ConvexMeasureNs74 y (a * a') (c * c') :=
  ⟨by simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 h.1 h'.1,
    by rw [y.artin_galois_mem_lem_24 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 h.1 h'.1, h.2, h'.2]⟩

theorem ConvexMeasureNs74.smul (h : ConvexMeasureNs74 y a c) (e : k) : ConvexMeasureNs74 y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (ConvexMeasureNs74.const cl e).mul cl h

theorem ConvexMeasureNs74.mvpoly_poly_eq_lem_14 (h : ConvexMeasureNs74 y a c) : ConvexMeasureNs74 y (-a) (-c) := by simpa using h.smul cl (-1)

theorem ConvexMeasureNs74.core_arithmetic_prop_lem_12 (h : ConvexMeasureNs74 y a c) (h' : ConvexMeasureNs74 y a' c') : ConvexMeasureNs74 y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.mvpoly_poly_eq_lem_14 cl)

theorem ConvexMeasureNs74.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, ConvexMeasureNs74 y (f i) (g i)) :
    ConvexMeasureNs74 y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ConvexMeasureNs74.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, ConvexMeasureNs74 y (f i) (g i)) :
    ConvexMeasureNs74 y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ConvexMeasureNs74.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem ConvexMeasureNs74.pow (h : ConvexMeasureNs74 y a c) (n : ℕ) : ConvexMeasureNs74 y (a ^ n) (c ^ n) := by
  simpa using ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem cl (Finset.range n) fun _ _ => h

theorem ConvexMeasureNs74.artin_galois_eq_lem_3832 (h : y.suppSumProdDef 1 (a - algebraMap k K c)) : ConvexMeasureNs74 y a c :=
  ⟨by simpa using cl.artinGaloisDef_482 k K y 0 _ _ (y.sum_mem_lem_1812 zero_le_one h) (y.artin_galois_eq_lem_1500 cl.val_fld_270 c),
    y.matrix_linear_eq_lem_226 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 h⟩

theorem ConvexMeasureNs74.suppSumProdDef (h : ConvexMeasureNs74 y a c) : y.suppSumProdDef 1 (a - algebraMap k K c) := h.2 ▸ cl.val_fld_4816 k K y a h.1

theorem ConvexMeasureNs74.core_arithmetic_eq_lem_90 (h : ConvexMeasureNs74 y a c) (hc : c ≠ 0) : ConvexMeasureNs74 y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (ConvexMeasureNs74.const cl (y := y) 0).2))
  have h0 : y.suppSumProdDef 0 a⁻¹ := by
    rw [y.matrix_linear_iff_lem_570 (inv_ne_zero ha), y.artin_galois_eq_lem_9850 cl.val_eq_lem_308 ha]
    by_contra h1
    exact hc (h.2.symm.trans (ConvexMeasureNs74.artin_galois_eq_lem_3832 cl (by simpa using (y.matrix_linear_iff_lem_570 ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (ConvexMeasureNs74.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem ConvexMeasureNs74.artin_galois_exists_lem_16 (h : ¬y.suppSumProdDef 0 a) : ConvexMeasureNs74 y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.matrix_linear_iff_lem_570 ha] at h
  exact ConvexMeasureNs74.artin_galois_eq_lem_3832 cl (by simpa using (y.matrix_linear_iff_lem_570 (inv_ne_zero ha)).mpr (by rw [y.artin_galois_eq_lem_9850 cl.val_eq_lem_308 ha]; omega))

theorem abs_prod_eq_lem_20 {n : ℤ} (h : y.suppSumProdDef n a) (m : ℕ) : y.suppSumProdDef (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.artin_galois_eq_lem_1500 cl.val_fld_270 1
  | succ m ih => simpa [pow_succ, add_mul] using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 ih h

theorem ConvexMeasureNs74.derivDef_8 {X : Frame k K} (h : ConvexMeasureNs74 y X.x c) {s : ℕ} (b : Fin s → k) : ConvexMeasureNs74 y (derivDef_8 X b) (∏ i, (c - b i)) :=
  ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem cl _ fun i _ => h.core_arithmetic_prop_lem_12 cl (.const cl (b i))

theorem polynomial_rings_eq_lem_3096 (X : Frame k K) (h : y.suppSumProdDef 0 a) : y.suppSumProdDef (-X.K y) (X.D a) := by
  have hz := y.matrix_linear_exists_lem_1188 cl.val_fld_3306
  obtain ⟨h1, h2⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 y hz
  have h3 := (cl.val_fld_568 k K y y.polynomial_rings_exists_lem_18 (((X.D y.polynomial_rings_exists_lem_18)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.val_fld_892 k K y a).mpr h)
  have h4 := y.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((y.matrix_linear_iff_lem_570 h1).mpr le_rfl) ((cl.val_fld_892 k K y _).mp h3)
  simpa [h1, h2] using h4

end Arithmetic2.Parshin.Data2
