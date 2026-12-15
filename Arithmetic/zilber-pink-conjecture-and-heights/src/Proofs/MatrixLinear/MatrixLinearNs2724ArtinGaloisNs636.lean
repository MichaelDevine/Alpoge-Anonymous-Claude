import Proofs.MatrixLinear.MatrixLinearNs2724SubmoduleAbsMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2724
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.ArtinGaloisNs1838 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : Sub r} {T T' : ArtinGaloisNs1088 (g + r)}

def ArtinGaloisNs636 (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, linearRecurrenceDef 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def MatrixLinearNs996 (𝔥 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) (T : ArtinGaloisNs1088 (g + r)) : Prop :=
  MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 (tau_2 T) ∧ (∀ b ∈ B, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (submoduleMatrixMatrixDef_2 b) ∈ submoduleMatrixSubmoduleDef ℝ L) ∧ ∀ a ∈ 𝔥, toR a * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B

theorem ArtinGaloisNs636.mvpoly_poly_eq_lem_10 (h : ArtinGaloisNs636 𝔩 𝔥 B L) {a : AbelianHeightsNs14 g ℝ} {v : MatrixLinearNs2262 g r ℂ} {S : MatrixLinearNs1734 r ℂ} :
    linearRecurrenceDef 0 (matrixMatrixDef_14 a) v S ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ↔ a ∈ matrixLinearDef_666 𝔥 ∧ v ∈ submoduleMatrixSubmoduleDef ℂ B ∧ S ∈ submoduleMatrixSubmoduleDef ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (submodule_matrix_iff_lem_20 (U := 𝔥.toSubmodule)))
  refine (submodule_abs_mem_of_matrix_lem_2 (U := 𝔩.toSubmodule)).trans ?_
  simp only [submodule_abs_mem_of_matrix_lem_2, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (linearRecurrenceDef 0 (matrixMatrixDef_14 a) v S).map φ = _ from matrix_linear_eq_lem_10452 φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem matrix_linear_eq_lem_10068 (c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    toC (linearRecurrenceDef c a v S) = linearRecurrenceDef (c : ℂ) (matrixMatrixDef_14 (toR a)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 v)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S)) :=
  (matrix_linear_eq_lem_10452 (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, submoduleMatrixMatrixDef_2, toR])

theorem matrix_eq_lem_692 {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : matrixMatrixDef_14 (x * y) = matrixMatrixDef_14 x * matrixMatrixDef_14 y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_682 {m n : Type} (x y : Matrix m n ℝ) : matrixMatrixDef_14 (x - y) = matrixMatrixDef_14 x - matrixMatrixDef_14 y := by ext; simp [matrixMatrixDef_14]
theorem matrix_eq_zero_lem_42 {m n : Type} : matrixMatrixDef_14 (0 : Matrix m n ℝ) = 0 := by ext; simp [matrixMatrixDef_14]
theorem matrix_eq_zero_lem_102 {m n : Type} : submoduleMatrixMatrixDef_2 (0 : Matrix m n ℚ) = 0 := by ext; simp [submoduleMatrixMatrixDef_2]
theorem matrix_linear_eq_lem_6928 (v w : MatrixLinearNs2262 g r ℝ) : matrixMatrixDef_14 (matrixLinearDef_962 v w) = matrixLinearDef_962 (matrixMatrixDef_14 v) (matrixMatrixDef_14 w) := matrix_linear_eq_lem_6560 ofRealHom v w
theorem submodule_matrix_mem_lem_38 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : submoduleMatrixMatrixDef_2 A ∈ submoduleMatrixSubmoduleDef ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem matrix_linear_mem_lem_764 (h : CoreArithmeticNs1322 𝔥 B L) {a : AbelianHeightsNs14 g ℝ} {v : MatrixLinearNs2262 g r ℝ} (ha : a ∈ matrixLinearDef_666 𝔥) (core_arithmetic_eq_lem_15176 : v ∈ submoduleMatrixSubmoduleDef ℝ B) : a * v ∈ submoduleMatrixSubmoduleDef ℝ B := by
  refine matrix_linear_mem_of_submodule_matrix_lem_28 (U := 𝔥.toSubmodule) (V := submoduleMatrixSubmoduleDef ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine matrix_linear_mem_of_submodule_matrix_lem_28 (V := submoduleMatrixSubmoduleDef ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) core_arithmetic_eq_lem_15176
  exact (congrArg (· ∈ submoduleMatrixSubmoduleDef ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (submodule_matrix_mem_lem_38 (h.2.2.1 A hA b hb))
theorem matrix_linear_mem_lem_1898 (h : CoreArithmeticNs1322 𝔥 B L) {v w : MatrixLinearNs2262 g r ℝ} (core_arithmetic_eq_lem_15176 : v ∈ submoduleMatrixSubmoduleDef ℝ B) (hw : w ∈ submoduleMatrixSubmoduleDef ℝ B) : matrixLinearDef_962 v w ∈ submoduleMatrixSubmoduleDef ℝ L := by
  refine matrix_linear_mem_of_submodule_matrix_lem_28 (V := submoduleMatrixSubmoduleDef ℝ L) ((matrixDef_206 ℝ).flip w) (fun A hA => ?_) core_arithmetic_eq_lem_15176
  refine matrix_linear_mem_of_submodule_matrix_lem_28 (V := submoduleMatrixSubmoduleDef ℝ L) (matrixDef_206 ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ submoduleMatrixSubmoduleDef ℝ L) (matrix_linear_eq_lem_6560 (Rat.castHom ℝ) A b)).mp (submodule_matrix_mem_lem_38 (h.2.2.2 A hA b hb))
theorem MatrixLinearNs996.coreArithmeticDef_96 (h : MatrixLinearNs996 𝔥 B L T) {b : MatrixLinearNs2262 g r ℝ} (hb : b ∈ submoduleMatrixSubmoduleDef ℝ B) : artinGaloisDef_132 (tau_2 T) * b ∈ submoduleMatrixSubmoduleDef ℝ B :=
  matrix_linear_mem_of_submodule_matrix_lem_28 (V := submoduleMatrixSubmoduleDef ℝ B) (mulLeftLinearMap _ ℝ (artinGaloisDef_132 (tau_2 T))) (fun b hb => (h.2.1 b hb).1) hb
theorem MatrixLinearNs996.wittSubspaceDef_30 (h : MatrixLinearNs996 𝔥 B L T) {b : MatrixLinearNs2262 g r ℝ} (hb : b ∈ submoduleMatrixSubmoduleDef ℝ B) : matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) b ∈ submoduleMatrixSubmoduleDef ℝ L :=
  matrix_linear_mem_of_submodule_matrix_lem_28 (V := submoduleMatrixSubmoduleDef ℝ L) (matrixDef_206 ℝ (polynomial_rings_eq_lem_2610 T)) (fun b hb => (h.2.1 b hb).2) hb
theorem MatrixLinearNs996.v (h : MatrixLinearNs996 𝔥 B L T) {a : AbelianHeightsNs14 g ℝ} (ha : a ∈ matrixLinearDef_666 𝔥) : a * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B :=
  matrix_linear_mem_of_submodule_matrix_lem_28 (U := 𝔥.toSubmodule) (V := submoduleMatrixSubmoduleDef ℝ B) (mulRightLinearMap _ ℝ (polynomial_rings_eq_lem_2610 T)) h.2.2 ha
theorem matrix_linear_eq_lem_2094 {a b : AbelianHeightsNs14 g ℝ} (ha : PolynomialRingsNs660 a) (hb : PolynomialRingsNs660 b) : PolynomialRingsNs660 (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [PolynomialRingsNs660, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem matrix_linear_eq_lem_11096 (h : IsMatrixMatrixEqZeroPred2 𝔥) {a : AbelianHeightsNs14 g ℝ} (ha : a ∈ matrixLinearDef_666 𝔥) : PolynomialRingsNs660 a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ) (h A hA)
  | zero => exact tendsto_sum_mem_lem_12
  | add x y _ _ a b => rw [PolynomialRingsNs660, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : coefficientNorm) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (hT : T ∈ absDef_574 g r)
include m1 in
theorem matrix_linear_mem_lem_1860 (ε : Bool) (h : CoreArithmeticNs1322 𝔥 B L) : ArtinGaloisNs636 (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, IsTensorLiouvilleExistsPred10 A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', core_arithmetic_eq_lem_15176, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, core_arithmetic_eq_lem_15176, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (polynomial_rings_ne_zero_lem_164 m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 val_fld_1812 hT
theorem matrix_linear_exists_lem_1234 (c : ℂ) {a : AbelianHeightsNs14 g ℝ} (ha : PolynomialRingsNs660 a) (b : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ) :
    ∃ X Y, ⁅matrixLinearDef_1292 T, linearRecurrenceDef c (matrixMatrixDef_14 a) b S⁆ = linearRecurrenceDef 0 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * a - a * artinGaloisDef_132 (tau_2 T))) X Y := by
  rw [matrix_eq_lem_682, matrix_eq_lem_692, matrix_eq_lem_692, (val_fld_1812 g r T hT).2.2.1]
  exact ⟨_, _, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 (tau_2 T) hT.2).2.1) (mvpoly_poly_coeff_lt_lem_20 ofRealHom ha)⟩

theorem sum_eq_of_matrix_lem_116 {a : AbelianHeightsNs14 g ℝ} (ha : PolynomialRingsNs660 a) (b : MatrixLinearNs2262 g r ℝ) (S : MatrixLinearNs1734 r ℂ) : ⁅matrixLinearDef_1292 T, linearRecurrenceDef 0 (matrixMatrixDef_14 a) (matrixMatrixDef_14 b) S⁆ =
    linearRecurrenceDef 0 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * a - a * artinGaloisDef_132 (tau_2 T)))
      (-(I • matrixMatrixDef_14 (a * polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (a * (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))) - (I • matrixMatrixDef_14 b - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * b)))
      (I • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) b) - matrixMatrixDef_14 (matrixLinearDef_962 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) b) - (2 * I) • S) := by
  rw [(val_fld_1812 g r T hT).2.2.1, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (a := matrixMatrixDef_14 _) (a' := matrixMatrixDef_14 a)
    (mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 (tau_2 T) hT.2).2.1) (mvpoly_poly_coeff_lt_lem_20 ofRealHom ha)]
  congr 1
  · rw [matrix_eq_lem_682, matrix_eq_lem_692, matrix_eq_lem_692]
  · simp only [matrix_eq_lem_692, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [matrix_linear_eq_lem_6928]
    simp [core_arithmetic_eq_lem_25068]

theorem matrix_linear_eq_lem_13886 (hd : ArtinGaloisNs636 𝔩 𝔥 B L) (h : ArtinGaloisNs1668 𝔩 T) : MatrixLinearNs996 𝔥 B L T := by
  have sp : IsMatrixMatrixEqZeroPred2 𝔥 := fun a ha => (matrix_linear_exists_lem_386 m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.mvpoly_poly_eq_lem_10.1 ((congrArg (· ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩)
    (sum_eq_of_matrix_lem_116 l1 m1 val_fld_1812 hT (a := toR a) (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ) (sp a ha)) (submoduleMatrixMatrixDef_2 b) 0)).mp (by
      simpa only [matrix_linear_eq_lem_10068, Rat.cast_zero, matrix_eq_zero_lem_102, matrix_eq_zero_lem_42, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : AbelianHeightsNs14 g ℚ) = 0 from matrix_eq_zero_lem_102, Matrix.zero_mul, matrix_eq_zero_lem_42, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, convex_measure_eq_of_measurable_lem_130] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    exact ⟨linear_recurrence_eq_lem_486.2, linear_recurrence_eq_lem_500.1⟩
  · have linear_recurrence_eq_lem_486 := (k a ha 0 (zero_mem _)).2.1
    simp only [matrix_eq_zero_lem_102, Matrix.mul_zero, matrix_eq_zero_lem_42, smul_zero, sub_zero, neg_mem_iff, convex_measure_eq_of_measurable_lem_130] at linear_recurrence_eq_lem_486
    exact linear_recurrence_eq_lem_486.1

omit m1 val_fld_1812 in
theorem MatrixLinearNs996.norm_exists_lem_166 (h : MatrixLinearNs996 𝔥 B L T) {b : MatrixLinearNs2262 g r ℝ} (hb : b ∈ submoduleMatrixSubmoduleDef ℝ B) : OptimalSubvarieties.matrixLinearDef_962 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) b ∈ submoduleMatrixSubmoduleDef ℝ L := by
  rw [matrix_linear_eq_lem_3602 ((l1 g).1 (tau_2 T) hT.2).2.1]
  exact neg_mem (h.wittSubspaceDef_30 (h.coreArithmeticDef_96 hb))

theorem matrix_linear_eq_lem_6372 (ht : CoreArithmeticNs1322 𝔥 B L) (h : MatrixLinearNs996 𝔥 B L T) : ArtinGaloisNs1668 (mk false 𝔥 B L) T := by
  refine ⟨hT, (matrix_linear_mem_lem_1860 m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, matrix_linear_eq_lem_10068, Rat.cast_zero, ← Ring.lie_def, sum_eq_of_matrix_lem_116 l1 m1 val_fld_1812 hT (a := toR a) (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ) (ht.1 a ha)),
    (matrix_linear_mem_lem_1860 m1 _ ht).1.mvpoly_poly_eq_lem_10]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (convex_measure_eq_of_measurable_lem_130.2 ⟨h.2.2 a ha, ?_⟩)) (convex_measure_eq_of_measurable_lem_130.2 ⟨submodule_matrix_mem_lem_38 hb, (h.2.1 b hb).1⟩),
    sub_mem (convex_measure_eq_of_measurable_lem_130.2 ⟨(h.2.1 b hb).2, h.norm_exists_lem_166 l1 hT (submodule_matrix_mem_lem_38 hb)⟩) (Submodule.smul_mem _ _ (matrix_linear_iff_of_submodule_matrix_lem (submodule_matrix_mem_lem_38 hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.coreArithmeticDef_96 (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem polynomial_rings_exists_lem_222 (ht : CoreArithmeticNs1322 𝔥 B L) : ConvexMeasureNs1540 (mk true 𝔥 B L) T ↔ MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ L := by
  have w : I • toC (linearRecurrenceDef 1 0 (0 : MatrixLinearNs2262 g r ℚ) 0) ∈ core_arithmetic_le_lem (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have core_arithmetic_le_lem_2850 : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [ConvexMeasureNs1540, ← Submodule.sub_mem_iff_left _ w, (val_fld_1812 g r T hT).2.2.1, matrix_linear_eq_lem_10068, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : AbelianHeightsNs14 g ℚ) = 0 from matrix_eq_zero_lem_102, matrix_eq_zero_lem_102, matrix_eq_zero_lem_42, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (matrix_linear_mem_lem_1860 m1 _ ht).1.mvpoly_poly_eq_lem_10, convex_measure_eq_of_measurable_lem_130]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ core_arithmetic_le_lem_2850).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (matrix_linear_iff_of_submodule_matrix_lem (matrix_linear_mem_lem_1898 ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := matrix_linear_mem_lem_764 ht a.2.2 b
  exact ⟨hT, (matrix_linear_mem_lem_1860 m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (matrix_linear_iff_of_submodule_matrix_lem (matrix_linear_mem_lem_1898 ht b c)))⟩

theorem matrix_linear_iff_lem_920 (hd : ArtinGaloisNs636 𝔩 𝔥 B L) (ht : CoreArithmeticNs1322 𝔥 B L) (h : MatrixLinearNs996 𝔥 B L T) (hT' : T' ∈ absDef_574 g r) : matrixLinearDef_1292 T' - matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔩 ↔
    tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T' - polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_1370 T' - matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ L := by
  rw [(val_fld_1812 g r T hT).2.2.1, (val_fld_1812 g r T' hT').2.2.1, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, sub_self, ← matrix_eq_lem_682, hd.mvpoly_poly_eq_lem_10,
    sub_sub_sub_comm, ← smul_sub, ← matrix_eq_lem_682, ← matrix_eq_lem_682, convex_measure_eq_of_measurable_lem_130, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← matrix_eq_lem_682,
    show tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔥 (tau_2 T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : artinGaloisDef_132 (tau_2 T') * polynomial_rings_eq_lem_2610 T' - artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B := by
    convert add_mem (add_mem (h.v a) (h.coreArithmeticDef_96 b)) (matrix_linear_mem_lem_764 ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T') (artinGaloisDef_132 (tau_2 T') * polynomial_rings_eq_lem_2610 T') - matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) ∈ submoduleMatrixSubmoduleDef ℝ L := by
    convert add_mem (sub_mem (h.wittSubspaceDef_30 c) (h.norm_exists_lem_166 l1 hT b)) (matrix_linear_mem_lem_1898 ht b c) using 1
    rw [matrix_linear_eq_zero_lem_84 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)]
    simp only [core_arithmetic_eq_lem_25068, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (matrix_linear_iff_of_submodule_matrix_lem d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end OptimalSubvarieties.MatrixLinearNs2724
