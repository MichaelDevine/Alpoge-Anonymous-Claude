import Proofs.TensorLiouville.CoreArithmeticNs2522Matrix18Part2
import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticNs2912
import Proofs.AbelianHeights.CoreArithmeticNs120LogHeightFinrankPart2

namespace CoreArithmeticNs2522

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem tensor_liouville_prop_of_matrix_det_lem {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem MatrixLinearNs780.computable_eq_lem_36 {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : MatrixLinearNs780 j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) h_exp_le_hyp_114
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := tensor_liouville_prop_of_matrix_det_lem A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end CoreArithmeticNs2522

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open CategoryTheory in
theorem CoreArithmeticNs3336.schemes_curves_prop_lem_350 {K : schemesCurvesDef_174} {x : ArtinGaloisStruct642} {A B : SchemesCurvesStruct128 K}
    (h : CoreArithmeticNs3336 x B) (i : Isomorphic A B) :
    CoreArithmeticNs3336 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : SchemesCurvesStruct194 A, (φ P).schemesCurvesDef = P.schemesCurvesDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.schemesCurvesDef = ((P.schemesCurvesDef_356 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open Matrix

section WittSubspaceLawsNs8
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem tensor_liouville_eq_of_matrix_lem_20 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem MatrixLinearNs780.matrixLinearDef_40 (h : MatrixLinearNs780 j' E k) (unit : IsUnit a)
    (linear : CombinatoricsGraphNs14 j j' a) :
    MatrixLinearNs780 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_exp_le_hyp_114⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← tensor_liouville_eq_of_matrix_lem_20, ← tensor_liouville_eq_of_matrix_lem_20] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_exp_le_hyp_114, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem MatrixLinearNs1224.matrixLinearDef_40 {r r' : Matrix κ κ MatrixLinearNs726} {c : MatrixLinearNs726}
    (h : MatrixLinearNs1224 r' c E E)
    (ha : MatrixLinearNs944 r r' a a) : MatrixLinearNs1224 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold MatrixLinearNs1224 MatrixLinearNs944 at *
  rw [tensor_liouville_eq_of_matrix_lem_20, tensor_liouville_eq_of_matrix_lem_20, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end WittSubspaceLawsNs8

open CategoryTheory

private theorem matrix_linear_prop_lem_1400 {K : schemesCurvesDef_174} {A B : SchemesCurvesStruct128 K} {f : A.X ⟶ B.X}
    {φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B}
    (h : ∀ P, (φ P).schemesCurvesDef_356 = P.schemesCurvesDef_356 ≫ f) : IsInjEqPred4 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem Isomorphic.matrix_exists_lem_84 {K : schemesCurvesDef_174} [NumberField K] {A B : SchemesCurvesStruct128 K}
    (h : Isomorphic A B) {e : ArtinGaloisStruct462 →+* ℂ} {g : ℕ}
    (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) : ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧
      CombinatoricsGraphNs14 F.complex F'.complex a ∧ ∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : SchemesCurvesStruct194 B =>
    (Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv) : SchemesCurvesStruct194 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : SchemesCurvesStruct194 B =>
    (Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv) : SchemesCurvesStruct194 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.schemesCurvesDef_356 ≫ f.inv) ≫ f.hom = P.schemesCurvesDef_356
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.core_arithmetic_exists_lem_346 F' (matrix_linear_prop_lem_1400 hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.core_arithmetic_exists_lem_346 F (matrix_linear_prop_lem_1400 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.IsMatrixMatrixEqPred8 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [tensor_liouville_eq_of_matrix_lem_20, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.IsMatrixMatrixEqPred8 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 h₁ h₂ 1).2 fun _ _ => rfl
  rw [MatrixLinearNs944, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (MatrixLinearNs726.matrix_linear_eq_lem_104 one), la, fun s =>
    (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change schemesCurvesDef_374 _ (schemes_curves_eq_lem_46 s) ≫ (φ _).schemesCurvesDef_356 =
    (schemesCurvesDef_374 _ (schemes_curves_eq_lem_46 s) ≫ SchemesCurvesGaloisNs2.schemesCurvesDef_356 _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem computable_eq_lem_842 : Computable computableDef_50 := by
  have h := computable_eq_lem_1036
  have f : Computable fun t : ℕ => t.factorial := LinearRecurrenceNatNs4.computable_eq_lem_1208 .id
  exact LinearRecurrenceNatNs4.computable_eq_lem_1048 h (LinearRecurrenceNatNs4.computable_eq_lem_1212 f
    (LinearRecurrenceNatNs4.computable_eq_lem_512 (LinearRecurrenceNatNs4.computable_eq_lem_1048
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 f h) (.const 1)) .id))

private theorem matrix_linear_prop_of_matrix_lem_62 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem Isomorphic.matrix_prop_lem_60 {K : schemesCurvesDef_174} [NumberField K] {A B : SchemesCurvesStruct128 K}
    (iso : Isomorphic A B) {e : ArtinGaloisStruct462 →+* ℂ}
    {g t : ℕ} (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) {χ : primeDef_36 K →* MatrixLinearNs726}
    {E E' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (ht : 2 * g ≤ t) (dual : CoreArithmeticNs522 F.complex t.factorial)
    (hE : MatrixLinearNs780 F.complex E t.factorial) (h_exp_le_hyp_114 : MatrixLinearNs780 F'.complex E' t.factorial)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) (inv' : ∀ s,
      MatrixLinearNs1224 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧ CombinatoricsGraphNs14 F.complex F'.complex a ∧
      (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (computableDef_50 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (computableDef_50 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, matrix_deriv_coeff_eq_lem⟩ := iso.matrix_exists_lem_84 F F'
  have card : Fintype.card (ConvexMeasureNs60 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', IsSubmoduleAbsExistsPred58, matrix_linear_eq_lem_2250, small⟩ :=
    MatrixCardStruct18 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_exp_le_hyp_114.matrixLinearDef_40 unit la) inv (fun s => (inv' s).matrixLinearDef_40 (matrix_deriv_coeff_eq_lem s)) fun s a ha =>
      (core_arithmetic_eq_lem_21912 K A A e g F F a ha).1 s
  have linear : CombinatoricsGraphNs14 F.complex F'.complex (a * u) := by
    unfold CombinatoricsGraphNs14 at *
    rw [tensor_liouville_eq_of_matrix_lem_20, mul_assoc, IsSubmoduleAbsExistsPred58, ← mul_assoc, la, mul_assoc]
  have pos := (h_exp_le_hyp_114.matrixLinearDef_40 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, matrix_linear_prop_of_matrix_lem_62 hE.positive small le_self_add,
    matrix_linear_prop_of_matrix_lem_62 pos (hE.computable_eq_lem_36 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [MatrixLinearNs944, tensor_liouville_eq_of_matrix_lem_20, ← mul_assoc, matrix_deriv_coeff_eq_lem s, mul_assoc, matrix_linear_eq_lem_2250 s, mul_assoc]

end CoreArithmeticNs2522

end

section

namespace CoreArithmeticNs2522

variable {β D S : ℕ → ℕ}

theorem core_arithmetic_eq_lem_14108 (h : ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun F => CoreArithmeticNs522 F.complex (D n).factorial) :
    CoreArithmeticNs1606 β fun n k => computableDef_50 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_exp_le_hyp_114 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.matrix_prop_lem_60 F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).polynomial_rings_eq_lem_88
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.polynomial_rings_eq_lem_88 d) (h_exp_le_hyp_114.polynomial_rings_eq_lem_88 d) inv inv'

namespace CoreArithmeticNs120

theorem core_arithmetic_eq_lem_18584 (s : ∀ n, AbelianHeightsNs130 (β n) n (S n)) :
    CoreArithmeticNs1606 β fun n k => IsCoreArithmeticEqPred2532 (β n) (S n) k :=
  core_arithmetic_eq_lem_14108 (D := fun n => abelianHeightsDef_206 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).abelian_heights_exists_lem_86 le_rfl K A e g F hb hg hK good).1

end CoreArithmeticNs120

end CoreArithmeticNs2522

end
