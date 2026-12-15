import Proofs.CoreArithmetic.CoreArithmeticNs2522InjEqPred4
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIffPred14
import Proofs.TensorLiouville.CoreArithmeticNs2522TensorLiouvilleMatrix
import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankNeZero

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4

section WittSubspaceLawsNs8
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem matrix_linear_eq_of_matrix_lem_536 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem MatrixLinearNs780.matrixLinearDef_40 (h : MatrixLinearNs780 j' E k) (unit : IsUnit a) (linear : CombinatoricsGraphNs14 j j' a) :
    MatrixLinearNs780 j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', h_exp_le_hyp_114⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← matrix_linear_eq_of_matrix_lem_536, ← matrix_linear_eq_of_matrix_lem_536] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, h_exp_le_hyp_114, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem MatrixLinearNs1224.matrixLinearDef_40 {r r' : Matrix κ κ MatrixLinearNs726} {c : MatrixLinearNs726} (h : MatrixLinearNs1224 r' c E E)
    (ha : MatrixLinearNs944 r r' a a) : MatrixLinearNs1224 r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold MatrixLinearNs1224 MatrixLinearNs944 at *
  rw [matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end WittSubspaceLawsNs8

open CategoryTheory

private theorem matrix_linear_prop_lem_1400 {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K} {f : A.X ⟶ B.X} {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : IsInjEqPred4 φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem Isomorphic.matrix_exists_lem_84 {K : AlgClosureLoc10} [NumberField K] {A B : SchemesCurvesNs602 K} (h : Isomorphic A B) {e : AlgebraicNumbers →+* ℂ} {g : ℕ}
    (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) : ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧
      CombinatoricsGraphNs14 F.complex F'.complex a ∧ ∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : CoreArithmeticNs1034 B => (Additive.ofMul (P.hom ≫ f.inv) : CoreArithmeticNs1034 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : CoreArithmeticNs1034 B => (Additive.ofMul (P.hom ≫ f.inv) : CoreArithmeticNs1034 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.core_arithmetic_exists_lem_346 F' (matrix_linear_prop_lem_1400 hφ)
  obtain ⟨b, -, hb⟩ := F'.core_arithmetic_exists_lem_346 F (matrix_linear_prop_lem_1400 (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.IsMatrixMatrixEqPred8 F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [matrix_linear_eq_of_matrix_lem_536, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.IsMatrixMatrixEqPred8 F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 h₁ h₂ 1).2 fun _ _ => rfl
  rw [MatrixLinearNs944, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (MatrixLinearNs726.matrix_linear_eq_lem_104 one), la, fun s =>
    (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change schemesCurvesDef_860 _ (schemes_curves_eq_lem_3324 s) ≫ (φ _).hom = (schemesCurvesDef_860 _ (schemes_curves_eq_lem_3324 s) ≫ ArtinGaloisNs1088.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def computableDef_50 (t : ℕ) : ℕ := computableDef_14 t + t.factorial * (t.factorial * computableDef_14 t + 1) ^ t

theorem computable_eq_lem_842 : Computable computableDef_50 := by
  have h := computable_eq_lem_1036
  have f : Computable fun t : ℕ => t.factorial := LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 .id
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add h (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul f (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul f h) (.const 1)) .id))

private theorem matrix_linear_prop_of_matrix_lem_62 {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem Isomorphic.matrix_prop_lem_60 {K : AlgClosureLoc10} [NumberField K] {A B : SchemesCurvesNs602 K} (iso : Isomorphic A B) {e : AlgebraicNumbers →+* ℂ}
    {g t : ℕ} (F : SchemesCurvesNs684 A e g) (F' : SchemesCurvesNs684 B e g) {χ : CoreArithmeticNs92 K →* MatrixLinearNs726}
    {E E' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (ht : 2 * g ≤ t) (dual : CoreArithmeticNs522 F.complex t.factorial)
    (hE : MatrixLinearNs780 F.complex E t.factorial) (h_exp_le_hyp_114 : MatrixLinearNs780 F'.complex E' t.factorial)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) (inv' : ∀ s, MatrixLinearNs1224 (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, IsUnit a ∧ CombinatoricsGraphNs14 F.complex F'.complex a ∧
      (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (computableDef_50 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (computableDef_50 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, matrix_deriv_coeff_eq_lem⟩ := iso.matrix_exists_lem_84 F F'
  have card : Fintype.card (ConvexMeasureNs60 g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', IsSubmoduleAbsExistsPred58, matrix_linear_eq_lem_2250, small⟩ := MatrixCardStruct18 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (h_exp_le_hyp_114.matrixLinearDef_40 unit la) inv (fun s => (inv' s).matrixLinearDef_40 (matrix_deriv_coeff_eq_lem s)) fun s a ha => (core_arithmetic_eq_lem_21912 K A A e g F F a ha).1 s
  have linear : CombinatoricsGraphNs14 F.complex F'.complex (a * u) := by
    unfold CombinatoricsGraphNs14 at *
    rw [matrix_linear_eq_of_matrix_lem_536, mul_assoc, IsSubmoduleAbsExistsPred58, ← mul_assoc, la, mul_assoc]
  have pos := (h_exp_le_hyp_114.matrixLinearDef_40 (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, matrix_linear_prop_of_matrix_lem_62 hE.positive small le_self_add,
    matrix_linear_prop_of_matrix_lem_62 pos (hE.computable_eq_lem_36 t.factorial_ne_zero pos small card) le_add_self⟩
  rw [MatrixLinearNs944, matrix_linear_eq_of_matrix_lem_536, ← mul_assoc, matrix_deriv_coeff_eq_lem s, mul_assoc, matrix_linear_eq_lem_2250 s, mul_assoc]

theorem matrix_linear_eq_of_computable_lem_2 {β : ℕ → ℕ} (hβ : Computable β) (b : IsComputableExistsPred172 β) : IsMatrixComputableExistsPred2 β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => computableDef_50 (H n + k + 2 * β n), computable_eq_lem_842.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_exp_le_hyp_114 inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.matrix_prop_lem_60 F F' (by omega) ((b n K A e g F hb hg hK good).1.polynomial_rings_eq_lem_88
    (Nat.factorial_dvd_factorial (by omega))) (hE.polynomial_rings_eq_lem_88 d) (h_exp_le_hyp_114.polynomial_rings_eq_lem_88 d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end CoreArithmeticNs2522
