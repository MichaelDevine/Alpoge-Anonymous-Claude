import Proofs.MatrixLinear.MatrixLinearNs496Count2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs496
open ArtinGaloisNs1868.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev abelianHeightsDef_240 (c : MatrixLinearNs1722 W f) : Type := (V : ↥(tot_deg_sum_prod_exists_lem W f)) → ↥(matrixDef_200 (c.E V.1))

theorem matrix_linear_exists_lem_462 {V : Comp2 L W} (b : MatrixLinearNs118 L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem matrix_linear_le_lem_42 (c : MatrixLinearNs1722 W f) {b : MatrixLinearNs118 L W} (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) {z : b.1.PolynomialRingsStruct14}
    (hz : z ∈ matrixDef_200 (c.E b.1)) : b.2.1 (z / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) ≤ 1 := by
  have t0 : b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)) ≠ 0 := b.1.val_iff_lem_198.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := artin_galois_iff_lem_392.1 hz b.2
  rw [c.closed b hb, CoreArithmeticNs226.nat_deg_exists_lem, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem polynomial_rings_iff_lem_318 {V : Comp2 L W} (P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14) : P.ev 0 = 0 := P.mvpoly_poly_eq_lem_994 (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {V : Comp2 L W} (P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14) {z : V.PolynomialRingsStruct14} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.matrix_linear_prop_lem_644 (abs_le_lem_1042 P a) hz, P.mvpoly_poly_eq_lem_994 (a := a) (by simp)]

theorem matrix_linear_eq_lem_6598 (c : MatrixLinearNs1722 W f) {b : MatrixLinearNs118 L W} (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (z z' : ↥(matrixDef_200 (c.E b.1))) :
    b.2.ev (((z + z' : ↥(matrixDef_200 (c.E b.1))) : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) =
      b.2.ev ((z : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) + b.2.ev ((z' : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.matrix_linear_eq_lem_3936 (matrix_linear_le_lem_42 c hb z.2) (matrix_linear_le_lem_42 c hb z'.2)

theorem matrix_linear_eq_lem_10072 (c : MatrixLinearNs1722 W f) {b : MatrixLinearNs118 L W} (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (a : ResidueField W)
    (z : ↥(matrixDef_200 (c.E b.1))) : b.2.ev (((a • z : ↥(matrixDef_200 (c.E b.1))) : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) =
      a * b.2.ev ((z : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_856 _ (matrix_linear_le_lem_42 c hb z.2) a

def mvpolyPolyDef_454 (c : MatrixLinearNs1722 W f) {b : MatrixLinearNs118 L W} (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) :
    ↥(matrixDef_200 (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.PolynomialRingsStruct14) / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)))
  map_add' z z' := matrix_linear_eq_lem_6598 c hb z z'
  map_smul' a z := matrix_linear_eq_lem_10072 c hb a z

def matrixLinearDef_226 (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f) :
    abelianHeightsDef_240 c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (mvpolyPolyDef_454 c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(tot_deg_sum_prod_exists_lem W f)))

theorem matrix_linear_eq_lem_1798 (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f) (y : abelianHeightsDef_240 c)
    (b : ↥N) : matrixLinearDef_226 c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.PolynomialRingsStruct14) / b.1.1.zmodZmodDef (c.t (b.1.core_arithmetic_eq_lem_236 f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem witt_subspace_eq_lem_1190 (matrix_eq_zero_lem_168 : ConvexMeasureNs280) (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f)
    (V : Comp2 L W) (hV : V ∈ tot_deg_sum_prod_exists_lem W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (core_arithmetic_eq_lem_15176 : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (matrixLinearDef_226 c N hN) := by
  let cardSumZmodDef : Finset (CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14) := N.preimage (fun P => (⟨V, P⟩ : MatrixLinearNs118 L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have h_step_hyp_50254 : ∀ P, P ∈ cardSumZmodDef ↔ (⟨V, P⟩ : MatrixLinearNs118 L W) ∈ N := fun P => Finset.mem_preimage
  let a : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 → ResidueField W := fun P =>
    if hP : P ∈ cardSumZmodDef then v ⟨⟨V, P⟩, (h_step_hyp_50254 P).1 hP⟩ else 0
  let tt : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 → V.PolynomialRingsStruct14 := fun P => V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f))
  let α : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 → V.PolynomialRingsStruct14 := fun P => if P ∈ cardSumZmodDef then algebraMap _ _ (a P) * tt P else 0
  let E' : CoreArithmeticNs1746 (ResidueField W) V.PolynomialRingsStruct14 := c.E V - ∑ P ∈ cardSumZmodDef, IsConvexMeasureExistsPred2 P
  have matrix_linear_exists_lem_288 : ∀ P ∈ cardSumZmodDef, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (IsConvexMeasureExistsPred2 P) P ≤ (∑ P' ∈ cardSumZmodDef, IsConvexMeasureExistsPred2 P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (IsConvexMeasureExistsPred2 P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have h_le_hyp_13928 : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : cardSumZmodDef.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : MatrixLinearNs118 L W))
      (fun P hP => Finset.mem_filter.2 ⟨(h_step_hyp_50254 P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have IsPolyCoeffNatDegLePred6 : 2 * (genus (ResidueField W) V.PolynomialRingsStruct14 : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = genus (ResidueField W) V.PolynomialRingsStruct14 := rfl
    omega
  have matrix_linear_exists_lem_1318 : ∀ P, tt P ≠ 0 := fun P => V.val_iff_lem_198.2 (c.unit ⟨V, P⟩ hV)
  have polynomial_rings_eq_lem_148 : ∀ P, c.E V P = -P.nat_deg_exists_lem (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ MatrixLinearNs2008 (c.E V) := by
    intro P
    by_cases hP : P ∈ cardSumZmodDef
    · simp only [α, hP, ite_true]
      rw [polynomial_rings_eq_lem_148 P, CoreArithmeticNs226.nat_deg_exists_lem, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (matrix_linear_exists_lem_1318 P)), map_mul]
      exact mul_le_of_le_one_left' (abs_le_lem_1042 P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (matrix_eq_zero_lem_168 (ResidueField W) V.PolynomialRingsStruct14).2 (c.E V) E' h_le_hyp_13928 IsPolyCoeffNatDegLePred6 α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨matrix_linear_eq_lem_4104, hb⟩
  rw [matrix_linear_eq_lem_1798]
  by_cases e : matrix_linear_eq_lem_4104.1 = V
  · obtain ⟨P, rfl⟩ := matrix_linear_exists_lem_462 matrix_linear_eq_lem_4104 e
    have hP : P ∈ cardSumZmodDef := (h_step_hyp_50254 P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(tot_deg_sum_prod_exists_lem W f) => ↥(matrixDef_200 (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(matrixDef_200 (c.E V))) : V.PolynomialRingsStruct14) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply CoreArithmeticNs226.mvpoly_poly_eq_lem_994
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.PolynomialRingsStruct14 (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.PolynomialRingsStruct14 (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [matrix_linear_exists_lem_1318 P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.sum_eq_zero_lem_206 z0, WithZero.exp_le_exp] at h1
      have h2 := matrix_linear_exists_lem_288 P hP
      rw [polynomial_rings_eq_lem_148 P] at h2
      rw [← CoreArithmeticNs226.val_lt_lem_2 _ (div_ne_zero z0 (matrix_linear_exists_lem_1318 P)), div_eq_mul_inv, CoreArithmeticNs226.artin_galois_ne_zero_lem_4 _ z0 (inv_ne_zero (matrix_linear_exists_lem_1318 P)),
        ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
      linarith
  · rw [core_arithmetic_eq_lem_15176 ⟨matrix_linear_eq_lem_4104, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact polynomial_rings_iff_lem_318 _

theorem inj_mem_lem_8 (matrix_eq_zero_lem_168 : ConvexMeasureNs280) (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W)) (hN : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f)
    [Fintype ↥(tot_deg_sum_prod_exists_lem W f)] (G : Set (Comp2 L W))
    (hG : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (core_arithmetic_eq_lem_15176 : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (matrixLinearDef_226 c N hN) := by
  have e : v = ∑ V : ↥(tot_deg_sum_prod_exists_lem W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(tot_deg_sum_prod_exists_lem W f))]
    · simp
    · intro V _ coeff_ne_zero_of_val_lem
      have : ¬ b.1.1 = V.1 := fun e => coeff_ne_zero_of_val_lem (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases h_mem_hyp_248 : V.1 ∈ G
  · exact witt_subspace_eq_lem_1190 matrix_eq_zero_lem_168 c N hN V.1 V.2 (hG _ V.2 h_mem_hyp_248) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact core_arithmetic_eq_lem_15176 b (hb ▸ h_mem_hyp_248)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs496
