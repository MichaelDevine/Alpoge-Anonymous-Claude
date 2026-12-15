import Proofs.CombinatoricsGraph.CoreArithmeticInjNsCombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.MatrixLinearNs1854CombinatoricsGraphEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open OptimalSubvarieties.MatrixLinearNs1698 (polynomialRingsDef_562)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116 matrixMatrixDef_106)
variable {g r : ℕ}

lemma matrix_eq_lem_242 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R) (y : OptimalSubvarieties.MatrixLinearNs2262 g r R) : IsMvpolyPolyCardExistsPred10 (Fin r) A *ᵥ polynomialRingsDef_562 y = polynomialRingsDef_562 (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, IsMvpolyPolyCardExistsPred10, blockDiagonal_apply, polynomialRingsDef_562, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma matrix_eq_lem_986 {R : Type} [CommRing R] (u y : OptimalSubvarieties.MatrixLinearNs2262 g r R) : polynomialRingsDef_562 u ⬝ᵥ polynomialRingsDef_562 y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, polynomialRingsDef_562, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma matrix_linear_eq_of_matrix_lem_1064 {χ : MatrixLinearNs1734 r ℚ} (IsMatrixSumEqPred2 : χᵀ = χ) (w u : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) :
    (χ * matrixLinearDef_962 w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [matrixLinearDef_962, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, IsMatrixSumEqPred2, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma matrix_linear_eq_zero_of_submodule_matrix_lem {τ : ArtinGaloisNs1088 g} {D : ℕ} {P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} (h : MatrixLinearNs1698.MatrixLinearNs26 τ D P)
    {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} (hU : ∀ w, w ∈ U ↔ MatrixLinearNs1698.SchemesCurvesNs450 D P w) {χ : MatrixLinearNs1734 r ℤ} (hχ : ConvexMeasureNs724 χ U) {w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ}
    (hw : w ∈ U) : matrixMatrixDef_106 P *ᵥ polynomialRingsDef_562 (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have artin_galois_eq_lem_1714 : ∀ X : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ, matrixMatrixDef_106 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have matrix_linear_eq_lem_8048 : matrixMatrixDef_106 (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ)) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℚ) := by
    rw [← abs_lt_lem_258]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : matrixMatrixDef_106 P * matrixMatrixDef_106 P = (D : ℚ) • matrixMatrixDef_106 P := by
    rw [artin_galois_eq_lem_1714, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (matrixMatrixDef_106 P)ᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℚ) = IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℚ) * matrixMatrixDef_106 P := by
    have := congrArg matrixMatrixDef_106 h.2.2.1
    rwa [artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, map_mul, map_mul, ← artin_galois_eq_lem_1714 (IsMvpolyPolyCardExistsPred10 _ _), matrix_linear_eq_lem_8048] at this
  have IsMatrixSumEqPred2 : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℚ) *ᵥ (matrixMatrixDef_106 P *ᵥ polynomialRingsDef_562 (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (matrixMatrixDef_106 P *ᵥ x) (i, j))).2 (by
      change matrixMatrixDef_106 P *ᵥ (matrixMatrixDef_106 P *ᵥ x) = (D : ℚ) • matrixMatrixDef_106 P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_eq_lem_242]
    refine (matrix_eq_lem_986 (of fun i j => (matrixMatrixDef_106 P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((matrix_linear_eq_of_matrix_lem_1064 IsMatrixSumEqPred2 _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : AbelianHeightsNs14 g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → AbelianHeightsNs14 g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma matrix_linear_eq_zero_of_submodule_matrix_lem_4 {τ : ArtinGaloisNs1088 g} {D : ℕ} {P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} (h : MatrixLinearNs1698.MatrixLinearNs26 τ D P)
    {U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} (hU : ∀ w, w ∈ U ↔ MatrixLinearNs1698.SchemesCurvesNs450 D P w) {χ : MatrixLinearNs1734 r ℤ} (hχ : ConvexMeasureNs724 χ U) {w : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ}
    (hw : w ∈ submoduleMatrixSubmoduleDef ℝ U) : MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) *ᵥ polynomialRingsDef_562 w = (D : ℝ) • polynomialRingsDef_562 w ∧ 
      MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) *ᵥ polynomialRingsDef_562 (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, polynomialRingsDef_562 (a + b) = polynomialRingsDef_562 a + polynomialRingsDef_562 b := fun _ _ => rfl
  have core_arithmetic_eq_lem_9548 : ∀ (t : ℝ) (a : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ), polynomialRingsDef_562 (t • a) = t • polynomialRingsDef_562 a := fun _ _ => rfl
  have v0 : polynomialRingsDef_562 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, polynomialRingsDef_562, MatrixLinearNs790.submoduleMatrixMatrixDef_2, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (matrix_linear_eq_zero_of_submodule_matrix_lem h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, polynomialRingsDef_562, MatrixLinearNs790.submoduleMatrixMatrixDef_2, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, core_arithmetic_eq_lem_9548, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma sum_prod_ne_zero_lem_6 (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma matrix_sum_prod_eq_lem {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma sum_eq_lem_326 (s : ArtinGaloisNs1088 r) (A : MatrixLinearNs1734 r ℤ) : ∑ j, matrixLinearDef_906 s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : MatrixStruct54) : MatrixLinearNs1698.IsMatrixLinearEqPred192 := by
  intro E h0 h1 matrix_linear_eventually_of_submodule_lem_4 matrix_linear_iff_of_submodule_lem_24 polynomial_rings_le_lem_1756 matrix_linear_le_lem_2338 dg g
  refine MatrixLinearNs1698.supp_le_lem_24 (val_prod_le_lem E h0 h1 polynomial_rings_le_lem_1756 matrix_linear_le_lem_2338 dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, matrix_linear_iff_of_submodule_lem_24⟩ := matrix_linear_iff_of_submodule_lem_24 g r
  obtain ⟨c₁, b₁⟩ := (MatrixLinearNs1698.CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.add (((((MatrixLinearNs1698.CoreArithmeticInjNs2.const 4).mul ((MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.pow e).pow 2)).mul MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).add MatrixLinearNs1698.CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow c)).add
    ((((MatrixLinearNs1698.CoreArithmeticInjNs2.const (2 * r * c)).mul ((((MatrixLinearNs1698.CoreArithmeticInjNs2.const r).mul MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).pow 2).add MatrixLinearNs1698.CoreArithmeticInjNs2.mvpoly_poly_eq_lem)).mul (MatrixLinearNs1698.CoreArithmeticInjNs2.const (C + 2))).add
      ((MatrixLinearNs1698.CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul (MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.pow e)).pow (Fintype.card (artinGaloisDef_1040 g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 mvpolyPolyMvpolyDef_40 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have norm_sum_le_of_compact_lem_2 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at norm_sum_le_of_compact_lem_2
  obtain ⟨D, P, hD, pj, hU⟩ := matrix_linear_iff_of_submodule_lem_24 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have CoreArithmeticNs646 := pj.1
  have h_ne_zero_hyp_1782 : (D : ℝ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (artinGaloisDef_1040 g × Fin r) := by positivity
  have core_arithmetic_exists_lem_1208 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have polynomial_rings_eq_lem_2634 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_step_hyp_51522 => ?_⟩
  have a1 : MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [MatrixLinearNs790.submoduleMatrixMatrixDef_2, matrixMatrixDef_106, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have norm_iff_lem_82 : ∀ {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R), IsMvpolyPolyCardExistsPred10 (Fin r) (-A) = -IsMvpolyPolyCardExistsPred10 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_step_hyp_7516, key⟩ := matrix_linear_eventually_of_submodule_lem_4.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨CoreArithmeticNs646, by
    have core_arithmetic_ne_zero_lem_70 : Pᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [norm_iff_lem_82, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, core_arithmetic_ne_zero_lem_70]
    rw [pj.2.2.1]; module, by
    have : IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 (tau_2 T)) * MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) * IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 (tau_2 T)) := pj.2.2.2
    change _ * MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ = MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ * _
    rw [a1, norm_iff_lem_82]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show OptimalSubvarieties.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have MatrixLinearNs996 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_hyp_3136, fd, le, IsHasSumEqPred, abs_mem_lem_412, IsAbsEqZeroPred22, IsConvexMeasureExistsPred82, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero MatrixLinearNs996)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have matrix_linear_eq_lem_4104 : ∀ i j, submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀) i j = v₀ i j / q := fun i j => by simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
  have card_prod_le_lem_40 : ∀ (A : MatrixLinearNs1734 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : artinGaloisDef_1040 g × Fin r → ℤ,
      ConvexMeasureSitesNs2 k' Z (r * a) (r * a) ((∏ j, SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem N' fun i => x (i, j)) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T))
        fun i => polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := ConvexMeasureSitesNs2.sum_prod_mem_of_mvpoly_poly_lem (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => core_arithmetic_le_lem_36 (tau_2 T) (matrix_linear_exists_lem N' fun i => x (i, j)) ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) *ᵥ artinGaloisDef_98 fun i => A i j) *
        ex (matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := combinatorics_graph_exists_lem_152 d MatrixLinearNs996 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := combinatorics_graph_exists_lem_152 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ MatrixLinearNs996 (v₀ *ᵥ fun i => A i j)
      rw [← matrix_linear_eq_lem_5244 v₀ matrix_linear_eq_lem_4104, matrix_linear_ne_zero_lem_858] at e2
      rw [idealDef_4, combinatorics_graph_eq_lem_4416, e1, e2, ← artin_galois_lt_lem_932, mul_div_assoc]
      exact ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_3666 MatrixLinearNs996 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← matrix_sum_prod_eq_lem, ← Finset.sum_div] at this
    simp only [card_le_of_mvpoly_poly_lem_46]
    exact this
  have mvpolyPolyDef_720 := ((MatrixLinearNs1854.abs_lt_lem_182 E.fr.val_fld_5668 E.fr.val_fld_4032 (MatrixLinearNs1854.convexMeasureDef_34 E.fr.val_fld_5668) g).2 _ hτ).1
  have h_eq_hyp_5274 := nz _ _ _ _ g mvpolyPolyDef_720 (MatrixLinearNs1854.deriv_eq_lem_18 g _ hτ)
  have two : ∀ A B : MatrixLinearNs1734 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) - (D : ℝ) • 1) *ᵥ polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ ConvexMeasureSitesNs2 k' Z (r * a) (r * a) F ∧
      ConvexMeasureSitesNs2 k' Z (r * a + (Finset.univ : Finset (artinGaloisDef_1040 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_eq_hyp_5274 fun i => polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, linear_recurrence_eq_lem_486⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_486 (polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at linear_recurrence_eq_lem_500
    refine ⟨_, _, ?_, card_prod_le_lem_40 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 _ fun m => ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (card_prod_le_lem_40 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (sum_prod_ne_zero_lem_6 _)) (pow_ne_zero _ h_step_hyp_3136)
      have : matrix_linear_exists_lem 2 (fun i => ((η j i : ℕ) : ℤ)) = MatrixLinearNs790.det_eq_lem_278 (η j) := by ext i; simp [matrix_linear_exists_lem, MatrixLinearNs790.det_eq_lem_278]
      rw [this]; exact mul_ne_zero (tensor_liouville_ne_zero_lem_10 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← linear_recurrence_eq_lem_500]
      ring
  obtain ⟨r1, r2⟩ := matrix_linear_eq_zero_of_submodule_matrix_lem_4 pj hU hχ mem
  have va : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, polynomialRingsDef_562 (a + b) = polynomialRingsDef_562 a + polynomialRingsDef_562 b := fun _ _ => rfl
  have core_arithmetic_eq_lem_9548 : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, polynomialRingsDef_562 (a - b) = polynomialRingsDef_562 a - polynomialRingsDef_562 b := fun _ _ => rfl
  have submoduleDef_248 : ∀ (R : Type) [CommRing R] (A : MatrixLinearNs1734 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have matrix_linear_le_lem_2040 : ∀ i j, |(1 : MatrixLinearNs1734 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, artinGaloisDef_144, matrix_linear_eq_lem_3834, h_step_hyp_17594, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [matrix_linear_le_lem_2040 i j, h_step_hyp_51522 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [matrix_linear_le_lem_2040 i j, h_step_hyp_51522 i j])) (by
      rw [submoduleDef_248, submoduleDef_248, map_add, map_sub, map_one, ← submoduleDef_248, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), core_arithmetic_eq_lem_9548,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_ne_zero_hyp_1782]
      module)
  obtain ⟨F', G', PolynomialRingsNs1186, h_step_hyp_63452, h_step_hyp_1100, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [submoduleDef_248, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (sum_prod_ne_zero_lem_6 _)] at e2
  have IsMatrixSumEqPred2 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * idealDef_4 T (matrixMatrixDef_222 q v₀)).trace +
      (∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_eq_lem_326, sum_eq_lem_326, submoduleDef_248, submoduleDef_248 ℂ (1 - χ), map_add, map_sub, map_one, ← submoduleDef_248]
    simp only [transpose_add, transpose_sub, transpose_one, IsMatrixSumEqPred2, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (idealDef_4 T (matrixMatrixDef_222 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166, ← mul_assoc, mul_left_inj' (sum_prod_ne_zero_lem_6 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨core_arithmetic_ne_zero_lem_186, ht⟩ := combinatorics_graph_le_lem_2992 (k := k') (x := ![1, β]) h1 IsAbsEqZeroPred22 (mul_ne_zero (mul_ne_zero h_step_hyp_7516 PolynomialRingsNs1186) artinGaloisDef_144)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_step_hyp_1100.mul matrix_linear_eq_lem_3834, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_step_hyp_17594.mul h_step_hyp_63452⟩)
  have := pt.2.1
  have p0 := combinatorics_graph_le_lem_410 h0 (artin_galois_prop_lem_1316 h0 (ne T hT) pt.2.2.2.1).2
  have h_le_hyp_6132 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast mvpolyPolyMvpolyDef_40.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, IsHasSumEqPred.trans (Nat.mul_le_mul_left _ ?_), by simpa using core_arithmetic_ne_zero_lem_186 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have core_arithmetic_exists_lem_182 : ((Finset.univ : Finset (artinGaloisDef_1040 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (artinGaloisDef_1040 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have matrix_linear_eq_lem_13958 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [matrix_linear_eq_lem_13958, Nat.cast_add C] at norm_sum_le_of_compact_lem_2
    generalize r * a = b at ht norm_sum_le_of_compact_lem_2
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right norm_sum_le_of_compact_lem_2 (by linarith))
    have := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg matrix_linear_ne_zero_lem_334 p0, mul_nonneg core_arithmetic_exists_lem_1208 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end OptimalSubvarieties.CoreArithmeticInjNs
