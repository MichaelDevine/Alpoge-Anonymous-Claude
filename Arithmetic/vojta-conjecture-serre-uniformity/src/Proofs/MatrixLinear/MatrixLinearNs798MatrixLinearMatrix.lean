module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.MatrixLinearNs798
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem matrix_linear_prop_of_matrix_lem_232 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : MatrixLinearAlgebraNs2 x V U G) (hG : G' ≤ G) : MatrixLinearAlgebraNs2 x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace MatrixLinearNs1414

theorem sum_eq_lem_1676 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [CoreArithmeticNs62.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem sum_mem_lem_2000 {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem lin_indep_matrix_eq_lem_6 (h_step_hyp_21180 : MvpolyPolySumStruct8) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (PolynomialRingsSizedNs.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 h_step_hyp_21180 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [sum_mem_lem_2000, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem sum_eq_of_matrix_lem_236 (h_step_hyp_21180 : MvpolyPolySumStruct8) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.SchemesCurvesNs180 a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.MatrixLinearNs2330 X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.MatrixLinearNs2330 X L (w c (𝒢.T i))) :
    𝒢.polynomial_rings_eq_lem_4394 w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (PolynomialRingsSizedNs.polynomial_rings_eq_lem_6296 h_step_hyp_21180 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(h_step_hyp_21180 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [sum_mem_lem_2000]
    simp [Derivation.smul_apply]
  simp only [Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact sum_eq_lem_1676 _ _ _ (fun i => (hw c i).1) hDf

theorem matrix_det_eq_lem_342 (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.SchemesCurvesNs180 a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.WittSubspaceNs64 X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := lin_indep_matrix_eq_lem_6 h_step_hyp_21180 hw.1
  have hrank := (h_finrank_le_hyp_46 ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem matrix_linear_le_lem_2320 {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem matrix_linear_le_lem_896 {a L : ℕ} (hL : 0 < L) : L + sumDef_256 a 2 ≤ sumDef_256 a 9 * L := by
  have h_eq_hyp_3496 : sumDef_256 a 9 = sumDef_256 a 2 * sumDef_256 a 7 := PolynomialRingsSizedNs.polynomial_rings_le_lem_1240 a 2 7
  have h7 : 7 ≤ sumDef_256 a 7 := PolynomialRingsSizedNs.polynomial_rings_le_lem_1780 a 7
  have h2 : 1 ≤ sumDef_256 a 2 := PolynomialRingsSizedNs.polynomial_rings_le_lem_1688 a 2
  rw [h_eq_hyp_3496]
  generalize sumDef_256 a 2 = c2 at h2 ⊢
  generalize sumDef_256 a 7 = matrix_linear_prop_lem_1382 at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem matrix_prop_lem_34 (h_eq_hyp_9156 : IsMatrixDetNeZeroPred6) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : MatrixLinearAlgebraNs2 x W U G) :
    MatrixLinearAlgebraNs2 x (Matrix.fromRows (matrixDef_270 ι) W) U G := by
  classical
  exact h_eq_hyp_9156.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (matrixDef_270 ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, matrixDef_270]) (by simp) (by simp) h

end MatrixLinearNs1414

open MatrixLinearNs1414 in
theorem matrix_linear_not_lem_24 (h_step_hyp_53688 : PolynomialRingsNs52) (h_mem_hyp_440 : CoreArithmeticNs1122) (h_eq_hyp_9156 : IsMatrixDetNeZeroPred6) (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.IsMatrixLinearPropPred40 a X L (sumDef_256 a 9 * L) J) (hF : 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.IsMatrixLinearEqPred1998 f v u G) : ¬ MatrixLinearAlgebraNs2 (𝒢.z.val ∘ f) (matrixDef_270 ι) (𝒢.polynomial_rings_eq_lem_4394 v f) (2 * J) := by
  classical
  intro h_eq_hyp_1620
  obtain ⟨primeDef_116, h_step_hyp_39782, h_step_hyp_6928, -⟩ := hF
  obtain ⟨hs, h_lt_hyp_154, h_le_hyp_4022, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using h_step_hyp_6928.2
  have h_eq_hyp_3486 := (h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.2.2 (sumDef_256 a 9 * L) J hD
  have hL' : L ≤ sumDef_256 a 9 * L := Nat.le_mul_of_pos_left L (PolynomialRingsSizedNs.abelian_heights_le_lem_298 a 9)
  have h_eq_hyp_32 : 9 ≤ sumDef_256 a 9 := PolynomialRingsSizedNs.polynomial_rings_le_lem_1780 a 9
  have hL2 : 2 ≤ sumDef_256 a 9 * L := by nlinarith
  have h_eq_hyp_6070 : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (sumDef_256 a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (matrix_linear_le_lem_2320 hL2)
    have h_le_hyp_11796 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (sumDef_256 a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have diff_on_diff_exists_lem_8 : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (sumDef_256 a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (sumDef_256 a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (sumDef_256 a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8.le hpos
      _ ≤ J := h_eq_hyp_3486.1
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) h_eq_hyp_6070
  have hk : L + sumDef_256 a 2 ≤ sumDef_256 a 9 * L := matrix_linear_le_lem_896 h_le_hyp_4022
  have h_le_hyp_668 : 𝒢.SchemesCurvesNs180 a X L 2 := (h_eq_hyp_3486.2 a L 0 hs h_lt_hyp_154 h_le_hyp_4022).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.WittSubspaceNs64 X L fun c => Sum.elim v u (e c) := PolynomialRingsSizedNs.polynomial_rings_prop_of_inj_lem_44 h_step_hyp_6928.1 e e.injective
  have hrows := sum_eq_of_matrix_lem_236 h_step_hyp_21180 (by omega) h_le_hyp_668 (fun l => (primeDef_116.1.2 l).1) hw.2
  have hunit := matrix_det_eq_lem_342 h_step_hyp_21180 h_finrank_le_hyp_46 h_le_hyp_668 hw
  set IsPolynomialRingsExistsPred208 := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with h_step_hyp_38658
  have h_lin_indep_hyp_34 : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at h_step_hyp_39782
    have h_inj_hyp_286 : Function.Injective IsPolynomialRingsExistsPred208.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact h_inj_hyp_286 (h_step_hyp_39782 h)
  have hsub : (Matrix.fromRows (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f)).submatrix e id =
      𝒢.polynomial_rings_eq_lem_4394 (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.polynomial_rings_eq_lem_4394, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (primeDef_116.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have h_lin_indep_hyp_106 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (matrixDef_270 ι) (𝒢.polynomial_rings_eq_lem_4394 v f)) (𝒢.polynomial_rings_eq_lem_4394 u f)).row := by
    convert h_lin_indep_hyp_34.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.polynomial_rings_eq_lem_4394]
    · simp [σ, Germ.polynomial_rings_eq_lem_4394]
  have matrix_linear_le_lem_250 := h_mem_hyp_440 ι Empty (Fin r) β (𝒢.z.val ∘ f) (matrixDef_270 ι) (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f) G (2 * J) hx h_lin_indep_hyp_106
    (matrix_prop_lem_34 h_eq_hyp_9156 hQ) h_eq_hyp_1620
  have h_step_hyp_39484 : 𝒢.CoreArithmeticNs36 X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact PolynomialRingsSizedNs.polynomial_rings_prop_of_inj_lem_44 (PolynomialRingsSizedNs.polynomial_rings_eq_lem_6296 h_step_hyp_21180 𝒢 (by omega)) _ (Equiv.injective _)
  refine h_step_hyp_53688 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD primeDef_116 h_step_hyp_39484 (fun i => i.elim) h_step_hyp_39782 ?_
  refine h_eq_hyp_9156.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (matrixDef_270 ι)
    (Matrix.fromRows (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f)) (matrixDef_270 ι) (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f) 0 0 IsPolynomialRingsExistsPred208⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det IsPolynomialRingsExistsPred208 hunit).ne_zero matrix_linear_le_lem_250
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have log_height_le_lem_26 : J / a ≤ J := div_le_self matrix_eq_zero_lem_168 (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem det_exists_of_lin_indep_matrix_lem (hPL : MatrixLinearNs12.WittSubspaceNs188) (h_step_hyp_30772 : WittSubspaceNormsNs4) (core_arithmetic_eq_lem_21894 : ValStruct28) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : CombinatoricsGraphNs1036 x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (abelianHeightsDef_496 x V I).det ≠ 0 ∧ ∀ i, padicNormAbsPrimeDef w (((abelianHeightsDef_496 x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := core_arithmetic_eq_lem_21894 ℚ ι κ (MatrixLinearNs12.norm_iff_lem w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : WittSubspaceNs514 w 1 x ((abelianHeightsDef_496 x V I)⁻¹ i ᵥ* V) := by
    refine ((h_step_hyp_30772 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem log_height_le_of_matrix_lem (hFH : LogHeightMatrixDetStruct) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (h_step_hyp_24042 : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : CombinatoricsGraphNs1036 x V (Real.exp (-Λ)) θ) (hng : ¬ MatrixLinearAlgebraNs2 x (matrixDef_270 ι) V (2 * J)) (I : Fin r → ι)
    (hI : (abelianHeightsDef_496 x V I).det ≠ 0) : logHeight ((abelianHeightsDef_496 x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) hr
  have hS' : CombinatoricsGraphNs1036 x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le matrix_eq_zero_lem_168 (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end Arithmetic2.V.SharpForm.MatrixLinearNs798
