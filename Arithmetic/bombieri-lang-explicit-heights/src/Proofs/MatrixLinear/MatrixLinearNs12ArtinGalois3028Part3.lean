module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.MatrixLinear.CoreArithmeticNs24Matrix186
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs24 (matrixDef_186 det_ne_zero_lem_10 matrix_linear_eq_of_sum_lem_30 matrix_linear_eq_of_matrix_det_lem_106
  matrix_linear_eq_of_sum_lem_70)
open Fintype (card)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hX.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hX.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hX.size.2.2 i)⟩

private theorem abelian_heights_prop_lem_436 {X : ComplexAnalyticNs64} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (matrix_eq_zero_lem_168 : 0 ≤ J) (hX : X.IsWittSubspaceLePred144 g J) :
    X.IsWittSubspaceLePred144 g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem abelian_heights_le_lem_194 {X : ComplexAnalyticNs64} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.CombinatoricsGraphNs372 g Φ) :
    X.CombinatoricsGraphNs372 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => artin_galois_prop_lem_3028 h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem combinatorics_graph_prop_lem_842 {X : ComplexAnalyticNs64} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) : X.MatrixLinearNs220 g' v :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun a i => artin_galois_prop_lem_3028 h (core_arithmetic_eq_lem_15176.2.2 a i)⟩

private def artinGaloisDef_576 (X : ComplexAnalyticNs64) (h : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem core_arithmetic_eq_lem_13166 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : AlgOfSize g X.y a) (hb : AlgOfSize g X.y b) :
    AlgOfSize (G g) X.y (a + b) ∧ AlgOfSize (G g) X.y (a * b) ∧ AlgOfSize (G g) X.y (-a) ∧
      AlgOfSize (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, core_arithmetic_eq_lem_23628⟩ := hL.1 (artinGaloisDef_576 X hi) g a b ha hb; ⟨h1, h2, h3, h4, core_arithmetic_eq_lem_23628⟩

private theorem matrix_linear_prop_lem_1288 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize (G g) X.y (0 : X.K) ∧ AlgOfSize (G g) X.y (1 : X.K) := by
  have hm := (core_arithmetic_eq_lem_13166 hL hi (matrix_linear_le_lem_1434 hg) (matrix_linear_le_lem_1434 hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem combinatorics_graph_prop_lem_1058 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hD : IsSumExistsPred128 G) {X : ComplexAnalyticNs64}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) {f : X.K}
    (hf : AlgOfSize g X.y f) (a : Fin r) : AlgOfSize (G^[3] g) X.y (v a f / f) := by
  have hf₁ : AlgOfSize (G g) X.y f := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 g).le hf
  have hvf : AlgOfSize (G (G g)) X.y (v a f) :=
    artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le ((hD X g (Fin r) v hX core_arithmetic_eq_lem_15176).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (core_arithmetic_eq_lem_13166 hL hX.indep hvf (core_arithmetic_eq_lem_13166 hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem matrix_linear_prop_of_matrix_det_lem_50 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, AlgOfSize g X.y (M a k)) (h_supp_mem_hyp_60 : ∀ a k, AlgOfSize g X.y (N a k))
    (hγ : ∀ k, AlgOfSize g X.y (γ k)) (k : Fin r) : AlgOfSize (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with h_step_hyp_60346
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with h_step_hyp_54758
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with h_step_hyp_6264
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [h_step_hyp_60346, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have h_step_hyp_49166 : A *ᵥ Sum.elim x γ = b := by
    rw [h_step_hyp_60346, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [h_step_hyp_6264, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, h_step_hyp_54758, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, h_step_hyp_54758]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← h_step_hyp_49166, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := matrix_linear_prop_lem_1288 hL hi hg
  have up : ∀ {z : X.K}, AlgOfSize g X.y z → AlgOfSize (G g) X.y z := fun hz => artin_galois_prop_lem_3028 (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g).le hz
  have hAs : ∀ p q, AlgOfSize (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (core_arithmetic_eq_lem_13166 hL hi (h_supp_mem_hyp_60 a c) (h_supp_mem_hyp_60 a c)).2.2.1
    · exact h0
    · simp only [h_step_hyp_60346, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, AlgOfSize (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G (G g)) X.y A.det := (hL.2.1 (artinGaloisDef_576 X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have h_det_eq_hyp_18 : AlgOfSize (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (artinGaloisDef_576 X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : AlgOfSize (G (G (G g))) X.y A.det⁻¹ := (core_arithmetic_eq_lem_13166 hL hi diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1
  have h_step_hyp_53784 : AlgOfSize (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := artin_galois_prop_lem_3028 (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG _).le h_det_eq_hyp_18
  show AlgOfSize (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (core_arithmetic_eq_lem_13166 hL hi hinv h_step_hyp_53784).2.1

private theorem log_height_le_lem_150 (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem matrix_linear_eq_of_matrix_lem_442 {K : Type} [Field K] (z : Arithmetic2.V.CoreArithmeticNs62 K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.sum_mem_lem_4 z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_mem_lem_24 z (hM a k) (hx k)

private theorem matrix_linear_le_lem_398 {G G₁ H G' : ℕ → ℕ} (hA : IsWittSubspaceLePred52 G G₁ H G') :
    CoreArithmeticNs3170 G ∧ CoreArithmeticNs3170 H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, h_step_hyp_19070⟩, h_step_hyp_12558, hH, h_step_hyp_7694⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans ((h_step_hyp_19070 b).trans (h_step_hyp_12558 b))
  refine ⟨hG, hH, h_step_hyp_19070, fun n => ?_, h_step_hyp_7694⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem matrix_linear_le_lem_2252 {H G' : ℕ → ℕ} (hH : CoreArithmeticNs3170 H) (h_step_hyp_7694 : ∀ b, H^[99] b ≤ G' b) {X : ComplexAnalyticNs64} {g : ℕ} {J : ℝ}
    (hX : X.IsMatrixLinearPropPred40 G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.core_arithmetic_le_lem_2330 le_rfl hg').trans (h_step_hyp_7694 g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.artin_galois_le_lem_3310 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem matrix_linear_prop_lem_1196 (polynomial_rings_le_lem_592 : IsWittSubspaceLePred140) {G G' : ℕ → ℕ} (values : SchemesCurvesNs258 G) (hG : CoreArithmeticNs3170 G) {X : ComplexAnalyticNs64}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.IsMatrixLinearPropPred40 G' g J) :
    X.SchemesCurvesNs180 (G^[k] g) (G (G^[k] g)) J ∧ X.IsMatrixLinearPropPred40 G (G^[k + 1] g) J := by
  have hD : X.IsMatrixLinearPropPred40 G (G^[k + 1] g) J :=
    polynomial_rings_le_lem_592 G G' X g (G^[k + 1] g) (k + 1) J hG (hG.core_arithmetic_le_lem_262 _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, polynomial_rings_eq_lem_5442, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have matrix_eq_zero_lem_168 : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_262 k g) hX.1, abelian_heights_prop_lem_436 (hG.core_arithmetic_le_lem_262 k g) matrix_eq_zero_lem_168 hX.2.1, he ▸ polynomial_rings_eq_lem_5442,
    he ▸ hgen⟩, hD⟩

private theorem matrix_linear_le_lem_76 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem abelian_heights_le_lem_888 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r n : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.tensor_liouville_le_lem_8 (matrix_linear_le_lem_76 hG hr hn) (hr.trans (hG.core_arithmetic_le_lem_262 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.tensor_liouville_le_lem_8 hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.witt_subspace_le_lem_236 g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.tensor_liouville_le_lem_8 h2 (hG.core_arithmetic_le_lem_262 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.log_le_lem_14 h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.tensor_liouville_le_lem_8 (hG.up h2 (by norm_num)) hs
  have log_le_fld_16 : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have h_mem_hyp_1882 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right log_le_fld_16 h_lt_hyp_1466

private theorem matrix_linear_le_lem_1082 {G H : ℕ → ℕ} (hH : CoreArithmeticNs3170 H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (matrix_eq_zero_lem_168 : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.artin_galois_le_lem_3310 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.artin_galois_le_lem_3310 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.tensor_liouville_le_lem_8 hg le_rfl
  have matrix_linear_eq_zero_lem_508 : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.tensor_liouville_le_lem_8 h2 hm) (by norm_num)
  have h_eq_hyp_6764 : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans matrix_linear_eq_zero_lem_508
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem matrix_linear_le_lem_386 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have deriv_coeff_nat_deg_le_lem_6 := matrix_linear_le_lem_76 hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.witt_subspace_le_lem_236 g
    simp only [Function.iterate_one]; omega
  have h_eq_hyp_2206 : r * r ≤ G^[1] g := hG.tensor_liouville_le_lem_8 (i := 0) (by simpa using hr) (by simpa using hr)
  have h_le_hyp_7602 : r * r * 2 ≤ G^[2] g := hG.tensor_liouville_le_lem_8 h_eq_hyp_2206 h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (hG.up deriv_coeff_nat_deg_le_lem_6 (by norm_num)) h_le_hyp_7602
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.log_le_lem_14 (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.core_arithmetic_le_lem_262 8 g₁))

private theorem val_le_lem_122 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem core_arithmetic_le_lem_1612 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem matrix_linear_eq_of_matrix_lem_1246 {K : Type} [Field K] (z : Arithmetic2.V.CoreArithmeticNs62 K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.sum_mem_lem_4 z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_mem_lem_24 z (hM a l) (hN l k)

private theorem artin_galois_prop_lem_1052 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : AlgOfSize n X.y a)
    (hb : AlgOfSize n X.y b) : AlgOfSize (G^[2] n) X.y (a / b) ∧ AlgOfSize (G^[3] n) X.y (1 + a / b) := by
  have hinv : AlgOfSize (G n) X.y b⁻¹ := (core_arithmetic_eq_lem_13166 hL hi hb hb).2.2.2.1
  have ha' : AlgOfSize (G n) X.y a := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 n).le ha
  have log_height_le_lem_26 : AlgOfSize (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (core_arithmetic_eq_lem_13166 hL hi ha' hinv).2.1
  exact ⟨log_height_le_lem_26, (core_arithmetic_eq_lem_13166 hL hi (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le (matrix_linear_prop_lem_1288 hL hi hn).2) log_height_le_lem_26).1⟩

theorem matrix_linear_eq_lem_8550 : IsMatrixLinearEqPred1728 := by
  intro polynomial_rings_le_lem_592 val_fld_5466 sumAbsDef h_step_hyp_36652 G G₁ H G' hA core_arithmetic_eq_lem_24628 h_step_hyp_31982 values IsAbsProdExistsPred4 h_step_hyp_2574 mvpolyPolyDef_368 submodule_mem_lem_284 wittSubspaceDef_534 adjoin
    X E Φ r g v Λ J h_le_hyp_13234 hΦ core_arithmetic_eq_lem_15176 hΛ sumDef_264
  obtain ⟨hG, hH, h_step_hyp_19070, hGH, h_step_hyp_7694⟩ := matrix_linear_le_lem_398 hA
  obtain ⟨h_le_hyp_10990, h_lt_hyp_1466, hJ1⟩ := matrix_linear_le_lem_2252 hH h_step_hyp_7694 h_le_hyp_13234
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.core_arithmetic_le_lem_2330 hk le_rfl).trans (h_step_hyp_7694 b))
  obtain ⟨h_le_hyp_4028, -⟩ := matrix_linear_prop_lem_1196 (k := 8) polynomial_rings_le_lem_592 values hG (fun b _ => hGG' 12 (by norm_num) b) h_le_hyp_13234
  have hsize : X.PolynomialRingsNs10 g := h_le_hyp_13234.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (IsAbsProdExistsPred4 X g (Fin r) v hsize core_arithmetic_eq_lem_15176.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, AlgOfSize (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    h_le_hyp_4028.2.2.2 x (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le hx)
  have h_step_hyp_30842 := (values X (G^[8] g) J).2 h_le_hyp_4028
  have h_step_hyp_1538 : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize (G^[3] g) X.y (v a f / f) := fun f hf a =>
    combinatorics_graph_prop_lem_1058 hG core_arithmetic_eq_lem_24628 IsAbsProdExistsPred4 hsize core_arithmetic_eq_lem_15176.1 (hΦ.1.2 f hf) a
  have h_step_hyp_26208 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, matrixDef_186 v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) (h_step_hyp_1538 _ (hf k) a))
  have h_step_hyp_15946 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → abelianHeightsDef_608 v f ≠ 0 →
      ((matrixDef_186 v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z _ (h_step_hyp_26208 f hf)]
    have hs : AlgOfSize (G (G^[3] g)) X.y (matrixDef_186 v f).det :=
      (core_arithmetic_eq_lem_24628.2.1 (artinGaloisDef_576 X hi) (G^[3] g) (Fin r)).2 (M := (matrixDef_186 v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.core_arithmetic_le_lem_262 3 g)) fun a k => h_step_hyp_1538 _ (hf k) a
    exact (h_step_hyp_30842 _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, h_step_hyp_61588⟩ := sumDef_264
  obtain ⟨f₀, h_step_hyp_15806, h_step_hyp_15178, hf₀, -⟩ := h_step_hyp_61588 none
  have h_mem_hyp_188 : ∀ k, f₀ k ∈ Φ := fun k => (h_step_hyp_15178 k).1
  have h_det_ne_zero_hyp_18 : ((matrixDef_186 v f₀).map X.z.val).det ≠ 0 := h_step_hyp_15946 f₀ h_mem_hyp_188 hf₀
  have h_det_ne_zero_hyp_12 : (matrixDef_186 v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, h_step_hyp_54068⟩ : ∃ c₀ : Fin r → ℚ, (matrixDef_186 v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((matrixDef_186 v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_18), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← h_step_hyp_54068, show c₀ = 0 from funext h, mulVec_zero])
  have artin_galois_le_lem_3434 : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (matrixDef_186 v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h_step_hyp_15014 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have h_step_hyp_60946 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        AlgOfSize (G^[8] g) X.y (((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v f) k l) := by
      intro f hf k l
      have h4 := hG.core_arithmetic_le_lem_262 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.artin_galois_le_lem_3310 3 g)
      have hc := matrix_linear_prop_lem_1288 core_arithmetic_eq_lem_24628 hi h1
      have hs := matrix_linear_prop_of_matrix_det_lem_50 hG core_arithmetic_eq_lem_24628 hi (g := G^[4] g) (le_trans (by omega) (hG.artin_galois_le_lem_3310 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (val_le_lem_122 hG _)) (matrixDef_186 v f₀) (matrixDef_186 v f)
        (Pi.single l 1) h_det_ne_zero_hyp_12
        (fun a i => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le (h_step_hyp_1538 _ (h_mem_hyp_188 i) a))
        (fun a i => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le (h_step_hyp_1538 _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have h_step_hyp_38098 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v f).map X.z.val =
          ((matrixDef_186 v f₀).map X.z.val)⁻¹ * (matrixDef_186 v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v f) a l ∈ X.z.A := fun a l => hgen _ (h_step_hyp_60946 f hf a l)
      have hmul : matrixDef_186 v f₀ * ((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v f) = matrixDef_186 v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_12)
      have mvpoly_poly_coeff_eq_lem_106 := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [matrix_linear_eq_of_matrix_lem_1246 X.z _ _ (h_step_hyp_26208 f₀ h_mem_hyp_188) hA] at mvpoly_poly_coeff_eq_lem_106
      rw [← mvpoly_poly_coeff_eq_lem_106, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_18)]
    intro k
    have h_step_hyp_57016 : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, padicNormAbsPrimeDef w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, h_cont_hyp_32⟩ := h_step_hyp_61588 w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (core_arithmetic_le_lem_1612 (by linarith) w), ?_⟩
      have h_step_hyp_42924 : c₀ = ((matrixDef_186 v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← h_step_hyp_54068, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_18), one_mulVec]
      have h_step_hyp_60044 : c₀ = (((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v f).map X.z.val) *ᵥ c := by
        rw [h_step_hyp_38098 f (fun i => (hfc i).1), ← mulVec_mulVec, artin_galois_le_lem_3434 f c h_cont_hyp_32, h_step_hyp_42924]
      rw [h_step_hyp_60044]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := sumAbsDef ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1466) h_step_hyp_57016
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((matrixDef_186 v f₀)⁻¹ * matrixDef_186 v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (h_step_hyp_30842 _ (h_step_hyp_60946 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have h_step_hyp_4692 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [h_step_hyp_15014 k, h_step_hyp_15014 i₀, abelian_heights_le_lem_888 hG hJ1 hrs hΦ.1.1 (r := r), log_height_le_lem_150 (c₀ k) (c₀ i₀)]
  have h_step_hyp_47292 : X.IsMatrixLinearPropPred40 H (G^[12] g) J :=
    polynomial_rings_le_lem_592 H G' X g (G^[12] g) 12 J hH (hG.core_arithmetic_le_lem_262 12 g) (hGH 12 g)
      (fun b _ => (hH.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (h_step_hyp_7694 b)) h_le_hyp_13234
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.core_arithmetic_le_lem_262 12 g))
  obtain ⟨X', ε, g₁, ⟨a, h_step_hyp_22998, h_step_hyp_19570⟩, h_mem_hyp_3810, h_le_hyp_4144, h_lt_hyp_994⟩ := adjoin X (G^[12] g) J _ ω hcard h_step_hyp_4692 h_step_hyp_47292
  obtain ⟨h_eq_hyp_8412, h_step_hyp_56800⟩ := matrix_linear_prop_lem_1196 (k := 10) polynomial_rings_le_lem_592 values hG
    (fun b _ => (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (h_step_hyp_19070 b)) h_lt_hyp_994
  have hsize' : X'.PolynomialRingsNs10 g₁ := h_lt_hyp_994.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.artin_galois_le_lem_3310 12 g; omega) h_mem_hyp_3810
  have h_le_hyp_9780 : g + 12 ≤ g₁ := (hG.artin_galois_le_lem_3310 12 g).trans h_mem_hyp_3810
  have h_step_hyp_46490 : ∀ x, AlgOfSize (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    h_eq_hyp_8412.2.2.2 x (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le hx)
  have h_mem_hyp_3742 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have h_step_hyp_16548 : ∀ k, AlgOfSize (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(matrix_linear_prop_lem_1288 core_arithmetic_eq_lem_24628 hi' hg₁).2, artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 g₁).le (hsize'.size.2.1 _)]
  have h_step_hyp_57190 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2, one_mul]
    · rw [h_step_hyp_22998]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', h_step_hyp_22454, h_step_hyp_1120, hsurj, hinv⟩ := val_fld_5466 X X' ε r g v core_arithmetic_eq_lem_15176.1
  have hA₀ := det_ne_zero_lem_10 ε.j v f₀ hf₀
  have h_eq_hyp_158 : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_step_hyp_61118⟩ := hsurj (y ᵥ* ((matrixDef_186 v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [matrix_linear_eq_of_sum_lem_70 ε.j v u _ h_step_hyp_61118, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨h_step_hyp_14332, c, hc⟩ := (h_step_hyp_1120 u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← matrix_linear_eq_of_sum_lem_70 ε.j v u c hc]
      exact (h k).1)
    refine h_step_hyp_19570 u h_step_hyp_14332 (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have h_le_hyp_12014 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.core_arithmetic_le_lem_36 g₁).le)
  obtain ⟨finrank_exists_lem_34, cn, b, h_le_hyp_10134, core_arithmetic_mem_lem_832, h_step_hyp_51164, h_mem_hyp_2074, h_eq_hyp_996, det_exists_lem_30, h_sum_hyp_288, h_integral_hyp_2, diff_det_eq_of_matrix_lem_6⟩ :=
    mvpolyPolyDef_368 X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_36 g₁).le hsize')
      (combinatorics_graph_prop_lem_842 (by have := hG.core_arithmetic_le_lem_36 g₁; omega) h_step_hyp_22454) h_le_hyp_12014
      (fun i => ⟨artin_galois_prop_lem_3028 ((by omega : g ≤ g₁).trans (hG.core_arithmetic_le_lem_36 g₁).le)
        (ε.size g _ (hΦ.1.2 _ (h_mem_hyp_188 i))), h_step_hyp_16548 i⟩)
      (hinv core_arithmetic_eq_lem_15176) ⟨i₀, dite_eq_left rfl⟩ h_eq_hyp_158 hsep
  let PolynomialRingsNs1434 : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (matrixDef_186 v f).map ε.j
  let h_matrix_hyp_46 : (Fin r → X.K) → Fin r → X'.K := fun f => (PolynomialRingsNs1434 f)⁻¹ *ᵥ (PolynomialRingsNs1434 f₀ *ᵥ γ)
  have h_mem_hyp_414 : ∀ f, abelianHeightsDef_608 v f ≠ 0 → PolynomialRingsNs1434 f *ᵥ h_matrix_hyp_46 f = PolynomialRingsNs1434 f₀ *ᵥ γ := fun f hf => by
    simp only [h_matrix_hyp_46]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_lem_10 ε.j v f hf)), one_mulVec]
  have h_step_hyp_13942 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, AlgOfSize (G g₁) X'.y (PolynomialRingsNs1434 f a k) :=
    fun f hf a k => artin_galois_prop_lem_3028 ((hG.core_arithmetic_le_lem_2330 (by norm_num : 3 ≤ 12) le_rfl).trans
      (h_mem_hyp_3810.trans (hG.core_arithmetic_le_lem_36 g₁).le)) (ε.size _ _ (h_step_hyp_1538 _ (hf k) a))
  have h_step_hyp_19268 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → abelianHeightsDef_608 v f ≠ 0 →
      ∀ k, AlgOfSize (G^[5] g₁) X'.y (h_matrix_hyp_46 f k) := fun f hf core_arithmetic_lt_lem_364 k =>
    matrix_linear_prop_of_matrix_det_lem_50 hG core_arithmetic_eq_lem_24628 hi' (g := G g₁) (le_trans hg₁ (hG.core_arithmetic_le_lem_36 g₁).le)
      (le_trans (by omega) (val_le_lem_122 hG (G g₁))) (PolynomialRingsNs1434 f) (PolynomialRingsNs1434 f₀) γ (det_ne_zero_lem_10 ε.j v f core_arithmetic_lt_lem_364)
      (h_step_hyp_13942 f hf) (h_step_hyp_13942 f₀ h_mem_hyp_188) h_step_hyp_16548 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => abelianHeightsDef_608 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    h_matrix_hyp_46 (fun k => (F k : X.K)) kl.1 / h_matrix_hyp_46 (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : FewOptimal (G^[8] g₁) X'.y S' := by
    classical
    have h_le_hyp_5636 : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.core_arithmetic_le_lem_262 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (matrix_linear_le_lem_386 hG hrs hΦ.1.1 h_mem_hyp_3810)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact artin_galois_prop_lem_3028 h_le_hyp_5636 (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := h_step_hyp_19268 (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := artin_galois_prop_lem_1052 hG core_arithmetic_eq_lem_24628 hi' (n := G^[5] g₁) (hg₁.trans (hG.core_arithmetic_le_lem_262 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', h_step_hyp_31620, h_step_hyp_46034⟩ := h_step_hyp_36652 X' (G^[8] g₁) S' (polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_262 8 g₁) hsize') hS'
  have h_step_hyp_21582 : X'.CombinatoricsGraphNs372 (G^[10] g₁) Φ' := abelian_heights_le_lem_194 ((val_le_lem_122 hG _).trans
    (hG.core_arithmetic_le_lem_2330 (i := 9) (j := 10) (by norm_num) le_rfl)) h_step_hyp_31620
  have h_mem_hyp_1876 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => h_step_hyp_46034 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have h_le_hyp_12828 : X'.MatrixLinearNs220 (G^[10] g₁) b := combinatorics_graph_prop_lem_842
    (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 10) (by norm_num) le_rfl) h_step_hyp_51164
  have h_step_hyp_14294 : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, sumDef_378 f γ' (b x) = sumDef_378 (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.MatrixLinearNs2364 E w (f k) ∧ AlgOfSize (G^[10] g₁) X'.y (γ' k) ∧
        padicNormAbsPrimeDef w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, mvpolyPolyDef_574, hfc, hf, h_cont_hyp_32⟩ := h_step_hyp_61588 w
    have h_mem_hyp_4212 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, h_mem_hyp_4212 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have h_mem_hyp_2620 : ∀ k, h_matrix_hyp_46 f k ∈ X'.z.A := fun k =>
      h_step_hyp_46490 _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 5) (j := 10) (by norm_num) le_rfl) (h_step_hyp_19268 f h_mem_hyp_4212 hf k))
    have h_mem_hyp_1718 : ∀ k, γ k ∈ X'.z.A := fun k =>
      h_step_hyp_46490 _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 10) (by norm_num) le_rfl) (h_step_hyp_16548 k))
    have h_step_hyp_9236 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, PolynomialRingsNs1434 f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (h_step_hyp_26208 f' hf' a k)).1
    have h_step_hyp_4664 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (PolynomialRingsNs1434 f').map X'.z.val = (matrixDef_186 v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => h_mem_hyp_3742 _ (h_step_hyp_26208 f' hf' a k)
    have hsum : ∀ a, ∑ k, mvpolyPolyDef_574 k * (matrixDef_186 v f).map X.z.val a k =
        ∑ k, (matrixDef_186 v f).map X.z.val a k * (c₀ i₀ * X'.z.val (h_matrix_hyp_46 f k)) := by
      intro a
      have h1 : ∑ k, mvpolyPolyDef_574 k * (matrixDef_186 v f).map X.z.val a k = θ a := (h_cont_hyp_32 a).symm
      have h4 : X'.z.val ((PolynomialRingsNs1434 f *ᵥ h_matrix_hyp_46 f) a) = X'.z.val ((PolynomialRingsNs1434 f₀ *ᵥ γ) a) := by rw [h_mem_hyp_414 f hf]
      rw [matrix_linear_eq_of_matrix_lem_442 X'.z _ _ (h_step_hyp_9236 f h_mem_hyp_4212) h_mem_hyp_2620, matrix_linear_eq_of_matrix_lem_442 X'.z _ _ (h_step_hyp_9236 f₀ h_mem_hyp_188) h_mem_hyp_1718,
        h_step_hyp_4664 f₀ h_mem_hyp_188, h_step_hyp_4664 f h_mem_hyp_4212] at h4
      rw [h1, ← h_step_hyp_54068]
      have h5 : ((matrixDef_186 v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((matrixDef_186 v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← h_step_hyp_57190 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h_step_hyp_40776 : ∀ k, c₀ i₀ * X'.z.val (h_matrix_hyp_46 f k) = mvpolyPolyDef_574 k := fun k =>
      (congrFun (matrix_linear_eq_of_matrix_det_lem_106 _ (h_step_hyp_15946 f h_mem_hyp_4212 hf) mvpolyPolyDef_574 _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), h_matrix_hyp_46 f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (h_step_hyp_1120 (b x)).1 (h_mem_hyp_2074 ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [matrix_linear_eq_of_sum_lem_30 ε.j v (b x) c hc f (h_matrix_hyp_46 f), matrix_linear_eq_of_sum_lem_30 ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (h_mem_hyp_414 f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (h_step_hyp_46034 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact h_mem_hyp_1876 _ (h_mem_hyp_4212 k)
    · intro p hp hE
      rw [h_mem_hyp_3742 _ (hgen _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 8 g) (hΦ.1.2 _ (h_mem_hyp_4212 k))))]
      exact (hfc k).2.1 p hp hE
    · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 5) (j := 10) (by norm_num) le_rfl) (h_step_hyp_19268 f h_mem_hyp_4212 hf k)
    · rw [h_step_hyp_40776 k]
      exact (hfc k).2.2
  have h_eq_hyp_1620 := wittSubspaceDef_534 X' E Φ' (G^[10] g₁) r finrank_exists_lem_34 cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J h_eq_hyp_8412 h_step_hyp_21582 h_le_hyp_12828
    (h_le_hyp_12014.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨artin_galois_prop_lem_3028 ((by omega : g ≤ g₁).trans (hG.core_arithmetic_le_lem_262 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (h_mem_hyp_188 i))),
      artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 10) (by norm_num) le_rfl) (h_step_hyp_16548 i)⟩)
    hi₀ (by rw [h_mem_hyp_2074]; exact hinv core_arithmetic_eq_lem_15176) det_exists_lem_30 h_sum_hyp_288 h_integral_hyp_2 diff_det_eq_of_matrix_lem_6 h_step_hyp_14294
  let e := Fintype.equivFin ((Fin finrank_exists_lem_34 ⊕ Fin cn) ⊕ Unit)
  have h_eq_hyp_4730 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have h_step_hyp_20388 : X'.MatrixLinearNs220 (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => h_le_hyp_12828.1 _, h_le_hyp_12828.2.1.comp _ e.symm.injective, fun a i => h_le_hyp_12828.2.2 _ i⟩
  have h_eq_hyp_9244 : G^[8] g ≤ G^[10] g₁ :=
    (hG.core_arithmetic_le_lem_2330 (by norm_num : 8 ≤ 12) le_rfl).trans (h_mem_hyp_3810.trans (hG.core_arithmetic_le_lem_262 10 g₁))
  have h_finrank_le_hyp_142 := submodule_mem_lem_284 X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J h_eq_hyp_9244 h_le_hyp_4028 h_eq_hyp_8412
    (abelian_heights_le_lem_194 (hG.core_arithmetic_le_lem_262 8 g) hΦ) h_step_hyp_21582 h_mem_hyp_1876 (combinatorics_graph_prop_lem_842 (hG.core_arithmetic_le_lem_262 8 g) core_arithmetic_eq_lem_15176.1) h_step_hyp_20388
    (fun u => by rw [h_eq_hyp_4730, h_mem_hyp_2074]; exact h_step_hyp_1120 u)
  have hvol := (h_step_hyp_2574 X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J h_eq_hyp_8412 h_step_hyp_21582 h_step_hyp_20388).2.2.2 _ b h_le_hyp_12828 h_eq_hyp_4730.symm
  have hconst := matrix_linear_le_lem_1082 hH hGH h_le_hyp_4144 h_le_hyp_10990
  refine ⟨X', Φ', finrank_exists_lem_34, G^[11] g₁, fun a => b (.inl (.inl a)), h_le_hyp_10134,
    (by have := hG.core_arithmetic_le_lem_262 11 g₁; omega), h_step_hyp_56800, abelian_heights_le_lem_194 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h_step_hyp_21582,
    ⟨⟨fun a => h_le_hyp_12828.1 _, h_le_hyp_12828.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) (h_le_hyp_12828.2.2 _ i)⟩,
      fun a a' => h_eq_hyp_996 _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast core_arithmetic_mem_lem_832
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold ComplexAnalyticNs64.matrixLinearDef_792 at h_finrank_le_hyp_142 ⊢
  rw [hvol] at h_eq_hyp_1620
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
