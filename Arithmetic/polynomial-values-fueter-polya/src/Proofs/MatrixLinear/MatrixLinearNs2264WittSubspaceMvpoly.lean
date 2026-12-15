module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.MatrixLinear.CoreArithmeticNs498DetNeZero
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.CoreArithmeticNs498

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem matrix_linear_eq_lem_11470 (X : ComplexAnalyticNs64) {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' := by
  have hX' : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => artin_galois_prop_lem_3028 h (hX'.size.1 j), fun l => artin_galois_prop_lem_3028 h (hX'.size.2.1 l),
      fun i => artin_galois_prop_lem_3028 h (hX'.size.2.2 i)⟩⟩

private theorem matrix_linear_prop_lem_1116 (X : ComplexAnalyticNs64) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.SchemesCurvesNs180 g e J) : X.SchemesCurvesNs180 g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) matrix_eq_zero_lem_168
  refine ⟨matrix_linear_eq_lem_11470 X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (artin_galois_prop_lem_3028 he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) matrix_eq_zero_lem_168

private def matrixLinearDef_606 (X : ComplexAnalyticNs64) (hy : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem det_eq_of_matrix_lem_186 {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    schemes_curves_prop_lem_8 A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [sum_eq_of_matrix_lem_306, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem matrix_linear_prop_of_matrix_lem_180 {G : ℕ → ℕ} (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (E : ArtinGaloisNs758) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, AlgOfSize h E.y (A c d)) (hx : ∀ c, AlgOfSize h E.y (v c x)) :
    AlgOfSize (G^[3] h) E.y (schemes_curves_prop_lem_8 A⁻¹ v b x) := by
  classical
  rw [det_eq_of_matrix_lem_186]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have h_det_eq_hyp_6 : AlgOfSize (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : AlgOfSize (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1
  have h_step_hyp_49512 : AlgOfSize (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 (G h)).le h_det_eq_hyp_6
  exact (hS.1 E (G (G h)) _ _ hinv h_step_hyp_49512).2.1

theorem matrix_linear_eq_lem_10364 : IsMatrixLinearEqPred348 := by
  intro expansion G G' hL hS hV hD X r g e v J IsSumExistsPred28 hR core_arithmetic_eq_lem_15176
  classical
  obtain ⟨⟨hκ, hli, log_height_finrank_log_le_lem_8⟩, h_step_hyp_47926⟩ := core_arithmetic_eq_lem_15176
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := hL.1
  have hXs : X.PolynomialRingsNs10 g := hR.1
  have h_step_hyp_62504 : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hXs
  let E : ArtinGaloisNs758 := matrixLinearDef_606 X h_step_hyp_62504.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, log_height_finrank_log_le_lem_8⟩).1
    have h2 := h_step_hyp_62504.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_sum_hyp_218 : MatrixLinearNs2526.TorusFourierNs6 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_step_hyp_38680 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul]
    have h_step_hyp_14332 : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [h_step_hyp_38680]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_sum_hyp_218 D h_step_hyp_14332]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_step_hyp_38680, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_mem_hyp_2498 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_mem_hyp_2498, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have h_step_hyp_8754 : ∀ c d, AlgOfSize g X.y (A c d) := fun c d => log_height_finrank_log_le_lem_8 c (f d)
  let v' := schemes_curves_prop_lem_8 A⁻¹ v
  have h_step_hyp_12874 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sum_eq_of_matrix_lem_306]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_step_hyp_40776 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul, h_step_hyp_12874, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_mem_hyp_2074 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    submodule_eq_of_matrix_lem_6 A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have witt_subspace_eq_zero_lem_174 : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (h_step_hyp_40776 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    h_mem_hyp_2074 ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_step_hyp_16948 : schemes_curves_prop_lem_8 A v' = v := by
    rw [matrix_linear_eq_of_matrix_lem_410, Matrix.mul_nonsing_inv A hA, submodule_matrix_le_lem_2]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, h_mem_hyp_2074, fun a b => witt_subspace_eq_zero_lem_174 _ ?_ fun d => ?_, ?_⟩
  · rw [sum_eq_of_matrix_lem_306]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← h_step_hyp_40776 β b, hβ, Derivation.zero_apply]
  · have h3 : AlgOfSize (G^[3] g) X.y (v' a (X.T i)) :=
      matrix_linear_prop_of_matrix_lem_180 hS h_step_hyp_55074 E A v a (X.T i) hr h_step_hyp_8754 fun c => log_height_finrank_log_le_lem_8 c i
    exact artin_galois_prop_lem_3028 (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [h_mem_hyp_2074]
    exact submodule_mem_lem_14 v h_step_hyp_47926 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, h_step_hyp_12874, h_step_hyp_12874]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ h_step_hyp_61588
    obtain ⟨e₀, he₀, hs⟩ := h_step_hyp_61588
    have hgen := hR.2.2.2
    have h_step_hyp_26470 : ∀ x, AlgOfSize (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (artin_galois_prop_lem_3028 (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have h_mem_hyp_4012 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      h_step_hyp_26470 _ (artin_galois_prop_lem_3028 (IsSumExistsPred28.trans (h_step_hyp_55074.core_arithmetic_le_lem_262 6 e)) (h_step_hyp_8754 c d))
    have h_step_hyp_46678 : AlgOfSize (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) h_step_hyp_8754
    have h_le_hyp_1140 : X.SchemesCurvesNs180 (G g) (G (G g)) J :=
      matrix_linear_prop_lem_1116 X (h_step_hyp_55074.core_arithmetic_le_lem_36 g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (h_step_hyp_55074.core_arithmetic_le_lem_2330 (i := 2) (j := 2) le_rfl IsSumExistsPred28) (by norm_num)) hR
    have h_step_hyp_8582 : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 h_le_hyp_1140 A.det h_step_hyp_46678).1 hA.ne_zero
    have hXe : X.PolynomialRingsNs10 e := matrix_linear_eq_lem_11470 X IsSumExistsPred28 hXs
    have h_supp_mem_hyp_54 : X.MatrixLinearNs220 e v := ⟨hκ, hli, fun a i => artin_galois_prop_lem_3028 IsSumExistsPred28 (log_height_finrank_log_le_lem_8 a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : AlgOfSize e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, AlgOfSize (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe h_supp_mem_hyp_54).2.1 c x hxe
      have hle : e ≤ G e := (h_step_hyp_55074.core_arithmetic_le_lem_36 e).le
      have h3 : AlgOfSize (G^[3] (G e)) X.y (v' b x) :=
        matrix_linear_prop_of_matrix_lem_180 hS h_step_hyp_55074 E A v b x (hr.trans (IsSumExistsPred28.trans hle))
          (fun c d => artin_galois_prop_lem_3028 (IsSumExistsPred28.trans hle) (h_step_hyp_8754 c d)) hvx
      have h4 : e ≤ G^[3] (G e) := h_step_hyp_55074.core_arithmetic_le_lem_262 4 e
      have h_step_hyp_54252 := (hS.1 E (G^[3] (G e)) _ _ (artin_galois_prop_lem_3028 h4 hxe) (artin_galois_prop_lem_3028 h4 hxe)).2.2.2.1
      have h_eq_hyp_9622 := artin_galois_prop_lem_3028 (h_step_hyp_55074.core_arithmetic_le_lem_36 _).le h3
      have core_arithmetic_eq_lem_23628 := (hS.1 E (G (G^[3] (G e))) _ _ h_eq_hyp_9622 h_step_hyp_54252).2.1
      rw [div_eq_mul_inv]
      refine h_step_hyp_26470 _ (artin_galois_prop_lem_3028 ?_ core_arithmetic_eq_lem_23628)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have artin_galois_le_lem_3434 : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← h_step_hyp_16948, sum_eq_of_matrix_lem_306, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [ComplexAnalyticNs64.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.sum_mem_lem_4 X.z _ _ fun b _ => X.z.A.mul_mem (h_mem_hyp_4012 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_mem_lem_24 X.z (h_mem_hyp_4012 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z A h_mem_hyp_4012]
      exact mul_ne_zero he₀ h_step_hyp_8582
    · rw [← Matrix.mulVec_mulVec, ← artin_galois_le_lem_3434 x hx]
      exact hs w x hx hw a

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
