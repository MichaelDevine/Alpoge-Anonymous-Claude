module

public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open Matrix

theorem matrix_linear_eq_lem_8630 : IsMatrixLinearEqPred1354 := by
  intro matrix_eq_zero_lem_168 hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 h_step_hyp_48896 φ μ μ' u v f W F δ h_step_hyp_18264 ϖ δ' h_step_hyp_49572 β γ hr hc hδ hF prop_fld_1140 h_irred_hyp
  set w := φ.mvpolyPolySuppDef_80 (𝒟.base W) ^ p with hw
  let Φ : h_step_hyp_48896.forms →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.mvpolyPolyCoeffDef (RingHom.id R') ω = Φ ω := fun _ => rfl
  have zmodDef_48 : ∀ ω, μ.mvpolyPolyCoeffDef φ.mvpolyPolySuppDef_80 ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyCoeffDef, hc.2, Φ]
  have hdiff : ∀ j, μ.mvpolyPolyCoeffDef φ.mvpolyPolySuppDef_80 (𝒟.schemesCurvesDef_20 (μ.func j)) =
      (v * u) • μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_48896.schemesCurvesDef_20 (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.schemes_curves_mem_lem_288 (μ.func j).2⟩ : h_step_hyp_48896.submoduleDef_2 n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [zmodDef_48, φ.schemes_curves_eq_lem_1508, hz, map_smul, map_smul, hΦ, smul_smul]
  have h_exists_hyp_268 : ∀ b, w * δ' b = φ.mvpolyPolySuppDef_80 (F.sumDef_594 p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.mvpolyPolySuppDef_80 (F.schemesCurvesDef_286 p 𝒟.base i b) := fun b => by
    simpa using (matrix_eq_zero_lem_168 p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.mvpolyPolySuppDef_80 1 δ' prop_fld_1140 b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 h_step_hyp_48896 φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.sumDef_594 p 𝒟.base δ) (F.schemesCurvesDef_286 p 𝒟.base))
    (fun i => i.elim h_step_hyp_18264 ϖ) 1 δ' h_step_hyp_49572 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) h_irred_hyp (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_exists_hyp_268 b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (h_step_hyp_18264 a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_49572 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_48896.schemesCurvesDef_20 z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (h_step_hyp_49572 c) = U a + Φ (h_step_hyp_48896.schemesCurvesDef_20 z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.mvpolyPolySuppDef_80 (fun i => δ' (f i)) (μ.polynomial β γ h_step_hyp_18264 ϖ) =
      v ^ g * (v * u) ^ r * μ'.mvpolyPolyMatrixDef_126 (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.mvpolyPolyCoeffDef φ.mvpolyPolySuppDef_80 (h_step_hyp_18264 a) + ∑ s, δ' (f s) • μ.mvpolyPolyCoeffDef φ.mvpolyPolySuppDef_80 (ϖ s a))
        (fun b => μ.mvpolyPolyCoeffDef φ.mvpolyPolySuppDef_80 (𝒟.schemesCurvesDef_20 (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.mvpolyPolyCoeffDef (RingHom.id R') (h_step_hyp_48896.schemesCurvesDef_20 (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, zmodDef_48, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [SchemesCurvesNs262.MatrixLinearNs1306.mvpoly_poly_sum_eq_lem_22, SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyMatrixDef_126, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyMatrixDef_126]
  have diff_det_eq_of_matrix_lem_6 : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' h_step_hyp_48896 μ' (RingHom.id R') β γ U _ hr hmem, hL, diff_det_eq_of_matrix_lem_6, hw,
    ← pow_mul]
  ring

end Arithmetic2.AbelianHeights.MatrixLinearNs24
