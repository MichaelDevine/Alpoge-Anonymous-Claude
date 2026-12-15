import Proofs.ArtinGalois.UniformPoints2SuppSum
import Proofs.PolynomialRings.PolynomialRingsNs1816MvpolyPolyComputable
set_option autoImplicit false

open MvPolynomial Set

namespace UniformPoints2.ArtinGaloisNs1604
open UniformPoints2.PolynomialRingsNs1816 (IsMvpolyPolyComputableExistsPred)
theorem core_arithmetic_eq_lem_22754 {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : IsMvpolyPolyComputableExistsPred C x t) : IsMvpolyPolyComputableExistsPred C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J IntermediateField in
theorem artin_galois_eq_lem_502 (rel : UniformPoints2.MvpolyPolyStruct108) (core_arithmetic_eq_lem_11002 : UniformPoints2.IsLinIndepSumLePred) (artin_galois_eq_lem_608 : UniformPoints2.IsPolynomialRingsEqPred940) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (wd : SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76) (norm_iff_lem_82 : UniformPoints2.IsMvpolyPolyTotDegExistsPred54) : UniformPoints2.IsArtinGaloisExistsPred516 := by
  obtain ⟨c₀, h₀, norm_iff_lem_82⟩ := norm_iff_lem_82
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, core_arithmetic_eq_lem_11002⟩ := core_arithmetic_eq_lem_11002
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (PolynomialRingsNs1816.val_mem_lem h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, norm_iff_lem_82⟩ := norm_iff_lem_82 σ
  beta_reduce
  generalize c₀ σ = τ at le norm_iff_lem_82 ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := PolynomialRingsNs1816.core_arithmetic_le_lem_36 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen h_step_hyp_60490 core_arithmetic_eq_of_matrix_lem_476 ne CoreArithmeticNs2152
  obtain ⟨w, top, H⟩ := norm_iff_lem_82 k L W N hN X ξ cut gen h_step_hyp_60490 core_arithmetic_eq_of_matrix_lem_476 ne
  obtain ⟨j₀⟩ := ne
  have sum_le_lem_288 : ¬ Algebra.IsAlgebraic k W := fun _ => CoreArithmeticNs2152 (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, MatrixLinearSizeNs, du, m0, hm, matrixLinearDef_936, abelianHeightsDef_526, r1⟩ := core_arithmetic_eq_of_matrix_lem_476
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := PolynomialRingsNs176.matrix_linear_eq_of_mvpoly_poly_lem ξ h_step_hyp_60490
    simpa using ((MatrixLinearSizeNs.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : ArtinGaloisNs k W := PolynomialRingsNs176.artin_galois_prop_of_abs_lem top
  obtain ⟨Y, hY⟩ := PolynomialRingsNs176.matrix_linear_eq_of_mvpoly_poly_lem w top
  obtain ⟨hn, s, ty⟩ := PolynomialRingsNs1816.IsArtinGaloisLtPred2 hY MatrixLinearSizeNs
  obtain ⟨D, polynomial_rings_iff_lem_218, -⟩ := (matrixLinearDef_1116 k W fg (Fin n) _ ty).1
  obtain ⟨ConvexMeasureNs1902, matrix_eq_zero_lem_168⟩ := (matrixLinearDef_1116 k W fg (Fin n) z MatrixLinearSizeNs).2 _ D polynomial_rings_iff_lem_218
  replace matrix_eq_zero_lem_168 := matrix_eq_zero_lem_168 D₀ ⟨fg, MatrixLinearSizeNs, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have tac_step_4 : ∀ o : Option (Fin n), ArtinGaloisNs636 D m (fun _ => 1) (o.elim g (fun i => g * z i) * IsDerivExistsPred14 D z ^ m) := fun o =>
    PolynomialRingsNs1816.polynomial_rings_prop_of_matrix_det_lem_6 (by cases o; exacts [abelianHeightsDef_526, r1 _]) matrix_eq_zero_lem_168
  have linear_recurrence_eq_lem_96 := mul_ne_zero matrixLinearDef_936 (pow_ne_zero m ConvexMeasureNs1902)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * IsDerivExistsPred14 D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have matrix_linear_iff_lem_120 := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have matrix_linear_eq_lem_4104 : aeval ξ b ≠ 0 := fun e => CoreArithmeticNs2152 (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have matrixLinearDef_666 : ∀ θ ∈ coreArithmeticDef_62 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ h_step_hyp_56342 => by
    have sp : ∀ x ∈ coreArithmeticDef_62 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, PolynomialRingsNs498, dA, eA⟩ := matrix_linear_iff_lem_120 (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ h_step_hyp_56342) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (PolynomialRingsNs1816.matrix_linear_eq_of_finrank_lem j ty _)
    exact ⟨A, PolynomialRingsNs498, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := core_arithmetic_eq_lem_11002 (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D polynomial_rings_iff_lem_218 w (range_comp_subset_range _ _) top fun θ h_step_hyp_56342 =>
    let ⟨_, PolynomialRingsNs498, dA, eA⟩ := matrixLinearDef_666 θ h_step_hyp_56342
    PolynomialRingsNs1816.opt _ _ PolynomialRingsNs498 (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := PolynomialRingsNs1816.polynomial_rings_prop_lem_16 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb matrix_linear_eq_lem_4104 w hw s ty.1
    (fun l => (matrixLinearDef_666 _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * IsDerivExistsPred14 D z ^ m) d0 fun o => (PolynomialRingsNs1816.matrix_linear_eq_of_mvpoly_poly_lem_274 w _ _ (hd _ fun O IsConvexMeasureLePred102 => by
      rcases o with _ | o
      · have := (val_exists_lem_172 k W fg (Fin n) _ D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (artin_galois_le_lem_3564 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (artin_galois_le_lem_100 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (tac_step_4 o O IsConvexMeasureLePred102).mono (one_le_pow_of_one_le' (artin_galois_le_lem_100 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have polynomialRingsDef_1212 : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, IsMvpolyPolyComputableExistsPred C y t → SmoothHypersurfaces.EffectiveForm.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => polynomialRingsDef_1212 (v l), e⟩ : SmoothHypersurfaces.EffectiveForm.WittSubspaceNs1056 _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, polynomialRingsDef_1212 v, polynomialRingsDef_1212 v'⟩ : SmoothHypersurfaces.EffectiveForm.IsArtinGaloisExistsPred460 _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => sum_le_lem_288 (MatrixLinearSizeNs.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 linear_recurrence_eq_lem_96,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, polynomialRingsDef_1212 (core_arithmetic_eq_lem_22754 he hx v), polynomialRingsDef_1212 (core_arithmetic_eq_lem_22754 he hx v')⟩⟩,
    fun o p => artin_galois_eq_lem_608 k W fg (Fin n) _ D polynomial_rings_iff_lem_218 m _ p (tac_step_4 o)⟩
  convert MatrixLinearSizeNs.1 using 2 with i
  exact (div_eq_iff linear_recurrence_eq_lem_96).2 (show g * z i * IsDerivExistsPred14 D z ^ m = _ by ring)
end UniformPoints2.ArtinGaloisNs1604
