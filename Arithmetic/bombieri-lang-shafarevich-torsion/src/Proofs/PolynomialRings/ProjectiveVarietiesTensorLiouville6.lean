import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs878Int
import Proofs.MatrixLinear.MatrixLinearNs992MatrixLinearEq

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties

theorem PolynomialRingsNs326.tensorLiouvilleDef_6 {σ : WittSubspaceNs8} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : ConvexMeasureStruct4 σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖polynomial_rings_eq_lem_5570 ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖polynomial_rings_eq_lem_5570 ϑ δ G' P φ v‖ := by
  have e : ∀ w, derivDef_6 δ G' φ (c • w) = c • derivDef_6 δ G' φ w := fun w => by
    simp only [derivDef_6, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [polynomial_rings_eq_lem_5570, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem polynomial_rings_eq_lem_7442 : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMonoNeZeroPred → IsMatrixLinearExistsPred120 := by
  intro o polynomial_rings_eq_lem_2330 sl co s N n d u u' e
  obtain ⟨B₂, e₂, matrix_linear_eq_lem_4104, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.mvpoly_poly_log_height_le_lem_8 s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu lin_indep_exists_lem
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, WittSubspaceNs1172, hs⟩ := polynomial_rings_eq_lem_2330 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 hc => ?_⟩
  have MatrixLinearNs1918 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ MatrixLinearNs1918 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear MatrixLinearNs1918
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have deriv_sum_eq_of_coeff_lem := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (CoreArithmeticNs30 s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ lin_indep_exists_lem
  have linear_recurrence_eq_lem_228 := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have matrixLinearDef_166 : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), mvpoly_poly_tot_deg_ne_zero_lem ϑ (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) w v =
      polynomial_rings_eq_lem_5570 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => linear_recurrence_eq_lem_228 p δ (v i) w (v i) fun x => deriv_sum_eq_of_coeff_lem x _)
  have mu' := ((o.matrixSumMatrixDef_20 s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => MatrixLinearNs992.combinatoricsGraphDef_36 (Φ y : A →+* ℂ) g (((o.mvpoly_poly_log_height_le_lem_8 s N d).2 A F mu).2.1 g)
  generalize matrixSumMatrixDef_20 g.val F = F' at *
  have val_fld_2816 := (o.matrixSumMatrixDef_20 s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : complexAnalyticDef_134 (Φ w : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d F') = mvpoly_poly_log_height_le_lem_8 d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [complexAnalyticDef_134, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (derivDef_6 δ (mvpoly_poly_log_height_le_lem_8 d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [derivDef_6, complexAnalyticDef_134, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_norm_hyp_54 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 IsCoreArithmeticExistsPred468).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨MatrixLinearNs992.matrix_det_sum_eq_lem _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (mvpolyPolyMatrixDef_16 F' (e.φ t))‖ / (B₂ * R ^ e₂)) ArtinGaloisNs1956 (by positivity) (fun b α => ⟨by
      rw [complexAnalyticDef_134, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : CoreArithmeticNs30 s N d → MatrixLinearNs2040 N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => deriv_sum_eq_of_coeff_lem x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_norm_hyp_54]
      exact (inv_mul_le_one₀ IsCoreArithmeticExistsPred468).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (val_fld_2816.2.2.2.2 d mu') ArtinGaloisNs1956 (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [val_fld_2816.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [matrixLinearDef_166, matrixLinearDef_166, PolynomialRingsNs326.tensorLiouvilleDef_6, h_norm_hyp_54] at h
  refine (CombinatoricsGraphNs878.core_arithmetic_eq_of_matrix_zmod_lem p0 IsCoreArithmeticExistsPred468 h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties
