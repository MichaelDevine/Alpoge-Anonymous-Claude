import Proofs.MatrixLinear.MatrixLinearNs1840CoeffDegSum
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G

theorem coreArithmeticDef_42 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (artin_galois_eq_lem_4184 : MatrixLinearNs1854.MatrixLinearNs628) (matrix_linear_le_lem_2088 : ComplexAnalyticNs108.IsMatrixLinearExistsPred254) (sum_exists_lem_330 : ComplexAnalyticNs108.IsDiffExistsPred6) (matrix_linear_eq_lem_6368 : ComplexAnalyticNs108.IsPolynomialRingsExistsPred428) : SchemesCurvesNs34 := by
  intro g r
  obtain ⟨κ, hκ⟩ := artin_galois_eq_lem_4184 g 1 one_pos
  obtain ⟨C, hC, hT⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨cF, hF⟩ := sum_exists_lem_330 g
  obtain ⟨c₂, h₂⟩ := matrix_linear_eq_lem_6368 g
  obtain ⟨e, he⟩ := core_arithmetic_le_lem_288 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS mvpoly_poly_submodule_exists_lem_6 hq h0 hm hb hact matrix_det_eq_lem_252 hε polynomial_rings_eq_of_mvpoly_poly_lem_560
  have matrix_linear_prop_lem_2132 : ∀ τ, MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ → MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 τ := fun τ h => ((val_fld_5530 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (matrix_linear_prop_lem_2132 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (mvpoly_poly_submodule_exists_lem_6 hx)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((core_arithmetic_le_lem_6338 g 𝔥 _ (matrix_linear_prop_lem_2132 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have polynomial_rings_eq_lem_3516 : AbelianHeightsNs314 (B ^ (e + 1)) v := by
    refine artin_galois_le_lem_50 ((hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  generalize B ^ (e + 1) = X at x1 polynomial_rings_eq_lem_3516 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_eq_hyp_5178⟩ := hF (ComplexAnalyticNs108.submoduleDef_244 v)
  have hw : ∀ T ∈ absDef_574 g r, MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T) ∈ ArtinGaloisNs2080 g ∧ IsAbsExistsPred380 (MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T)) = artinGaloisDef_132 (tau_2 T) := fun T hT => by
    have e1 := (core_arithmetic_eq_lem_9840 g).1 (tau_2 T) hT.2
    exact ⟨by change sym _ ∈ absDef_314 g; rw [e1]; exact hT.2, congrArg artinGaloisDef_132 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨artin_galois_le_lem_50 (hS γ hγ).1 x1, artin_galois_le_lem_50 (hS γ hγ).2 x1⟩) polynomial_rings_eq_lem_3516 _ hm (artin_galois_le_lem_50 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).1 (le_trans (le_of_eq (by ring)) polynomial_rings_eq_of_mvpoly_poly_lem_560) fun γ ⟨L, abelianHeightsDef_260, complexAnalyticDef_38⟩ => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_det_eq_lem_252 γ ⟨L, abelianHeightsDef_260.trans (by nlinarith), complexAnalyticDef_38⟩
      rw [← hact, ← (hw _ mvpoly_poly_eq_lem_1986.1).2]
      refine ((h_eq_hyp_5178 _ (hw _ mvpoly_poly_eq_lem_1986.1).1).2 X _ hX (by rw [(hw _ mvpoly_poly_eq_lem_1986.1).2]; exact artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986.2.2.1 x1)).2 fun p q => ?_
      refine polynomial_rings_eq_lem_4406 (fun T => Φ (MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_eq_hyp_5178 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact artin_galois_le_lem_50 hT.2.2.1 x1)).1
          (matrix_iff_lem_2.2 polynomial_rings_eq_lem_3516) p q) fun T h => ?_
      rw [(h_eq_hyp_5178 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ (hq T h)) core_arithmetic_eq_lem_15176).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (val_fld_5530 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).2.2.2.1 _ (key τ hτ))⟩)

theorem core_arithmetic_eq_lem_9248 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) {𝔩 h_step_hyp_27536 : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) (hle : h_step_hyp_27536 ≤ 𝔩) : h_step_hyp_27536 = 𝔩 := by
  have e : ∀ A : AbelianHeightsNs14 G ℚ, complexAnalyticDef_136 ℚ γ A = combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹ := fun A => by rw [← matrix_mem_lem_264]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨combinatoricsGraphDef_32 γ.1 * A.1 * (combinatoricsGraphDef_32 γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← core_arithmetic_eq_lem_5390 γ A.1, ← core_arithmetic_eq_lem_5390 γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => complexAnalyticDef_136 ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : combinatoricsGraphDef_32 γ.1 * B.1 * (combinatoricsGraphDef_32 γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem matrix_linear_eq_lem_3406 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (matrix_linear_eq_lem_2898 : IsMatrixLinearMemPred68) : coreArithmeticDef_2390 := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := matrix_linear_eq_lem_2898 g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ combinatorics_graph_mem_lem_360 ⊥ T, complexAnalyticDef_136 ℚ (ρ γ) x ∈ combinatorics_graph_mem_lem_360 ⊥ T := fun γ hγ x hx => by
    have a1 := (((val_fld_5106 g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.artin_galois_iff_lem_678.1 (polynomial_rings_not_lem_24 (n1.artin_galois_iff_lem_678.2 (h γ hγ)))
    have a3 := (val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 _ (D.prop_fld_1120 γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (sqrtNormIntegralDef (g + r)).1] at a3
    have polynomial_rings_le_lem_1128 := core_arithmetic_eq_lem_9248 _ a3 (sup_le (((val_fld_5106 g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have polynomial_rings_le_lem_1056 := (polynomial_rings_le_lem_1608 _ (D.prop_fld_1120 γ).1 x).1 hx
    rw [combinatorics_graph_mem_lem_360, polynomial_rings_le_lem_1128, ← matrix_mem_lem_264] at polynomial_rings_le_lem_1056
    exact polynomial_rings_le_lem_1056
  have h2 : ∀ γ, ∀ x ∈ combinatorics_graph_mem_lem_360 ⊥ T, complexAnalyticDef_136 ℚ (ρ γ) x ∈ combinatorics_graph_mem_lem_360 ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, core_arithmetic_eq_lem_23376]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, core_arithmetic_eq_lem_6512]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (val_fld_5106 g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => convexMeasureDef_106 x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 ⊥ T) := D.mon (combinatorics_graph_mem_lem_360 ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((val_fld_5106 g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
