module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.PolynomialRingsNs876PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs876AbelianHeightsEq
public import Proofs.ArtinGalois.PolynomialRingsNs876ArtinGaloisEq
public import Proofs.ArtinGalois.PolynomialRingsNs876ConjArtinGalois256
public import Proofs.ArtinGalois.PolynomialRingsNs876MvpolyPolyEq
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Arithmetic2.V.EffectiveForm PolynomialRingsNs876

theorem polynomial_rings_eq_lem_4804 : PolynomialRingsNs876 := by
  intro _ G G' matrix_eq_zero_lem_168 hT h_le_hyp_5934 h_step_hyp_12104 val_fld_5022 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have h_step_hyp_58680 : Lift G G' := matrix_eq_zero_lem_168.lift
  obtain ⟨_, h_step_hyp_17138, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_hyp_17138.2.2.2.1
  have h_le_hyp_10964 : S.ω.g ≤ g := h_step_hyp_17138.2.2.2.2.2.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => h_step_hyp_58680.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := h_le_hyp_5934 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, h_step_hyp_56530, -, hδ, hH, h_step_hyp_10084, h_mem_hyp_26⟩ :=
    h_step_hyp_12104 S (G g) θ (hS.mono (hG.core_arithmetic_le_lem_36 g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).ConvexMeasureNs74 fun l => f (η l) := S.G.polynomial_rings_eq_lem_3870 S.homogeneous f hQ
  have h_mem_hyp_2476 : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have h_step_hyp_44966 : ∀ l, AlgOfSize (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    mvpoly_poly_eq_lem_1104 hG hT hbasis Γ (h_step_hyp_56530 l)
  obtain ⟨a, w, hw, hfix, log_height_finrank_log_le_lem_8⟩ := artin_galois_exists_lem_266 hG hT hS hP hbasis Γ
  have h_step_hyp_580 : ∀ l, AlgOfSize (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    log_height_finrank_log_le_lem_8 _ (η l) (hG.core_arithmetic_le_lem_262 3 g) (h_step_hyp_44966 l)
  obtain ⟨n, core_arithmetic_le_lem_1142, hnle, h_abs_le_hyp_90⟩ := core_arithmetic_exists_lem_418 P hw hfix hQf h_step_hyp_580 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.core_arithmetic_le_lem_6198 40 le_rfl
  have hn : n ≤ G' g := by
    refine mvpoly_poly_ideal_exists_lem_42 (i := 45) (hnle.trans (hG.core_arithmetic_le_lem_62 (hG.artin_galois_le_of_nat_deg_lem hM ?_))) (by norm_num)
    exact hr.trans (hG.core_arithmetic_le_lem_262 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.log_le_lem_14 (i := 0) le_rfl le_rfl
  have h_le_hyp_1760 : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.log_le_lem_14 (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := polynomial_rings_iff_lem_414 val_fld_5022 (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have h_step_hyp_40434 : g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := polynomial_rings_iff_lem_414 val_fld_5022 (h_mem_hyp_26.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : PolynomialRingsNs2214 (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.tensor_liouville_le_lem_8 (i := 1) hp (h_le_hyp_10964.trans (hG.core_arithmetic_le_lem_262 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.prop_fld_114 i c).1.mono (hG.core_arithmetic_le_lem_262 1 (G g))
  have hV : PolynomialRingsNs2214 (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.convex_measure_prop_of_measurable_lem hV₂).convex_measure_prop_of_measurable_lem hV₃).mono (mvpoly_poly_ideal_exists_lem_42 (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.abelian_heights_le_lem_2 h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.abelian_heights_le_lem_2 h_le_hyp_1760) (by norm_num)
    have matrix_linear_eq_lem_9940 : G^[2] g ≤ G^[5] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    have h_eq_hyp_8098 := hG.log_le_lem_14 e1 e2
    have h_le_hyp_5846 := hG.log_le_lem_14 (hG.up h_eq_hyp_8098 (le_refl 6)) (hG.up matrix_linear_eq_lem_9940 (by norm_num : 5 ≤ 6))
    exact h_le_hyp_5846
  have h_step_hyp_46046 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.artinGaloisDef_1510 D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have h_step_hyp_59178 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ x ∈ S.abelianHeightsDef_224 P) ∧ (x ∈ H ↔ S.arithmeticAction τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (mvpoly_poly_ideal_exists_lem_42 (i := 0) le_rfl (by norm_num))
      basis := hbasis
      convex_measure_prop_lem_1812 := ⟨h_mem_hyp_2476, hQf, fun l => (h_step_hyp_44966 l).mono (mvpoly_poly_ideal_exists_lem_42 le_rfl (by norm_num))⟩
      val_fld_3694 := hH
      combinatorics_graph_le_lem_2338 := ⟨o', b, T', h_mem_hyp_26.mono (mvpoly_poly_ideal_exists_lem_42 (i := 2) le_rfl (by norm_num))⟩
      le := h_step_hyp_10084
      schemes_curves_exists_lem_46 := artin_galois_prop_lem_168 _ hH
      index := ⟨core_arithmetic_le_lem_1142, hn, h_abs_le_hyp_90⟩
      constants := ⟨hV, hp.trans (mvpoly_poly_ideal_exists_lem_42 (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      val_fld_412 := h_step_hyp_46046
      artin_galois_prop_of_submodule_lem_10 := h_step_hyp_59178 }⟩

end Corollaries.LogCotangent
