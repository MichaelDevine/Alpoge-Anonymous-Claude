module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEqPart2
public import Proofs.SchemesCurves.GeneratedCotangentSchemesCurvesEqPart2
public import Proofs.SchemesCurves.GeneratedCotangentInjEqSum
public import Proofs.MatrixLinear.GeneratedCotangentFinrankSubmoduleEq
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisMem
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEqPart3
public import Proofs.ArtinGalois.GeneratedCotangentArtinGalois2190

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem schemes_curves_prop_of_mvpoly_poly_lem_92 {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) {ι : Type} [Fintype ι]
    (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (hwo : w (wittSubspaceDef_1026 o) = 1) (h_weighted_homog_hyp : ∀ i, aeval (fun l => w (wittSubspaceDef_1026 l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_hyp_1606 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, PolynomialRingsNs314 x w (Q i))
    (h_le_hyp_1918 : ∀ i j, ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_step_hyp_13568 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_le_hyp_6934 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, h_le_hyp_6934 i t * MvPowerSeries.pderiv t (∑ t', h_le_hyp_6934 j t' * derivSumDef_6 ω o w wittSubspaceDef_1026 a t') = 0) :
    ω.WittSubspaceNs904 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := artin_galois_prop_lem_1972 hw0 wittSubspaceDef_1026 h_step_hyp_11416 hcov h_step_hyp_10294 Φ h_step_hyp_7622
  obtain ⟨Θ, hΘ⟩ := polynomial_rings_prop_lem_1210 hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 h_le_hyp_6934 hcU Φ h_mem_hyp_1606 ψ hψ
  have h_mem_hyp_2074 := artin_galois_prop_lem_2460 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 C h_le_hyp_6934 hcU Φ h_step_hyp_7622 h_mem_hyp_1606 ψ hψ
    Θ hΘ Q hQ h_le_hyp_1918 h_step_hyp_13568 P hP
  have h_step_hyp_18170 := schemes_curves_prop_lem_320 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 h_le_hyp_6934 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
        (ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_step_hyp_18170]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := inj_eq_of_sum_lem Θ h_mem_hyp_2074
  have hfin := finrank_eq_of_sum_lem Θ h_mem_hyp_2074 (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)) := by
    intro a j
    rw [LinearMap.pi_apply, h_step_hyp_18170, polynomial_rings_prop_of_deriv_sum_lem wittSubspaceDef_1026 h_le_hyp_6934 Φ h_step_hyp_7622 h_mem_hyp_1606 ψ hψ
      ⟨_, sum_prop_lem_28 (hcU j) fun t => polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have mvpoly_poly_submodule_exists_lem_6 := finrank_submodule_eq_of_inj_lem (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, artinGaloisDef_1238 Φ w wittSubspaceDef_1026, inferInstance, inferInstance,
    fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩, by simp [h_coeff_ne_hyp],
    artin_galois_eq_lem_6824 wittSubspaceDef_1026 o hwo Φ ψ, artin_galois_eq_lem_5648 wittSubspaceDef_1026 Φ ψ hψ,
    artin_galois_eq_zero_lem_778 wittSubspaceDef_1026 h_weighted_homog_hyp Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, mvpoly_poly_submodule_exists_lem_6.trans hfin.symm⟩
  exact artin_galois_prop_lem_2190 hw0 wittSubspaceDef_1026 z o h_coeff_ne_hyp hxc Φ h_step_hyp_7622 ψ hψ G hG

end Corollaries.GeneratedCotangent
