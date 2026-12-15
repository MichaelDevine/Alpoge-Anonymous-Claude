import Proofs.ArtinGalois.ArtinGaloisNs2390ArtinGaloisNs1744
import Proofs.ArtinGalois.ArtinGaloisNs2390ArtinGaloisExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.ArtinGaloisNs2390
open MvPolynomial IntermediateField PolynomialRingsNs Matrix ArtinGaloisNs2890.PolynomialRingsNs1370 ArtinGaloisNs2890.W
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 Lift PolynomialRingsNs1702 IsMvpolyPolyMemPred14 IsPolyDiffExistsPred)
noncomputable section

theorem artin_galois_eq_lem_56 {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem artin_galois_eq_lem_7734 : IsArtinGaloisEqPred1748 := by
  intro _ artin_galois_prop_of_mvpoly_poly_lem_186 bij_dvd_lem base convex_measure_eq_lem_4656 root κ Ω _ _ _ _ _ _ f d2 kt h_step_hyp_28982 b m ι q φ n tac_step_34 g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := submodule_mem_lem_6 g.tac_step_34
  choose φ' hφ using fun j => sum_le_lem_4 (φ j) (g.polynomial_rings_exists_lem_300 j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrix_linear_exists_lem_20 w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ matrix_linear_prop_lem_1100 _ hw
  have K := sum_eq_lem_20 artin_galois_prop_of_mvpoly_poly_lem_186 h_step_hyp_28982.subtype g.mvpoly_poly_deriv_eq_lem_24 h0 h3 hw ht
  have p0 := (g.mvpoly_poly_deriv_eq_lem_24.pr 0).2
  have mem : IsSumExistsPred2 f b (map (algebraMap Ω W) (q 0)) := mvpoly_poly_matrix_ne_zero_lem_2 (artin_galois_eq_lem_668 artin_galois_prop_of_mvpoly_poly_lem_186 (IsScalarTower.toAlgHom κ Ω W) g.mvpoly_poly_deriv_eq_lem_24)
  have ev : eval (IsConvexMeasureExistsPred2 (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((matrix_linear_eq_lem_11338 t _).symm.trans (by rw [p0.on, map_zero]))
  have primeDef_258 : AlgebraicIndependent κ (IsConvexMeasureExistsPred2 (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (prime_exists_lem_40 p0
    (it.eq_zero_of_aeval_eq_zero _ ((matrix_linear_eq_lem_11338 t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have polynomialRingsDef_452 : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), IsConvexMeasureExistsPred2 (fun i => (matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).pull (ι 0 i)) s =
    IsConvexMeasureExistsPred2 (ι 0) ((matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrix_linear_exists_lem_20 s) := fun L _ _ s => _root_.funext fun i => (matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrix_linear_eq_lem_7390 s _
  have co := fun l Ψ a ψ c => artin_galois_exists_lem_268 (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrix_linear_eq_lem_4342 (p0.hom.1 i)) (Nat.mul_pos one_pos p0.nat_deg_exists_lem_2) hw a
  rw [polynomialRingsDef_452, ← ht] at co
  generalize IsConvexMeasureExistsPred2 (ι 0) t = x at K ev primeDef_258 co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := κ) (y := x) (y' := f.matrix_linear_exists_lem_20 x) (((RingHom.injective_iff_ker_eq_bot _).1 primeDef_258).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (matrix_linear_prop_lem_1100 f primeDef_258)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : ArtinGaloisNs82 κ 2), σ ∘ G.matrix_linear_exists_lem_20 x = G.matrix_linear_exists_lem_20 (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have tensorPower : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).matrix_linear_exists_lem_20 x := fun l => by
    induction l with
    | zero => exact (f.abs_eq_lem_822 0 x).symm
    | succ l ih => rw [ArtinGaloisNs82.matrix_linear_eq_lem_7078, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := bij_dvd_lem κ W f d2 b x primeDef_258
  obtain ⟨l, convexMeasureDef_642, hl⟩ := complexAnalyticDef_38 Φ (congrFun hΦ) Φ.bijective
  have hx := tensorPower l
  have hq : Q ∣ up W (f.pow l) (witt_subspace_eq_lem_6 _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := primeDef_258.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ linear_recurrence_le_lem x ∪ coeff_eq_lem_6 Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.abs_eq_lem_822, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((polynomial_rings_exists_lem_254 σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [tensor_liouville_eq_lem_944, e.2]; exact dvd_mul_left _ _)
  have artinGaloisDef_260 : w 0 / w 1 ∈ core_arithmetic_eq_lem_154 κ (linear_recurrence_le_lem x) := abs_le_lem_2022 (Set.union_subset (polynomial_rings_iff_lem_288 _) fun c e => matrix_linear_iff_lem_780.2 ((abelianHeightsDef_260 Q mem ev).1 c e))
    (matrix_linear_iff_lem_780.2 (polynomial_rings_eq_lem_4600 (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, h_step_hyp_47426, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, h_step_hyp_44734, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, h_step_hyp_59700, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, ArtinGaloisNs82.abs_eq_lem_24, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (witt_subspace_eq_lem_6 Ψ) hq
    rw [mvpoly_poly_prime_eq_lem_8, MvPolynomial.map_map] at this
    rw [ArtinGaloisNs82.abs_eq_lem_24, polynomial_rings_eq_lem_6264]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.abs_eq_lem_504 l ▸ d2.trans (Nat.le_self_pow convexMeasureDef_642.ne' _)
  have core_arithmetic_eq_lem_19620 : Transcendental κ (w 0 / w 1) := (matrixLinearDef_916 hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := core_arithmetic_prop_of_inj_lem (f.pow l) primeDef_258 hx
  obtain ⟨u, hu⟩ := sj (abs_le_lem_2022 (artin_galois_exists_lem_446 _) artinGaloisDef_260)
  have h_mem_hyp_4186 : u ∈ core_arithmetic_eq_lem_154 κ (linear_recurrence_le_lem x) := (linear_recurrence_iff_lem_94 j).1 (by rwa [mvpoly_poly_mem_lem_128, hu])
  have h_step_hyp_42406 : Transcendental κ u := fun h => core_arithmetic_eq_lem_19620 (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ core_arithmetic_eq_lem_154 κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := artin_galois_exists_lem_598 (κ := κ) hw ((matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrixLinearDef_6 (complexAnalyticDef_6 h_step_hyp_28982.subtype h_step_hyp_44734)) (by
      have := (linear_recurrence_iff_lem_94 j).2 h
      rwa [Set.image_singleton, hj, hu, artin_galois_eq_lem_56 z₁ k₁, ht, ← ArtinGaloisNs82.matrix_linear_eq_lem_10810] at this)
    obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) convexMeasureDef_642 (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, polynomial_rings_iff_lem_520, polynomial_rings_iff_lem_520]
        exact base κ L (f.pow l) dl x ψ u ⟨li, matrix_linear_iff_lem_780.1 h_mem_hyp_4186, h_step_hyp_42406, matrix_linear_iff_lem_780.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [polynomialRingsDef_452, matrix_linear_eq_of_matrix_det_lem_134, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (artin_galois_prop_lem_1350 core_arithmetic_eq_lem_19620 (abs_le_lem_2022 (artin_galois_exists_lem_446 _) artinGaloisDef_260) fun y => matrix_linear_le_lem_238 y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F tac_step_34 ⟨d2, f.hom, f.prop_fld_1726⟩ convexMeasureDef_642 (_root_.funext (f.abs_eq_lem_822 l))
    (convex_measure_eq_lem_4656 κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] tac_step_34 ⟨dl, (f.pow l).hom, (f.pow l).prop_fld_1726⟩ li (fun r hr => ?_)
      (artin_galois_iff_lem_332 j (matrix_linear_nonempty_lem_12 it h_step_hyp_28982.subtype g.matrix_linear_nonempty_lem_12 ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine matrix_linear_iff_lem_780.1 (IsCoreArithmeticEqPred2 (mt polynomial_rings_iff_lem_366.1 h_step_hyp_42406) h (Set.Subset.trans ?_ (abs_le_lem_2022 (matrix_linear_subset_lem_42 x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [polynomial_rings_iff_lem_288 _ hr, abs_le_lem_2022 (artin_galois_subset_lem_6 (f.pow l) x0) (by
      have := (linear_recurrence_iff_lem_94 ψ).2 h_mem_hyp_4186
      rwa [mvpoly_poly_mem_lem_128, show ψ ∘ x = (f.pow l).matrix_linear_exists_lem_20 x from _root_.funext li.app] at this), h_mem_hyp_4186]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (artin_galois_eq_lem_56 z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨h_step_hyp_44734, e1⟩, h_step_hyp_47426, hu.trans (artin_galois_eq_lem_56 z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨h_step_hyp_59700, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (artin_galois_eq_lem_56 z₂ k₂))⟩, h_step_hyp_44734, e1⟩⟩

end
end ArtinGaloisNs2890.ArtinGaloisNs2390
