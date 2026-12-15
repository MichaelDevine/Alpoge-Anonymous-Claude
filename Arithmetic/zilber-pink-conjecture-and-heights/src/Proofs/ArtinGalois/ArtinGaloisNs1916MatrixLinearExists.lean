import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.ArtinGalois.MatrixLinearNs796ArtinGalois754
import Proofs.ComplexAnalytic.MatrixLinearNs796PolynomialRingsMvpoly

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open Matrix Complex MatrixLinearNs2372 Filter Topology OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {ι κ : Type}

theorem matrix_linear_exists_lem_1318 [Fintype κ] {k : AlgClosureLoc10} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => log_height_le_lem_46 (y i)).trans (MatrixLinearNs796.finrank_lt_lem_86 y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem polynomial_rings_ne_zero_lem_164 {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : ConvexMeasureNs1122 x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, artin_galois_eq_zero_of_mvpoly_poly_lem_26 p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def IsMvpolyPolyIdealLePred6 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (ArtinGaloisNs1088 (g + r)) :=
  {p ∈ absDef_574 g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem mvpoly_poly_exists_lem_218 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (c₀ : complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M) {T₀ : ArtinGaloisNs1088 (g + r)} (h : T₀ ∈ absDef_574 g r) : ∃ (e : Fin D.n → complexAnalyticDef_96 r → ℤ)
    (φ : Fin D.n → MvPolynomial (tensorLiouvilleDef_74 g r M ⊕ Fin D.n) ℤ), (∀ i, MatrixLinearNs2128 𝔲 (e i)) ∧ ∀ T, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) →
      ConvexMeasureNs1122 (fun i => aeval (mvpolyPolySuppDef_90 c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → complexAnalyticDef_96 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T coeff_ne_zero_of_val_lem => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [mvpoly_poly_exists_of_matrix_lem_2, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (coeff_ne_zero_of_val_lem o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have h_step_hyp_26884 : D.θ T i = ∏ k, OptimalSubvarieties.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have polynomial_rings_not_lem_24 : ∏ k : tensorLiouvilleDef_74 g r M, OptimalSubvarieties.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (OptimalSubvarieties.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, mvpolyPolySuppDef_90, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (coeff_ne_zero_of_val_lem _), zpow_natCast, Finset.prod_div_distrib, h_step_hyp_26884, polynomial_rings_not_lem_24]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem matrix_linear_eq_lem_11516 (val_fld_5106 : IsMatrixLinearIffPred6) {D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M}
    {ψ : ArtinGaloisNs1088 (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → ConvexMeasureNs1122 (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ IsMvpolyPolyIdealLePred6 D 𝒢 a) (ne : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) {S : ArtinGaloisNs1088 r} (h1 : Δ.IsSymm) (h2 : tau_2 Δ = 0) (h3 : S.IsSymm)
    (sum_le_lem_288 : IsCoreArithmeticMemPred42 𝔲 (IsMvpolyPolyIdealLePred6 D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s))) F = 0) {Y : Type}
    {e : Y → complexAnalyticDef_96 r → ℤ} (he : ∀ χ, MatrixLinearNs2128 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) j = mvpolyPolySuppDef_90 c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := matrix_linear_eq_of_matrix_lem_4 val_fld_5106 g r M 𝔲 D ⊤ (IsMvpolyPolyIdealLePred6 D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := diff_eq_lem_36 (M := M) hT.1 h1 h2 h3
  have polynomial_rings_prop_lem_664 : ∀ o c, Differentiable ℂ fun s => OptimalSubvarieties.co M (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (tensor_liouville_eq_of_diff_lem hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 sum_le_lem_288 (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (polynomial_rings_prop_lem_664 o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [tensor_liouville_eq_zero_lem_40]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (polynomial_rings_ne_zero_lem_164 (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem mvpoly_poly_prop_lem_290 (flow : IsMvpolyPolyHasDerivEventuallyPred) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (absSumAbsDef 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (absSumAbsDef 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ SchemesCurvesNs116 δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (IsPolynomialRingsIffPred48 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace IsPolynomialRingsIffPred48 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (IsPolynomialRingsIffPred48 m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ SchemesCurvesNs116 δ := Sum.rec (fun i => artin_galois_eq_zero_lem_262 (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => tensor_liouville_eq_of_has_deriv_lem (tr j) (.of_forall fun m => hasDerivAt_pi.1 (IsPolynomialRingsIffPred48 m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((IsPolynomialRingsIffPred48 m).mono
    fun s h => h.differentiableAt)) rfl (IsPolynomialRingsIffPred48 m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem core_arithmetic_le_lem_5908 {Y : Type} [Fintype Y] [Fintype ι] {S : ArtinGaloisNs1188} {D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs2372.MatrixLinearNs1568 g M) Y} {T : ℕ → ArtinGaloisNs1088 (g + r)} {𝒟} (L : PolynomialRingsNs1332 D T 𝒟)
    (hD : D.ConvexMeasureSitesNs2) [Nonempty (MatrixLinearNs2372.MatrixLinearNs1568 g M)] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) (matrix_linear_dvd_of_ideal_prime_lem : MatrixDetStruct24) (flow : IsMvpolyPolyHasDerivEventuallyPred) (tan : IsHasDerivEventuallyPred2 g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), absSumAbsDef S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, absSumAbsDef S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : ArtinGaloisNs1088 (g + r)) (Z : ArtinGaloisNs1088 r), Δ.IsSymm → tau_2 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (tensorLiouvilleDef_74 g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (mvpolyPolySuppDef_90 D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) Δ Z s) j = mvpolyPolySuppDef_90 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.matrix_linear_prop_of_matrix_lem h0 h_step_hyp_46592 matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨Δ, G⟩ := L.submoduleMvpolyPolyDef tan δ
  obtain ⟨Z, IsConvexMeasureExistsPred82, tr⟩ := L.mvpoly_poly_tot_deg_le_lem_20 G h1 h2
  have ci := fun m => has_deriv_abs_ne_zero_lem D.c₀ D.e (L.mem m) (G.1 m) (IsConvexMeasureExistsPred82 m)
  have ev := mvpoly_poly_prop_lem_290 flow δ (fun a ha => ArtinGaloisNs2300.IsNormNormLePred δ (hK a ha)) (fun i => ArtinGaloisNs2300.IsNormNormLePred δ (ha i)) (x := fun m => IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := IsMatrixLinearLePred D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => abelian_heights_eventually_lem_10 (L.mem m).2 _ (coeff_exists_lem_24 (Δ m) o) (L.tensor_liouville_iff_lem_34.2 (L.ne m o))).mono
      fun s hs => has_deriv_eq_lem_8 _ _ (L.mem m) (G.1 m) (IsConvexMeasureExistsPred82 m) (L.idealSubmoduleDef m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (tensorLiouvilleDef_74 g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (IsNormLePred22 D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id core_arithmetic_iff_lem_206) f) = aeval (Sum.elim (a m) (mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have core_arithmetic_eq_lem_2118 : (fun s m => mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) (Δ m) (Z m) s) j) ∈ SchemesCurvesNs116 δ := by
    simp only [← ci]
    exact tr (core_arithmetic_iff_lem_206 j)
  have := tensor_liouville_eq_of_has_deriv_lem (d := 0) core_arithmetic_eq_lem_2118 (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (IsConvexMeasureExistsPred82 m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [tensor_liouville_eq_zero_lem_40, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [tensor_liouville_eq_zero_lem_40, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (combinatorics_graph_le_lem_808 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (combinatorics_graph_le_lem_808 (L.l χ))).trans this)

theorem abelian_heights_eq_lem_1782 (𝔞 : CoreArithmeticStruct268) (sz : IsFinrankExistsPred16) (u1 : PolynomialRingsNs994) (h_step_hyp_46592 : IsArtinGaloisMemPred42) (flow : IsMvpolyPolyHasDerivEventuallyPred) (mvpoly_poly_ideal_eq_zero_lem_10 : MatrixLinearNs1842.IsMvpolyPolyAbsExistsPred4) (matrix_exp_sum_le_lem : IsMatrixExpSumExistsPred) (tan : IsHasDerivEventuallyPred4) (val_fld_4624 : IsSumProdExistsPred6)
    (matrix_linear_dvd_of_ideal_prime_lem : MatrixDetStruct24) : IsMvpolyPolyWeightedHomogExistsPred42 := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.val_fld_284
  have coreArithmeticDef_2492 := 𝔞.b.val_fld_5832
  refine OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (sz g) (tan g)) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (val_fld_4624 g) (good g))
    (show ConvexMeasureNs412 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨LinearRecurrenceNs138, sz⟩, tan⟩, ⟨val_fld_4624, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : MatrixLinearNs1610 D ⊥ (IsMvpolyPolyIdealLePred6 D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (discrFinrankLogDef_6 p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 polynomial_rings_le_lem_1128 ⟨s, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => ?_⟩
    subst hV
    have matrix_linear_le_lem_512 := matrix_linear_exists_lem_1318 α
    choose c' hc' using ((coreArithmeticDef_2492 g r M _ 𝒯 hg).off T polynomial_rings_le_lem_1128.1).2
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := det_lt_of_coprime_lem k polynomial_rings_exists_lem_148
    refine (hC (s, fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, {j | OptimalSubvarieties.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, mvpoly_poly_eq_lem_1986, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg polynomial_rings_eq_lem_4406, if_neg ((polynomial_rings_eq_lem_3516 μ hμ).trans_ne polynomial_rings_eq_lem_4406), polynomial_rings_eq_lem_3516 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have core_arithmetic_exists_lem_1208 := fun m => matrix_linear_exists_lem_1318 (α m)
  have matrix_linear_ne_zero_lem_334 := fun m => det_lt_of_coprime_lem _ (p m).wt
  have q0 : ∀ m, 0 < discrFinrankLogDef_6 (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(matrix_linear_ne_zero_lem_334 m).1, (matrix_linear_ne_zero_lem_334 m).2.1, (matrix_linear_ne_zero_lem_334 m).2.2, core_arithmetic_exists_lem_1208 m]
  have mvpolyPolyIdealDef_142 := fun a C a0 ha => tendsto_eq_lem_376 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : ArtinGaloisNs1188 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).sum_exists_of_lin_indep_lem, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    mvpolyPolyIdealDef_142 _ 1 (fun m => add_nonneg (matrix_linear_ne_zero_lem_334 m).1 (matrix_linear_ne_zero_lem_334 m).2.2.le) fun m => by linarith [(matrix_linear_ne_zero_lem_334 m).2.1, core_arithmetic_exists_lem_1208 m]⟩
  obtain ⟨k₀, k₁, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := mvpoly_poly_exists_lem_218 D c₀ (p 0).matrix_linear_nonempty_lem_12.1
  have pp : ∀ χ, MatrixLinearNs2128 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ absDef_574 g r := fun m => (p m).matrix_linear_nonempty_lem_12.1
  have integrable_deriv_eq_of_cont_lem := fun m c => artin_galois_mem_of_sum_prod_lem (fun e => (val_fld_4624 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => matrix_linear_eq_lem_7618 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : tensorLiouvilleDef_74 g r M ⊕ (CombinatoricsGraphNs978 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = mvpolyPolySuppDef_90 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, integrable_deriv_eq_of_cont_lem m c₀ j⟩, fun _ _ => rfl⟩
  have polynomial_rings_eq_lem_4492 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = OptimalSubvarieties.co M (p m).T (o, c) / OptimalSubvarieties.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, mvpolyPolySuppDef_90, Sum.elim_inl]
  have mvpolyPolyDef_1280 : ∀ c m, (z (.inl (none, c)) m : ℂ) = artin_galois_eq_lem_56 M (c₀ none) (tau_2 (p m).T) c := fun c m => by
    rw [polynomial_rings_eq_lem_4492, cn, cn, artin_galois_eq_lem_56]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ c, matrixLinearDef_1192 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendsto_iff_lem_14.2 (mvpolyPolyIdealDef_142 (fun m => absSumDef_22 (z (.inl (none, c)) m)) |LinearRecurrenceNs138| (fun m => log_height_le_lem_46 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : MatrixLinearNs2372.MatrixLinearNs1568 g M × MatrixLinearNs2372.MatrixLinearNs1568 g M → (p m).k,
        ∀ c, (y c : ℂ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.2 :=
      ⟨fun c => ⟨matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (p m).T) c.2, by
        have := integrable_deriv_eq_of_cont_lem m (fun _ => c.2) (.inl (none, c.1))
        rwa [mvpolyPolySuppDef_90, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [mvpolyPolyDef_1280, hy, artin_galois_eq_lem_56])]
    exact (artin_galois_le_lem_400 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(matrix_linear_ne_zero_lem_334 m).2.1, core_arithmetic_exists_lem_1208 m]) (add_nonneg (matrix_linear_ne_zero_lem_334 m).1 (matrix_linear_ne_zero_lem_334 m).2.2.le) (abs_nonneg _)))
  have IsAbelianHeightsLePred24 : ∀ a (h : ∀ m, a ∈ (p m).k), matrixLinearDef_1192 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (artin_galois_prop_lem_754 k₀ (((absSumAbsDef S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have mkPlacedTensor : ∀ m o, MatrixLinearSizeNs M (tau_2 (p m).T) (c₀ o) (coeff_exists_lem_24 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (complex_analytic_eq_lem_226 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := matrix_exp_sum_le_lem g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (tau_2 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (coeff_exists_lem_24 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (mkPlacedTensor m o)
    (fun c => ⟨mvpolyPolyDef_1280 c m, by rw [polynomial_rings_eq_lem_4492, complex_analytic_eq_lem_226 (hT m).1, complex_analytic_eq_lem_226 (hT m).1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W matrix_eq_zero_lem_168 using mvpoly_poly_ideal_eq_zero_lem_10 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let PolynomialRingsNs280 : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs2372.MatrixLinearNs1568 g M) (CombinatoricsGraphNs978 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => WittSubspaceNs24 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => IsLogExistsPred24 (c₀ none) (p m).T (p m).k⟩
  have L : PolynomialRingsNs1332 PolynomialRingsNs280 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, mvpolyPolyDef_1280, hA, fun m c₁ => matrix_eq_zero_lem_168 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).polynomial_rings_eq_lem_776 (none, c) :))
      fun h => (p m).ne none (((p m).polynomial_rings_eq_lem_776 _).2 h), IsAbelianHeightsLePred24 _ fun m => (p m).ζ, mvpoly_poly_ideal_mem_lem_34⟩
  have hg := fun m => sum_exists_lem_144 (c₀ := c₀) h0 (p m).matrix_linear_nonempty_lem_12.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, PolynomialRingsNs280.gen j = matrixLinearDef_1192 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (MatrixLinearNs2372.MatrixLinearNs1568 g M) := ⟨c₀ none⟩
  refine core_arithmetic_le_lem_5908 L (L.IsAnalyticLtPred tan matrix_exp_sum_le_lem h4 hM u1 u4 (fun a ha => core_arithmetic_eq_lem_20322.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => wittMvpolyPolyDef_84 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, mvpolyPolyIdealDef_142 _ 1 (fun m => (matrix_linear_ne_zero_lem_334 m).2.1) fun m => by linarith [(matrix_linear_ne_zero_lem_334 m).1, (matrix_linear_ne_zero_lem_334 m).2.2, core_arithmetic_exists_lem_1208 m]⟩
    (fun j m m' h h' => h (((p m).polynomial_rings_eq_lem_776 j).2 (((p m').polynomial_rings_eq_lem_776 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 h_step_hyp_46592 matrix_linear_dvd_of_ideal_prime_lem flow tan
    (fun a ha => IsAbelianHeightsLePred24 a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => combinatorics_graph_le_lem_808 (S := S) (hα · i) ▸ u1.ge (tendsto_iff_lem_14.2
      (mvpolyPolyIdealDef_142 (fun m => absSumDef_22 (α m i)) 1 (fun m => log_height_le_lem_46 _) fun m => by linarith [(matrix_linear_ne_zero_lem_334 m).1, (matrix_linear_ne_zero_lem_334 m).2.1, (matrix_linear_ne_zero_lem_334 m).2.2, artin_galois_le_lem_400 (α m) i])))
    fun m Δ Y a1 a2 a3 polynomial_rings_le_lem_1128 => matrix_linear_eq_lem_11516 𝔞.l.val_fld_3830 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).abs_ne_zero_of_mvpoly_poly_lem_22 (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact core_arithmetic_eq_lem_20322.ge (artin_galois_mem_lem_816 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => absSumDef_22 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : PolynomialRingsNs280.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendsto_iff_lem_14 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, MatrixLinearNs796.finrank_lt_lem_86 (z · m), Finset.sum_div]
  · have e : ∀ a (T : ArtinGaloisNs1088 (g + r)), aeval (Sum.elim a (mvpolyPolySuppDef_90 c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (mvpolyPolySuppDef_90 c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (polynomial_rings_le_lem_1128 _ fun m => (e _ _).trans ((polynomial_rings_ne_zero_lem_164 (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end MixedShimura.ArtinGaloisNs1916
