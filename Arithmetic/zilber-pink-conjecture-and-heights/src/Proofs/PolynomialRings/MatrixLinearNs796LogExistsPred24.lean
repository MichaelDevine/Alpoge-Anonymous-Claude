import Proofs.PolynomialRings.MatrixLinearNs796CoreArithmeticMem
import Proofs.MatrixLinear.MatrixLinearNs796ArtinGaloisExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def IsLogExistsPred24 (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) (o : complexAnalyticDef_96 r) (ω : MatrixLinearNs1568 g M → k) (d : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = derivDef_10 M (tau_2 T) c₀ 0 w b) ∧ ∀ c c', OptimalSubvarieties.co M T (o, c) ≠ 0 → (d c c' : ℂ) = derivDef_10 M (tau_2 T) c (coeff_exists_lem_24 T o) w c'
theorem mvpoly_poly_log_le_lem {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem val_mem_lem_76 {k : AlgClosureLoc10} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : ArtinGaloisNs1188} {D : ArtinGaloisNs2300 S (complexAnalyticDef_96 r) (MatrixLinearNs1568 g M) X} {T : ℕ → ArtinGaloisNs1088 (g + r)} {𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M}
theorem PolynomialRingsNs1332.artin_galois_eq_lem_88 (L : PolynomialRingsNs1332 D T 𝒟) (χ m) {c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M} (h : OptimalSubvarieties.co M (T m) (none, c none) ≠ 0) : (D.artin_galois_eq_lem_88 χ c m : ℂ) =
    ∏ μ, (OptimalSubvarieties.co M (T m) (some μ, c (some μ)) / OptimalSubvarieties.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prod_eq_of_sum_lem_34 (fun o => OptimalSubvarieties.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem PolynomialRingsNs1332.IsAnalyticLtPred (L : PolynomialRingsNs1332 D T 𝒟) (tan : IsHasDerivEventuallyPred2 g M) (matrix_exp_sum_le_lem : IsMatrixExpSumExistsPred) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (matrixLinearDef_1192 S x) → matrixLinearDef_1192 S x ∈ D.k₀) (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ a ∈ D.K, a ∈ S.CoreArithmeticNs16) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @ConvexMeasureNs1494 (S.k m) (S.sum_exists_of_lin_indep_lem m) (D.schemes_curves_prop_lem_1272 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', OptimalSubvarieties.co M (T m) j ≠ 0 → OptimalSubvarieties.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = IsLogExistsPred24 (D.c₀ none) (T m) (S.k m))
    (schemes_curves_prop_lem_1272 : ∀ m, D.schemes_curves_prop_lem_1272 m = WittSubspaceNs24 M 𝔲 (T m)) (pp : ∀ χ, MatrixLinearNs2128 𝔲 (D.e χ)) : D.ConvexMeasureSitesNs2 where
  o := ho
  alg := alg
  matrix_linear_mem_of_mvpoly_poly_lem_134 := matrix_linear_mem_of_mvpoly_poly_lem_134
  pos := pos
  one := L.mvpoly_poly_eq_lem
  nz o c m m' h := L.artin_galois_ne_lem.2 (nz _ _ _ (L.artin_galois_ne_lem.1 h))
  artin_galois_eq_lem_7742 χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  IsAbelianHeightsLePred24 := L.IsAbelianHeightsLePred24
  wt := wt
  mvpolyPolyDef_950 := ⟨_, fun o c b => artin_galois_mem_of_mvpoly_poly_lem_90 D.K.toSubfield (artin_galois_prop_lem_2140 (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.IsAbelianHeightsLePred24.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.IsAbelianHeightsLePred24.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.IsAbelianHeightsLePred24.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => ArtinGaloisNs2300.matrix_linear_eventually_of_ideal_lem (.inl (o, e))) _, fun δ => (L.submoduleMvpolyPolyDef tan δ).elim fun _ G => L.mvpolyPolyDef_950 G⟩
  core_arithmetic_eq_lem_9840 δ h o c hc := (L.submoduleMvpolyPolyDef tan δ).elim fun _ G => L.core_arithmetic_eq_lem_9840 G h o fun m => nz _ _ _ (L.artin_galois_ne_lem.1 hc)
  prop_fld_1170 δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.submoduleMvpolyPolyDef tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.artinGaloisDef_26 G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, OptimalSubvarieties.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.mvpoly_poly_tot_deg_le_lem G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  prop_fld_1392 := by
    obtain ⟨n, hn⟩ := matrix_exp_sum_le_lem g M h4 hM
    refine ⟨n * (2 + Fintype.card (MatrixLinearNs1568 g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have PolynomialRingsNs1206 : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (tau_2 (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (coeff_exists_lem_24 (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (matrix_linear_eq_lem_7618 (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.tensor_liouville_iff_lem_34.2 (L.artin_galois_ne_lem.1 hc)) (fun c' => ⟨L.u c' m, L.tensor_liouville_eq_lem_748 o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log PolynomialRingsNs1206]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have mvpoly_poly_eq_lem_1986 := mvpoly_poly_log_le_lem hE.1 (v.nonneg _) h2
      have polynomial_rings_eq_lem_4406 := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (mvpoly_poly_log_le_lem hE.1 (v.nonneg _) (hu e).1) (mvpoly_poly_log_le_lem hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at polynomial_rings_eq_lem_4406
      rw [← Real.le_log_iff_exp_le (pow_pos PolynomialRingsNs1206 _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.artin_galois_ne_lem.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine val_mem_lem_76 v V hV ?_
    by_contra hn
    rw [L.artin_galois_eq_lem_88 χ m (L.artin_galois_ne_lem.1 (hb none).1)] at hn
    refine h (schemes_curves_prop_lem_1272 m ▸ ⟨_, c, fun Z IsConvexMeasureExistsPred82 => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z IsConvexMeasureExistsPred82
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.cardProdDef, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.artin_galois_ne_lem.1 (hb o).1)))] at this

theorem PolynomialRingsNs1332.fin (L : PolynomialRingsNs1332 D T 𝒟) (hD : D.ConvexMeasureSitesNs2) [Nonempty (MatrixLinearNs1568 g M)] (h0 : CardStruct) (h_step_hyp_46592 : IsArtinGaloisMemPred42) (matrix_linear_dvd_of_ideal_prime_lem : MatrixDetStruct24) (flow : IsMvpolyPolyHasDerivEventuallyPred)
    (tan : IsHasDerivEventuallyPred2 g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, absSumAbsDef S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : ArtinGaloisNs1088 (g + r)) (Z : ArtinGaloisNs1088 r), Δ.IsSymm → tau_2 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (tensorLiouvilleDef_74 g r M ⊕ X) K,
      (∀ m, aeval (mvpolyPolySuppDef_90 D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 D.c₀ D.e (abs_ne_zero_of_mvpoly_poly_lem_22 (T m) Δ Z s) j = mvpolyPolySuppDef_90 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.matrix_linear_prop_of_matrix_lem h0 h_step_hyp_46592 matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨Δ, G⟩ := L.submoduleMvpolyPolyDef tan δ
  obtain ⟨Z, IsConvexMeasureExistsPred82, tr, ev⟩ := L.cont_has_deriv_mem_of_compact_lem G flow K hK h1 h2
  have := tensor_liouville_eq_of_has_deriv_lem (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (IsConvexMeasureExistsPred82 m) hm j))
  simp only [tensor_liouville_eq_zero_lem_40, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (combinatorics_graph_le_lem_808 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (combinatorics_graph_le_lem_808 (L.l χ))).trans this)

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
