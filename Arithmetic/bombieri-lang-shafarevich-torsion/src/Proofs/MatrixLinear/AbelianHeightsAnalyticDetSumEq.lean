module
public import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
public import Proofs.ArtinGalois.AbelianHeightsArtinGalois1164
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart5
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology CombinatoricsGraphAnalyticNs4

private theorem det_sum_eq_of_matrix_lem_8 {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem lin_indep_submodule_eq_lem_14 {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact artin_galois_eq_lem_3364 schemes_curves_eq_lem_186 schemes_curves_eq_lem_3186 L K g x
    ⟨hx, inferInstance⟩

private theorem sum_eq_lem_2090 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_14 x hx
  let b := Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem matrix_det_eq_of_sum_lem_18 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : AbelianHeightsNs168 L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.primeSpectrumCoeffDef L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have artin_galois_le_lem_3434 : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [artin_galois_le_lem_3434, det_sum_eq_of_matrix_lem_8, AbelianHeightsNs168.primeSpectrumCoeffDef, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {hM : 0 < M}

private def CombinatoricsGraphNs180 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ))
    (x : Fin g → mvpolyPolyDef_804 hM ρ) (a : mvpolyPolyDef_804 hM ρ) : Prop :=
  ∀ᶠ z in combinatoricsGraphDef_524 g, HasFDerivAt (matrixDef_862 i τ a)
    (∑ k, matrixDef_862 i τ (δ k a) z • fderiv ℂ (matrixDef_862 i τ (x k)) z) z

private theorem matrix_linear_prop_lem_292 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ}
    (h_step_hyp_14206 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : CombinatoricsGraphNs180 i τ δ x (x l) := by
  filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS (1 : L),
    combinatorics_graph_eventually_lem_32 (hM := hM) hS (0 : L), diff_eventually_lem_10 hS (x l)]
    with z matrix_linear_eq_lem_13028 h_step_hyp_21172 hd
  simp only [map_one, map_zero] at matrix_linear_eq_lem_13028 h_step_hyp_21172
  have h_abs_hyp_36 : ∀ k, matrixDef_862 i τ (δ k (x l)) z • fderiv ℂ (matrixDef_862 i τ (x k)) z =
      if l = k then fderiv ℂ (matrixDef_862 i τ (x k)) z else 0 := by
    intro k
    rw [h_step_hyp_14206 k l]
    split_ifs <;> simp [matrix_linear_eq_lem_13028, h_step_hyp_21172]
  simp_rw [h_abs_hyp_36]
  simpa using hd.hasFDerivAt

private theorem matrix_linear_prop_lem_368 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ} (l : L) :
    CombinatoricsGraphNs180 i τ δ x (algebraMap L (mvpolyPolyDef_804 hM ρ) l) := by
  filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS (0 : L),
    combinatorics_graph_eventually_lem_38 (combinatorics_graph_eventually_lem_32 (hM := hM) hS l)] with z h_step_hyp_21172 hn
  simp only [map_zero] at h_step_hyp_21172
  simp only [Derivation.map_algebraMap, h_step_hyp_21172, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem matrix_linear_prop_lem_2064 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ} {a b : mvpolyPolyDef_804 hM ρ}
    (ha : CombinatoricsGraphNs180 i τ δ x a) (hb : CombinatoricsGraphNs180 i τ δ x b) : CombinatoricsGraphNs180 i τ δ x (a + b) := by
  filter_upwards [ha, hb, combinatorics_graph_eventually_lem_38 (combinatorics_graph_eventually_lem_2 hS a b),
    Filter.eventually_all.2 fun k => combinatorics_graph_eventually_lem_2 hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem matrix_linear_prop_lem_116 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ} {a b : mvpolyPolyDef_804 hM ρ}
    (ha : CombinatoricsGraphNs180 i τ δ x a) (hb : CombinatoricsGraphNs180 i τ δ x b) : CombinatoricsGraphNs180 i τ δ x (a * b) := by
  have hk : ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ k, matrixDef_862 i τ (δ k (a * b)) z =
      matrixDef_862 i τ a z * matrixDef_862 i τ (δ k b) z + matrixDef_862 i τ b z * matrixDef_862 i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [combinatorics_graph_eventually_lem_2 hS (a * δ k b) (b * δ k a), combinatorics_graph_eventually_lem_18 hS a (δ k b),
      combinatorics_graph_eventually_lem_18 hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, combinatorics_graph_eventually_lem_38 (combinatorics_graph_eventually_lem_18 hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem matrix_linear_prop_lem_230 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ} {a : mvpolyPolyDef_804 hM ρ}
    (ha : CombinatoricsGraphNs180 i τ δ x a) : CombinatoricsGraphNs180 i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := matrix_linear_prop_lem_368 (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ k, matrixDef_862 i τ (δ k a⁻¹) z =
      -((matrixDef_862 i τ a z)⁻¹ ^ 2 * matrixDef_862 i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [combinatorics_graph_eventually_lem_12 hS (a⁻¹ ^ 2 * δ k a), combinatorics_graph_eventually_lem_18 hS (a⁻¹ ^ 2) (δ k a),
      combinatorics_graph_eventually_lem_6 hS a⁻¹ 2, combinatorics_graph_eventually_lem_14 hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, combinatorics_graph_eventually_lem hS ha0, combinatorics_graph_eventually_lem_38 (combinatorics_graph_eventually_lem_14 hS a), hk]
    with z hza coeff_ne_zero_of_val_lem hn hk
  have h := ((hasFDerivAt_inv coeff_ne_zero_of_val_lem).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem matrix_linear_prop_of_poly_deriv_lem_2 (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ} {a : mvpolyPolyDef_804 hM ρ}
    (q : Polynomial (mvpolyPolyDef_804 hM ρ)) (hq : ∀ n, CombinatoricsGraphNs180 i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : CombinatoricsGraphNs180 i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have diff_deriv_eq_lem_12 : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : mvpolyPolyDef_804 hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : mvpolyPolyDef_804 hM ρ) * a ^ (n - 1) with h_step_hyp_8568
  have hD : D ≠ 0 := by rwa [diff_deriv_eq_lem_12] at h1
  set u : Fin g → mvpolyPolyDef_804 hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with h_step_hyp_42056
  have h_ne_zero_hyp_1834 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_sum, map_zero] at h
    have h_abs_hyp_36 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : mvpolyPolyDef_804 hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [h_step_hyp_42056]
    linear_combination h
  have e1 : ∀ᶠ w in combinatoricsGraphDef_524 g,
      (∑ n ∈ s, matrixDef_862 i τ (q.coeff n) w * matrixDef_862 i τ a w ^ n) = 0 := by
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS 0, sum_eventually_lem_12 hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_18 hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_6 hS a n] with w hw0 h_sum_hyp_88 h_step_hyp_58078 h_mem_hyp_2700
    simp only [map_zero] at hw0
    rw [← h0, matrix_linear_eq_of_mvpoly_poly_lem_12, h_sum_hyp_88] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [h_step_hyp_58078 n hn, h_mem_hyp_2700 n hn]
  have h_step_hyp_50370 := combinatorics_graph_eventually_lem_38 e1
  have coreArithmeticDef_430 : ∀ᶠ w in combinatoricsGraphDef_524 g, matrixDef_862 i τ D w =
      ∑ n ∈ s, matrixDef_862 i τ (q.coeff n) w * (n : ℂ) * matrixDef_862 i τ a w ^ (n - 1) := by
    filter_upwards [sum_eventually_lem_12 hS s (fun n => q.coeff n * (n : mvpolyPolyDef_804 hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_18 hS (q.coeff n * (n : mvpolyPolyDef_804 hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_18 hS (q.coeff n) (n : mvpolyPolyDef_804 hM ρ),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_32 (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_6 hS a (n - 1)] with w hsum hm1 matrix_linear_eq_zero_lem_508 hc hp
    rw [h_step_hyp_8568, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, matrix_linear_eq_zero_lem_508 n hn, hn', hp n hn]
  have norm_sum_le_lem_4 : ∀ᶠ w in combinatoricsGraphDef_524 g, ∀ k, matrixDef_862 i τ (u k) w =
      ∑ n ∈ s, matrixDef_862 i τ a w ^ n * matrixDef_862 i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [sum_eventually_lem_12 hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_18 hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => combinatorics_graph_eventually_lem_6 hS a n] with w hsum hm hp
    rw [h_step_hyp_42056]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have h_step_hyp_21206 : ∀ᶠ w in combinatoricsGraphDef_524 g, ∀ k,
      matrixDef_862 i τ (δ k a) w = -matrixDef_862 i τ (u k) w * (matrixDef_862 i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [combinatorics_graph_eventually_lem_18 hS (-u k) D⁻¹, combinatorics_graph_eventually_lem_12 hS (u k), combinatorics_graph_eventually_lem_14 hS D]
      with w hm hn hi
    rw [h_ne_zero_hyp_1834 k, hm, hn, hi]
  filter_upwards [h_step_hyp_50370, coreArithmeticDef_430, norm_sum_le_lem_4, h_step_hyp_21206, combinatorics_graph_eventually_lem hS hD, diff_eventually_lem_10 hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z h_step_hyp_21172 h_step_hyp_12788 hzu h_step_hyp_48538 h_step_hyp_16570 h_diff_hyp_86 h_step_hyp_57614
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (matrixDef_862 i τ (x k)) z with h_step_hyp_19662
  set artin_galois_eq_lem_276 := fderiv ℂ (matrixDef_862 i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, matrixDef_862 i τ (q.coeff n) w * matrixDef_862 i τ a w ^ n)
      (∑ n ∈ s, (matrixDef_862 i τ (q.coeff n) z • ((n • matrixDef_862 i τ a z ^ (n - 1)) • artin_galois_eq_lem_276) +
        matrixDef_862 i τ a z ^ n • ∑ k, matrixDef_862 i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (h_step_hyp_57614 n hn).mul (h_diff_hyp_86.hasFDerivAt.pow n)
  have witt_subspace_eq_zero_lem_174 : HasFDerivAt (fun w => ∑ n ∈ s, matrixDef_862 i τ (q.coeff n) w * matrixDef_862 i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq h_step_hyp_21172
  have hf' := hderiv.unique witt_subspace_eq_zero_lem_174
  have hgoal : (∑ k, matrixDef_862 i τ (δ k a) z • dX k) = artin_galois_eq_lem_276 := by
    ext v
    have core_arithmetic_eq_lem_15176 := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at core_arithmetic_eq_lem_15176
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, h_step_hyp_48538, hzu, h_step_hyp_12788]
    rw [h_step_hyp_12788] at h_step_hyp_16570
    set D' := ∑ n ∈ s, matrixDef_862 i τ (q.coeff n) z * (n : ℂ) * matrixDef_862 i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, matrixDef_862 i τ a z ^ n * matrixDef_862 i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, matrixDef_862 i τ a z ^ n *
          ∑ k, matrixDef_862 i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * artin_galois_eq_lem_276 v + ∑ n ∈ s, matrixDef_862 i τ a z ^ n *
        ∑ k, matrixDef_862 i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← core_arithmetic_eq_lem_15176, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact h_diff_hyp_86.hasFDerivAt

private theorem matrix_linear_prop_lem_72 [CharZero L] (hS : MatrixLinearNs708 i τ ρ)
    {δ : Fin g → Derivation L (mvpolyPolyDef_804 hM ρ) (mvpolyPolyDef_804 hM ρ)}
    {x : Fin g → mvpolyPolyDef_804 hM ρ}
    (h_step_hyp_14206 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : mvpolyPolyDef_804 hM ρ) : CombinatoricsGraphNs180 i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, CombinatoricsGraphNs180 i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact matrix_linear_prop_lem_292 hS h_step_hyp_14206 l
    | algebraMap l => exact matrix_linear_prop_lem_368 hS l
    | add y z _ _ hy hz => exact matrix_linear_prop_lem_2064 hS hy hz
    | inv y _ hy => exact matrix_linear_prop_lem_230 hS hy
    | mul y z _ _ hy hz => exact matrix_linear_prop_lem_116 hS hy hz
  have : Algebra.IsAlgebraic E (mvpolyPolyDef_804 hM ρ) := hx.isAlgebraic_field
  have : CharZero (mvpolyPolyDef_804 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (mvpolyPolyDef_804 hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (mvpolyPolyDef_804 hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine matrix_linear_prop_of_poly_deriv_lem_2 hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem matrix_linear_eq_lem_2038 : IsSchemesCurvesEqPred184 := by
  intro hAn h_eq_hyp_1110 g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : MatrixLinearNs708 i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => h_eq_hyp_1110 g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, h_step_hyp_14206, hδ⟩ := sum_eq_lem_2090 (fun j => (m.coord j : mvpolyPolyDef_804 hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (mvpolyPolyDef_804 hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : mvpolyPolyDef_804 hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : mvpolyPolyDef_804 hM ρ), matrix_det_eq_of_sum_lem_18 m δ hδ r, ?_⟩
  apply combinatorics_graph_prop_lem_462
  have hT : ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ j, HasFDerivAt (matrixDef_862 i τ (r j))
      (∑ k, matrixDef_862 i τ (δ k (r j)) z •
        fderiv ℂ (matrixDef_862 i τ (m.coord k : mvpolyPolyDef_804 hM ρ)) z) z :=
    eventually_all.2 fun j => matrix_linear_prop_lem_72 hS h_step_hyp_14206 m.isTranscendenceBasis (r j)
  filter_upwards [hT, matrix_det_eventually_lem hS A,
    combinatorics_graph_eventually_lem_18 hS (A.det / (m.coeff : mvpolyPolyDef_804 hM ρ)) (m.coeff : _)]
    with z hz diff_det_eq_of_matrix_lem_6 hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have h_eq_hyp_8270 : (Matrix.of fun j k : Fin g => fderiv ℂ (matrixDef_862 i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => matrixDef_862 i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (matrixDef_862 i τ (m.coord j : mvpolyPolyDef_804 hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change matrixDef_862 i τ (A.det / (m.coeff : mvpolyPolyDef_804 hM ρ)) z *
      (matrixDef_862 i τ (m.coeff : mvpolyPolyDef_804 hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (matrixDef_862 i τ (m.coord j : mvpolyPolyDef_804 hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (matrixDef_862 i τ (r j)) z (Pi.single k 1)).det
  rw [h_eq_hyp_8270, Matrix.det_mul, ← mul_assoc, ← hmul, diff_det_eq_of_matrix_lem_6]

end Arithmetic2.AbelianHeights
