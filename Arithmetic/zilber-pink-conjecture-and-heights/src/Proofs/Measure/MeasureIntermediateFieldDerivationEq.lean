module
public import Proofs.Measure.MeasureIntermediateFieldMvpoly2
public import Proofs.IntermediateField.IntermediateFieldKaehler
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyEq2
public import Proofs.Kaehler.KaehlerLinearMapAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology MeasureIntermediateFieldNs3

private theorem det_sum_eq_of_matrix_lem_6 {R M N : Type*} [CommRing R] [AddCommGroup M]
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

private theorem kaehler_submodule_eq_lem_3 {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact aux_lem_10977 aux_lem_1769 aux_lem_26021 L K g x
    ⟨hx, inferInstance⟩

private theorem derivation_sum_lem {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, aux_sym_2720⟩ := kaehler_submodule_eq_lem_3 x hx
  let b := Module.Basis.mk hli aux_sym_2720.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem matrix_det_of_kaehler_lem_2 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : AuxNs1953 L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.kaehlerAlgHomCoeffDef L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have aux_sym_10077 : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [aux_sym_10077, det_sum_eq_of_matrix_lem_6, AuxNs1953.kaehlerAlgHomCoeffDef, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
  {hM : 0 < M}

private def AuxNs1308 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ))
    (x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : Prop :=
  ∀ᶠ z in measureComplexFilterDef g, HasFDerivAt (matrixRingHomComplexDef_15 i τ a)
    (∑ k, matrixRingHomComplexDef_15 i τ (δ k a) z • fderiv ℂ (matrixRingHomComplexDef_15 i τ (x k)) z) z

private theorem of_derivation_lem_30 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (h_step_12524 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : AuxNs1308 i τ δ x (x l) := by
  filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS (1 : L),
    alg_hom_eventually_eq_lem_4 (hM := hM) hS (0 : L), complex_deriv_lem_160 hS (x l)]
    with z aux_sym_10234 h_step_18726 hd
  simp only [map_one, map_zero] at aux_sym_10234 h_step_18726
  have h_step_12338 : ∀ k, matrixRingHomComplexDef_15 i τ (δ k (x l)) z • fderiv ℂ (matrixRingHomComplexDef_15 i τ (x k)) z =
      if l = k then fderiv ℂ (matrixRingHomComplexDef_15 i τ (x k)) z else 0 := by
    intro k
    rw [h_step_12524 k l]
    split_ifs <;> simp [aux_sym_10234, h_step_18726]
  simp_rw [h_step_12338]
  simpa using hd.hasFDerivAt

private theorem alg_hom_of_derivation_lem_2 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ} (l : L) :
    AuxNs1308 i τ δ x (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) l) := by
  filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS (0 : L),
    eventually_nhds_of_complex_lem_8 (alg_hom_eventually_eq_lem_4 (hM := hM) hS l)] with z h_step_18726 hn
  simp only [map_zero] at h_step_18726
  simp only [Derivation.map_algebraMap, h_step_18726, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem of_derivation_lem_240 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ} {a b : intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (ha : AuxNs1308 i τ δ x a) (hb : AuxNs1308 i τ δ x b) : AuxNs1308 i τ δ x (a + b) := by
  filter_upwards [ha, hb, eventually_nhds_of_complex_lem_8 (eventually_eq_lem_6 hS a b),
    Filter.eventually_all.2 fun k => eventually_eq_lem_6 hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem of_derivation_lem_9 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ} {a b : intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (ha : AuxNs1308 i τ δ x a) (hb : AuxNs1308 i τ δ x b) : AuxNs1308 i τ δ x (a * b) := by
  have hk : ∀ᶠ z in measureComplexFilterDef g, ∀ k, matrixRingHomComplexDef_15 i τ (δ k (a * b)) z =
      matrixRingHomComplexDef_15 i τ a z * matrixRingHomComplexDef_15 i τ (δ k b) z + matrixRingHomComplexDef_15 i τ b z * matrixRingHomComplexDef_15 i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [eventually_eq_lem_6 hS (a * δ k b) (b * δ k a), eventually_eq_lem_32 hS a (δ k b),
      eventually_eq_lem_32 hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, eventually_nhds_of_complex_lem_8 (eventually_eq_lem_32 hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem of_derivation_lem_18 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ} {a : intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (ha : AuxNs1308 i τ δ x a) : AuxNs1308 i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := alg_hom_of_derivation_lem_2 (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in measureComplexFilterDef g, ∀ k, matrixRingHomComplexDef_15 i τ (δ k a⁻¹) z =
      -((matrixRingHomComplexDef_15 i τ a z)⁻¹ ^ 2 * matrixRingHomComplexDef_15 i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [eventually_eq_lem_20 hS (a⁻¹ ^ 2 * δ k a), eventually_eq_lem_32 hS (a⁻¹ ^ 2) (δ k a),
      eventually_eq_lem_8 hS a⁻¹ 2, eventually_eq_lem_27 hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, eventually_ne_zero_lem_2 hS ha0, eventually_nhds_of_complex_lem_8 (eventually_eq_lem_27 hS a), hk]
    with z hza aux_sym_8036 hn hk
  have h := ((hasFDerivAt_inv aux_sym_8036).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem of_derivation_poly_lem_5 (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ} {a : intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (q : Polynomial (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (hq : ∀ n, AuxNs1308 i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : AuxNs1308 i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have aux_sym_398 : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have aux_sym_2511 : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * a ^ (n - 1) with h_step_7547
  have hD : D ≠ 0 := by rwa [aux_sym_2511] at h1
  set u : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with h_step_37092
  have h_step_48822 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [aux_sym_398, map_sum, map_zero] at h
    have h_step_12338 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h_step_12338, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [h_step_37092]
    linear_combination h
  have e1 : ∀ᶠ w in measureComplexFilterDef g,
      (∑ n ∈ s, matrixRingHomComplexDef_15 i τ (q.coeff n) w * matrixRingHomComplexDef_15 i τ a w ^ n) = 0 := by
    filter_upwards [alg_hom_eventually_eq_lem_4 (hM := hM) hS 0, eventually_sum_eq_of_finset_lem_4 hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_32 hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_8 hS a n] with w hw0 h_step_17794 h_step_51378 h_step_34929
    simp only [map_zero] at hw0
    rw [← h0, aux_sym_398, h_step_17794] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [h_step_51378 n hn, h_step_34929 n hn]
  have h_step_44587 := eventually_nhds_of_complex_lem_8 e1
  have aux_sym_1682 : ∀ᶠ w in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ D w =
      ∑ n ∈ s, matrixRingHomComplexDef_15 i τ (q.coeff n) w * (n : ℂ) * matrixRingHomComplexDef_15 i τ a w ^ (n - 1) := by
    filter_upwards [eventually_sum_eq_of_finset_lem_4 hS s (fun n => q.coeff n * (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_32 hS (q.coeff n * (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_32 hS (q.coeff n) (n : intermediateFieldMvpolyAlgHomDef_5 hM ρ),
      (eventually_all_finset s).2 fun n _ => alg_hom_eventually_eq_lem_4 (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_8 hS a (n - 1)] with w hsum hm1 aux_sym_3668 hc hp
    rw [h_step_7547, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, aux_sym_3668 n hn, hn', hp n hn]
  have aux_sym_538 : ∀ᶠ w in measureComplexFilterDef g, ∀ k, matrixRingHomComplexDef_15 i τ (u k) w =
      ∑ n ∈ s, matrixRingHomComplexDef_15 i τ a w ^ n * matrixRingHomComplexDef_15 i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [eventually_sum_eq_of_finset_lem_4 hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_32 hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eventually_eq_lem_8 hS a n] with w hsum hm hp
    rw [h_step_37092]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have h_step_18751 : ∀ᶠ w in measureComplexFilterDef g, ∀ k,
      matrixRingHomComplexDef_15 i τ (δ k a) w = -matrixRingHomComplexDef_15 i τ (u k) w * (matrixRingHomComplexDef_15 i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [eventually_eq_lem_32 hS (-u k) D⁻¹, eventually_eq_lem_20 hS (u k), eventually_eq_lem_27 hS D]
      with w hm hn hi
    rw [h_step_48822 k, hm, hn, hi]
  filter_upwards [h_step_44587, aux_sym_1682, aux_sym_538, h_step_18751, eventually_ne_zero_lem_2 hS hD, complex_deriv_lem_160 hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z h_step_18726 h_step_11302 hzu h_step_42960 h_step_14590 h_step_43703 h_step_50983
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (matrixRingHomComplexDef_15 i τ (x k)) z with h_step_17414
  set aux_sym_572 := fderiv ℂ (matrixRingHomComplexDef_15 i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, matrixRingHomComplexDef_15 i τ (q.coeff n) w * matrixRingHomComplexDef_15 i τ a w ^ n)
      (∑ n ∈ s, (matrixRingHomComplexDef_15 i τ (q.coeff n) z • ((n • matrixRingHomComplexDef_15 i τ a z ^ (n - 1)) • aux_sym_572) +
        matrixRingHomComplexDef_15 i τ a z ^ n • ∑ k, matrixRingHomComplexDef_15 i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (h_step_50983 n hn).mul (h_step_43703.hasFDerivAt.pow n)
  have aux_sym_6647 : HasFDerivAt (fun w => ∑ n ∈ s, matrixRingHomComplexDef_15 i τ (q.coeff n) w * matrixRingHomComplexDef_15 i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq h_step_18726
  have hf' := hderiv.unique aux_sym_6647
  have hgoal : (∑ k, matrixRingHomComplexDef_15 i τ (δ k a) z • dX k) = aux_sym_572 := by
    ext v
    have aux_sym_6589 := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at aux_sym_6589
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, h_step_42960, hzu, h_step_11302]
    rw [h_step_11302] at h_step_14590
    set D' := ∑ n ∈ s, matrixRingHomComplexDef_15 i τ (q.coeff n) z * (n : ℂ) * matrixRingHomComplexDef_15 i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, matrixRingHomComplexDef_15 i τ a z ^ n * matrixRingHomComplexDef_15 i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, matrixRingHomComplexDef_15 i τ a z ^ n *
          ∑ k, matrixRingHomComplexDef_15 i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * aux_sym_572 v + ∑ n ∈ s, matrixRingHomComplexDef_15 i τ a z ^ n *
        ∑ k, matrixRingHomComplexDef_15 i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← aux_sym_6589, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact h_step_43703.hasFDerivAt

private theorem of_derivation_lem_4 [CharZero L] (hS : AuxNs1802 i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ)}
    {x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ}
    (h_step_12524 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : AuxNs1308 i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, AuxNs1308 i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact of_derivation_lem_30 hS h_step_12524 l
    | algebraMap l => exact alg_hom_of_derivation_lem_2 hS l
    | add y z _ _ hy hz => exact of_derivation_lem_240 hS hy hz
    | inv y _ hy => exact of_derivation_lem_18 hS hy
    | mul y z _ _ hy hz => exact of_derivation_lem_9 hS hy hz
  have : Algebra.IsAlgebraic E (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := hx.isAlgebraic_field
  have : CharZero (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine of_derivation_poly_lem_5 hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem aux_lem_4865 : auxDef_6328 := by
  intro hAn h_step_6393 g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : AuxNs1802 i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => h_step_6393 g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, h_step_12524, hδ⟩ := derivation_sum_lem (fun j => (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ), matrix_det_of_kaehler_lem_2 m δ hδ r, ?_⟩
  apply of_complex_eventually_lem_4
  have hT : ∀ᶠ z in measureComplexFilterDef g, ∀ j, HasFDerivAt (matrixRingHomComplexDef_15 i τ (r j))
      (∑ k, matrixRingHomComplexDef_15 i τ (δ k (r j)) z •
        fderiv ℂ (matrixRingHomComplexDef_15 i τ (m.coord k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) z) z :=
    eventually_all.2 fun j => of_derivation_lem_4 hS h_step_12524 m.isTranscendenceBasis (r j)
  filter_upwards [hT, matrix_det_eq_lem_49 hS A,
    eventually_eq_lem_32 hS (A.det / (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (m.coeff : _)]
    with z hz aux_sym_6395 hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have h_step_47478 : (Matrix.of fun j k : Fin g => fderiv ℂ (matrixRingHomComplexDef_15 i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => matrixRingHomComplexDef_15 i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (matrixRingHomComplexDef_15 i τ (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change matrixRingHomComplexDef_15 i τ (A.det / (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) z *
      (matrixRingHomComplexDef_15 i τ (m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (matrixRingHomComplexDef_15 i τ (m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (matrixRingHomComplexDef_15 i τ (r j)) z (Pi.single k 1)).det
  rw [h_step_47478, Matrix.det_mul, ← mul_assoc, ← hmul, aux_sym_6395]

end aux_sym_5167.aux_sym_6953
