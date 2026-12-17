import Proofs.General.AuxLemmas941

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459

section Lemmas

variable {n : ℕ}

private lemma le_of_complex_lem_66 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_eq_of_complex_lem {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    aux_sym_1914 (fun i => d * v i) = ‖d‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, norm_mul, mul_pow, Finset.mul_sum]

private lemma complex_deriv_of_mvpoly_lem_6 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : AuxStruct22 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (AuxStruct22 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma mvpoly_poly_eq_lem_10 (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * aux_sym_4501 (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have aux_sym_8282 : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * aux_sym_4501 (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [aux_sym_4501, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [aux_sym_4501]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [aux_sym_4501, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, aux_sym_8282 z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v aux_sym_6589 => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, aux_sym_6589, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma indicator_of_complex_deriv_lem {X : Type} [TopologicalSpace X] [Nonempty X] (Z : aux_sym_280 n)
    (e : X → AuxStruct22 n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.aux_sym_8060) {Ω : Set X}
    (h_step_54887 : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.complexDerivDef_10 fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', h_step_20101⟩
  set σ : AuxStruct22 n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have h_step_3656 : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ h_step_20101 ζ hζ)
  have h_step_34771 : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => h_step_3656 ζ hζ)
  intro ζ hζ
  by_cases h_step_11112 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := h_step_34771.isOpen_inter_preimage hU' h_step_54887.isOpen
    have hd := hH _ σ hO (h_step_34771.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [h_step_3656 ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, h_step_11112⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_step_11112⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := h_step_34771.isOpen_inter_preimage hU' h_step_54887.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_step_11112⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma eq_of_mvpoly_poly_lem_37 (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (A * B) = auxDef_7241 ξ t A * auxDef_7241 ξ t B := by
  simp only [auxDef_7241, Polynomial.eval₂_mul]

private lemma poly_aeval_eq_of_mvpoly_lem_7 (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    auxDef_7241 ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [auxDef_7241, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma eq_zero_of_subalgebra_lem {R : Subalgebra k K} (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  unfold aux_sym_7939.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma aux_eq_lem_2131 {R : Subalgebra k K} (φ : aux_sym_7939 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold aux_sym_7939.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma eq_of_subalgebra_lem_8 {R : Subalgebra k K} (φ : aux_sym_7939 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, aux_eq_lem_2131 φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem aux_lem_1630 : auxDef_13249 := by
  intro aux_sym_1741 aux_sym_7218 points k K _ _ _ _ n ξ t Δ Z aux_sym_5944 Ω h_step_54887 h aux_sym_3024 aux_sym_8036
  obtain ⟨h_step_13798, hrange, hΔ, aux_sym_1515, aux_sym_398⟩ := points k K n ξ t Δ Z aux_sym_5944
  obtain ⟨φ₀, h_step_19711, hφ₀⟩ := aux_sym_8036
  have : Nonempty (aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) := ⟨φ₀⟩
  set e : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) → AuxStruct22 n × ℂ := fun φ => (φ.aux_sym_317 ξ, φ.val t) with h_step_49467
  have hinj : Function.Injective e := h_step_13798.injective
  have hdisc : Z.aux_sym_8326 = MvPolynomial.map (algebraMap k ℂ) Δ := aux_sym_5944.1
  have h_step_31441 : ∀ φ, e φ ∈ Z.aux_sym_8060 := fun φ => hrange ▸ mem_range_self φ
  have h_step_10667 : ∀ φ, MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ≠ 0 := fun φ => (h_step_31441 φ).2
  have h_step_47674 : MvPolynomial.aeval ξ Δ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := by
    simpa [poly_aeval_eq_of_mvpoly_lem_7] using (aux_sym_1515 (Polynomial.C Δ)).1
  have hδ : ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.aux_sym_8326 := by
    intro φ
    have h1 := (aux_sym_1515 (Polynomial.C Δ)).2 φ
    rw [poly_aeval_eq_of_mvpoly_lem_7] at h1
    rw [h1, hdisc]
    simp [aux_sym_636, aux_sym_4501, e]
  obtain ⟨e₀, he₀⟩ := aux_sym_1741 n Z
  obtain ⟨h_step_52819, a, C, hC⟩ := aux_sym_3024
  set H₀ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ a * h φ with h_step_265
  set H : AuxStruct22 n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have h_step_29811 : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have h_step_24202 : Z.complexDerivDef_10 H := by
    refine indicator_of_complex_deriv_lem Z e h_step_13798 hrange h_step_54887 H₀ fun O σ hO hσ h_step_11270 => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      h_step_52819 O σ ⟨hO, hσ, fun ζ hζ => ⟨(h_step_11270 ζ hζ).1, (h_step_11270 ζ hζ).2⟩⟩
    refine (((complex_deriv_of_mvpoly_lem_6 Z.aux_sym_8326).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (h_step_11270 ζ hζ).2]
    rfl
  have h_step_24091 : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.aux_sym_8060, ‖H p‖ ≤ B * (1 + aux_sym_1914 p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + aux_sym_1914 (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := le_of_complex_lem_66 (e φ).1
      positivity
    rw [h_step_29811]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H h_step_24202 h_step_24091
  obtain ⟨N, c, F, hc, h_step_2522⟩ := mvpoly_poly_eq_lem_10 k S
  have hsum : ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ), ∑ i, c i * φ.val (auxDef_7241 ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (h_step_31441 φ)
    rw [h_step_29811] at h1
    rw [← h1, h_step_2522]
    simp only [aux_sym_636, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(aux_sym_1515 (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, auxDef_7241 ξ t (F i) ≠ 0 := by
    by_contra! aux_sym_3246
    have h1 := hsum φ₀
    have h_step_20273 : φ₀ ∈ Ω := h_step_19711
    rw [Set.indicator_of_mem h_step_20273, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.aux_sym_8326 ^ a * h φ₀ from rfl] at h1
    simp only [aux_sym_3246, eq_zero_of_subalgebra_lem, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_step_10667 φ₀)) (mul_ne_zero (pow_ne_zero _ (h_step_10667 φ₀)) hφ₀) h1.symm
  refine ⟨auxDef_7241 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨aux_sym_5784, h_step_54115⟩, hG⟩ := ((aux_sym_398 s hs).and (eventually_all.2 fun j => aux_sym_398 (g j) (hg j))).exists
  choose G hG using hG
  have h_step_28090 : ∀ i, auxDef_7241 ξ t (F i * aux_sym_5784) = auxDef_7241 ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [eq_of_mvpoly_poly_lem_37, h_step_54115]
  have h_step_6200 : ∀ j, auxDef_7241 ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [eq_of_mvpoly_poly_lem_37, poly_aeval_eq_of_mvpoly_lem_7, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.aux_sym_8060, ‖∑ i, c i * aux_sym_636 (aux_sym_4501 (F i * aux_sym_5784)) p‖ ^ 2 ≤
      max B 0 * aux_sym_1914 fun j => aux_sym_636 (aux_sym_4501 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * aux_sym_636 (aux_sym_4501 (F i * aux_sym_5784)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (aux_sym_1515 (F i * aux_sym_5784)).2 φ, h_step_28090, aux_eq_lem_2131 φ (aux_sym_1515 (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h_step_47674 m) hs),
        eq_of_subalgebra_lem_8 φ h_step_47674 hs, hδ, mul_assoc]
    have hR : (fun j => aux_sym_636 (aux_sym_4501 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (aux_sym_1515 _).2 φ, h_step_6200, eq_of_subalgebra_lem_8 φ h_step_47674 (hg j), hδ]
    rw [hL, hR, norm_eq_of_complex_lem]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.aux_sym_8326 ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * aux_sym_1914 (φ.aux_sym_317 g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_complex_lem_66 _))) hpos
        _ = _ := by rw [show aux_sym_1914 (φ.aux_sym_317 g) = aux_sym_1914 fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (le_of_complex_lem_66 _))
  have hD := aux_sym_7218 k K ι (Fin N) n ξ t Δ Z c (fun i => F i * aux_sym_5784)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) aux_sym_5944 hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [h_step_28090, h_step_6200] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : auxDef_7241 ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      auxDef_7241 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end aux_sym_5167.aux_sym_7962.aux_sym_279
