import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.DerivationMvpolyNs40

open Filter Polynomial Set Topology

noncomputable section

theorem aux_eq_lem_11010 {β : Type} (g : aux_sym_348 β) : ∃ f : ℕ → β, (f : aux_sym_348 β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem eventually_iff_lem_10 {β : Type} [Zero β] (f : ℕ → β) :
    (f : aux_sym_348 β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : aux_sym_348 β) = ((0 : ℕ → β) : aux_sym_348 β) ↔ _
  exact Filter.Germ.coe_eq

theorem eq_of_ring_hom_lem_97 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    ringHomFilterDef f (g : aux_sym_348 A) = ((fun m => f (g m) : ℕ → B) : aux_sym_348 B) := rfl

theorem aux_lem_24977 : aux_sym_2662.Z.ringHomDef_160 := aux_sym_2662.Z.aux_lem_22249

theorem aux_lem_3806 : aux_sym_2662.Z.aux_sym_6878 := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p h_step_16576 hirr => ?_
  have aux_sym_6653 : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : aux_sym_348 C => aux_eq_lem_11010 g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have h_step_32603 : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast aux_sym_6653.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (h_step_32603 m)
  have h_step_55675 : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) h_step_55675
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : aux_sym_348 C), ?_⟩
  conv_lhs => rw [h_step_16576.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem aux_lem_27989 : aux_sym_2662.Z.derivationAlgHomFilterDef := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := aux_eq_lem_11010 f
  classical
  have aux_sym_398 : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : aux_sym_348 F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (eventually_iff_lem_10 _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : aux_sym_348 C), ?_⟩
  rw [eq_of_ring_hom_lem_97]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [aux_sym_398] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem aux_lem_22412 : aux_sym_2662.Z.derivationAlgHomFilterDef_2 := by
  intro C F _ _ _ D
  letI : Algebra (aux_sym_348 C) (aux_sym_348 F) := (ringHomFilterDef (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem mvpoly_sum_iff_of_finset_lem {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem mvpoly_eval_lem_11 {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (ringHomFilterDef (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : aux_sym_348 F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : aux_sym_348 C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have h_step_55675 : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [h_step_55675]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, eq_of_ring_hom_lem_97]

theorem aux_lem_4054 : aux_sym_2662.Z.mvpolyAlgHomEventuallyDef := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, mvpoly_sum_iff_of_finset_lem]
    simp only [eventually_iff_lem_10]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, mvpoly_sum_iff_of_finset_lem]
  · rw [mvpoly_eval_lem_11, eventually_iff_lem_10]

theorem aux_lem_19170 : aux_sym_2662.Z.eventuallyDef_14 := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem complex_iff_lem_32 {f : auxDef_1609 → ℂ} :
    f ∈ aux_sym_10665 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : auxDef_1609, f t = F t := Iff.rfl

def aux_sym_8482 : auxDef_1609 := ⟨1 / 2, by norm_num, by norm_num⟩

theorem complex_iff_lem_74 (f : aux_sym_10665) : f ≠ 0 ↔ ∃ t : auxDef_1609, (f : auxDef_1609 → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem eventually_nhds_ne_zero_of_complex_lem_5 {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, h_step_14620⟩ := h
    exact h_step_14620 (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem ne_zero_of_complex_lem_54 {f : aux_sym_10665} (hf : f ≠ 0) {F : ℝ → ℂ} (h_step_20863 : ∀ t : auxDef_1609, (f : auxDef_1609 → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (complex_iff_lem_74 f).1 hf
  exact ⟨t, t.2, by rwa [← h_step_20863]⟩

theorem aux_lem_11662 : aux_sym_2662.Z.auxDef_8390 := by
  letI : Nontrivial aux_sym_10665 := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : aux_sym_10665 => (f : auxDef_1609 → ℂ) aux_sym_8482) h
      simp at this⟩⟩
  letI : NoZeroDivisors aux_sym_10665 := ⟨fun {f g} hfg => by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 f.2
      obtain ⟨G, hG, h_step_47354⟩ := complex_iff_lem_32.1 g.2
      have e1 := eventually_nhds_ne_zero_of_complex_lem_5 hF (ne_zero_of_complex_lem_54 aux_sym_8036.1 h_step_20863) aux_sym_8482.2
      have e2 := eventually_nhds_ne_zero_of_complex_lem_5 hG (ne_zero_of_complex_lem_54 aux_sym_8036.2 h_step_47354) aux_sym_8482.2
      have aux_sym_7858 : ∀ᶠ z in 𝓝[≠] (aux_sym_8482 : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds aux_sym_8482.2)
      obtain ⟨z, aux_sym_10234, hz2, hz3⟩ := (e1.and (e2.and aux_sym_7858)).exists
      have := congrArg (fun h : aux_sym_10665 => (h : auxDef_1609 → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, h_step_20863, h_step_47354, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [aux_sym_10234 h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem aux_lem_10989 : aux_sym_2662.Z.aux_sym_9337 := by
  intro f hf aux_sym_8036
  obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext fun t => by rw [h_step_20863]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have aux_sym_5944 : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (eventually_nhds_ne_zero_of_complex_lem_5 hF hF' hx.1).mono fun z hz h_step_1294 => hz h_step_1294.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← h_step_20863]; exact ht⟩

theorem aux_lem_15334 : aux_sym_2662.Z.complexDef_37 := by
  haveI : IsDomain aux_sym_10665 := aux_lem_11662
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ aux_sym_10665).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have aux_sym_8343 : f = algebraMap ℂ aux_sym_10665 a := sub_eq_zero.1 ha
    apply hst
    rw [aux_sym_8343]
    simp

section aux_sym_907

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def derivationAlgHomDef_2 (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem alg_hom_ne_zero_lem_48 {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem eq_of_derivation_alg_hom_lem (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    derivationAlgHomDef_2 K d a b = derivationAlgHomDef_2 K d a' b' := by
  have hB := alg_hom_ne_zero_lem_48 (K := K) hb
  have hB' := alg_hom_ne_zero_lem_48 (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold derivationAlgHomDef_2
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def derivationLocalizationDef (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  derivationAlgHomDef_2 K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem eq_of_derivation_alg_hom_lem_20 (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : derivationLocalizationDef K d u = derivationAlgHomDef_2 K d a b :=
  eq_of_derivation_alg_hom_lem d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem derivation_alg_hom_ne_zero_lem (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = derivationAlgHomDef_2 K d a b := by
  refine ⟨{ toFun := derivationLocalizationDef K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => eq_of_derivation_alg_hom_lem_20 d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, aux_sym_6589⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := alg_hom_ne_zero_lem_48 (K := K) hb
    have hB' := alg_hom_ne_zero_lem_48 (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← aux_sym_6589]; ring
    show derivationLocalizationDef K d (u + v) = derivationLocalizationDef K d u + derivationLocalizationDef K d v
    rw [eq_of_derivation_alg_hom_lem_20 d (mul_ne_zero hb hb') huv, eq_of_derivation_alg_hom_lem_20 d hb hu, eq_of_derivation_alg_hom_lem_20 d hb' aux_sym_6589]
    unfold derivationAlgHomDef_2
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := alg_hom_ne_zero_lem_48 (K := K) hb
    have h_step_36076 : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show derivationLocalizationDef K d (r • u) = (RingHom.id R r) • derivationLocalizationDef K d u
    rw [eq_of_derivation_alg_hom_lem_20 d hb h_step_36076, eq_of_derivation_alg_hom_lem_20 d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold derivationAlgHomDef_2
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show derivationLocalizationDef K d 1 = 0
    rw [eq_of_derivation_alg_hom_lem_20 d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [derivationAlgHomDef_2]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, aux_sym_6589⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := alg_hom_ne_zero_lem_48 (K := K) hb
    have hB' := alg_hom_ne_zero_lem_48 (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← aux_sym_6589]; ring
    show derivationLocalizationDef K d (u * v) = u • derivationLocalizationDef K d v + v • derivationLocalizationDef K d u
    rw [eq_of_derivation_alg_hom_lem_20 d (mul_ne_zero hb hb') huv, eq_of_derivation_alg_hom_lem_20 d hb hu, eq_of_derivation_alg_hom_lem_20 d hb' aux_sym_6589,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' aux_sym_6589]
    unfold derivationAlgHomDef_2
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show derivationLocalizationDef K d _ = _
    rw [eq_of_derivation_alg_hom_lem_20 d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [derivationAlgHomDef_2]

end aux_sym_907

theorem nhds_of_complex_lem_14 {f : auxDef_1609 → ℂ} {F : ℝ → ℂ} (h_step_20863 : ∀ t : auxDef_1609, f t = F t) (t : auxDef_1609) :
    complexDef_51 f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [complexDef_51, dif_pos hx]
  exact h_step_20863 ⟨x, hx⟩

theorem deriv_eq_of_complex_lem_10 {f : auxDef_1609 → ℂ} {F : ℝ → ℂ} (h_step_20863 : ∀ t : auxDef_1609, f t = F t) (t : auxDef_1609) :
    aux_decl_179 f t = deriv F t := (nhds_of_complex_lem_14 h_step_20863 t).deriv_eq

theorem mem_of_complex_lem_26 {f : auxDef_1609 → ℂ} (hf : f ∈ aux_sym_10665) : aux_decl_179 f ∈ aux_sym_10665 := by
  obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 hf
  exact complex_iff_lem_32.2 ⟨deriv F, hF.deriv, deriv_eq_of_complex_lem_10 h_step_20863⟩

def aux_decl_316 : Derivation ℂ aux_sym_10665 aux_sym_10665 where
  toFun f := ⟨aux_decl_179 f, mem_of_complex_lem_26 f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 f.2
    obtain ⟨G, hG, h_step_47354⟩ := complex_iff_lem_32.1 g.2
    have hfg : ∀ t : auxDef_1609, ((f + g : aux_sym_10665) : auxDef_1609 → ℂ) t = (F + G) t := fun t => by simp [h_step_20863, h_step_47354]
    apply Subtype.ext
    funext t
    show aux_decl_179 ((f + g : aux_sym_10665) : auxDef_1609 → ℂ) t = aux_decl_179 f t + aux_decl_179 g t
    rw [deriv_eq_of_complex_lem_10 hfg, deriv_eq_of_complex_lem_10 h_step_20863, deriv_eq_of_complex_lem_10 h_step_47354,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 f.2
    have hcf : ∀ t : auxDef_1609, ((c • f : aux_sym_10665) : auxDef_1609 → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [h_step_20863]
    apply Subtype.ext
    funext t
    show aux_decl_179 ((c • f : aux_sym_10665) : auxDef_1609 → ℂ) t = c * aux_decl_179 f t
    rw [deriv_eq_of_complex_lem_10 (F := fun x => c * F x) hcf, deriv_eq_of_complex_lem_10 h_step_20863, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : auxDef_1609, ((1 : aux_sym_10665) : auxDef_1609 → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show aux_decl_179 ((1 : aux_sym_10665) : auxDef_1609 → ℂ) t = 0
    rw [deriv_eq_of_complex_lem_10 (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, h_step_20863⟩ := complex_iff_lem_32.1 f.2
    obtain ⟨G, hG, h_step_47354⟩ := complex_iff_lem_32.1 g.2
    have hfg : ∀ t : auxDef_1609, ((f * g : aux_sym_10665) : auxDef_1609 → ℂ) t = (F * G) t := fun t => by simp [h_step_20863, h_step_47354]
    apply Subtype.ext
    funext t
    show aux_decl_179 ((f * g : aux_sym_10665) : auxDef_1609 → ℂ) t = (f : auxDef_1609 → ℂ) t * aux_decl_179 g t + (g : auxDef_1609 → ℂ) t * aux_decl_179 f t
    rw [deriv_eq_of_complex_lem_10 hfg, deriv_eq_of_complex_lem_10 h_step_20863, deriv_eq_of_complex_lem_10 h_step_47354,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, h_step_20863, h_step_47354]
    ring

theorem complex_eq_lem_586 (f : aux_sym_10665) : ((aux_decl_316 f : aux_sym_10665) : auxDef_1609 → ℂ) = aux_decl_179 f := rfl

theorem aux_eq_lem_13602 {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (h_step_41509 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, aux_sym_9449, h_step_56035⟩ := h_step_41509
  have aux_sym_398 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds aux_sym_9449).and ((hG t0 aux_sym_9449).continuousAt.eventually_ne h_step_56035)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo aux_sym_9449 hz ht
  simpa [sub_eq_zero] using this

theorem aux_lem_30240 : aux_sym_2662.Z.derivationLocalizationAlgHomDef_3 := by
  intro inst
  obtain ⟨D, hD1, aux_sym_8433⟩ := derivation_alg_hom_ne_zero_lem (R := ℂ) (A := aux_sym_10665) (K := FractionRing aux_sym_10665) aux_decl_316
  refine ⟨D, fun f => ⟨aux_decl_316 f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors aux_sym_10665) u
  have hb : (b : aux_sym_10665) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := alg_hom_ne_zero_lem_48 (K := FractionRing aux_sym_10665) hb
  rw [aux_sym_8433 u a b hb hab] at hu
  have hw : aux_decl_316 a * (b : aux_sym_10665) = a * aux_decl_316 b := by
    unfold derivationAlgHomDef_2 at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', h_step_43564⟩ := complex_iff_lem_32.1 a.2
  obtain ⟨B', hB', h_step_12549⟩ := complex_iff_lem_32.1 (b : aux_sym_10665).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : aux_sym_10665 => (g : auxDef_1609 → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, complex_eq_lem_586] at this
    rwa [deriv_eq_of_complex_lem_10 h_step_43564, deriv_eq_of_complex_lem_10 h_step_12549, h_step_43564, h_step_12549] at this
  obtain ⟨c, hc⟩ := aux_eq_lem_13602 hA' hB' (ne_zero_of_complex_lem_54 hb h_step_12549) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ aux_sym_10665 c * (b : aux_sym_10665) := by
    apply Subtype.ext
    funext t
    simp [h_step_43564, h_step_12549, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end aux_sym_2662.Z.DerivationMvpolyNs40
