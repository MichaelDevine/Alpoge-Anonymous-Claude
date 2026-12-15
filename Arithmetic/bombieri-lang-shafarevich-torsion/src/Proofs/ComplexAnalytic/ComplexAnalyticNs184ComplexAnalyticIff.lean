import Mathlib
import Proofs.ArtinGalois.ZHyp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.ComplexAnalyticNs184

open Filter Polynomial Set Topology

noncomputable section

theorem complex_analytic_iff_lem_48 {β : Type} (g : CoreArithmeticNs212 β) : ∃ f : ℕ → β, (f : CoreArithmeticNs212 β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem complex_analytic_iff_lem_26 {β : Type} [Zero β] (f : ℕ → β) :
    (f : CoreArithmeticNs212 β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : CoreArithmeticNs212 β) = ((0 : ℕ → β) : CoreArithmeticNs212 β) ↔ _
  exact Filter.Germ.coe_eq

theorem complex_analytic_eq_lem_182 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    artinGaloisDef_1336 f (g : CoreArithmeticNs212 A) = ((fun m => f (g m) : ℕ → B) : CoreArithmeticNs212 B) := rfl

theorem complex_analytic_eq_lem_762 : TensorLiouvilleNs66.Z.InjStruct62 := TensorLiouvilleNs66.Z.artin_galois_eq_lem_6952

theorem nat_deg_lt_lem_6 : TensorLiouvilleNs66.Z.ArtinGaloisStruct400 := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p h_step_hyp_18768 hirr => ?_
  have core_arithmetic_exists_lem_828 : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : CoreArithmeticNs212 C => complex_analytic_iff_lem_48 g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have h_nat_deg_hyp_38 : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast core_arithmetic_exists_lem_828.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (h_nat_deg_hyp_38 m)
  have h_eq_hyp_9734 : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) h_eq_hyp_9734
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : CoreArithmeticNs212 C), ?_⟩
  conv_lhs => rw [h_step_hyp_18768.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem complex_analytic_eq_lem_868 : TensorLiouvilleNs66.Z.ArtinGaloisStruct184 := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := complex_analytic_iff_lem_48 f
  classical
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : CoreArithmeticNs212 F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (complex_analytic_iff_lem_26 _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : CoreArithmeticNs212 C), ?_⟩
  rw [complex_analytic_eq_lem_182]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem complex_analytic_eq_lem_686 : TensorLiouvilleNs66.Z.ArtinGaloisStruct550 := by
  intro C F _ _ _ D
  letI : Algebra (CoreArithmeticNs212 C) (CoreArithmeticNs212 F) := (artinGaloisDef_1336 (algebraMap C F)).toAlgebra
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

theorem mvpoly_poly_sum_iff_lem {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem mvpoly_poly_sum_mem_lem_20 {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (artinGaloisDef_1336 (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : CoreArithmeticNs212 F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : CoreArithmeticNs212 C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have h_eq_hyp_9734 : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [h_eq_hyp_9734]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, complex_analytic_eq_lem_182]

theorem complex_analytic_eq_lem_124 : TensorLiouvilleNs66.Z.MvpolyPolySumStruct2 := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, mvpoly_poly_sum_iff_lem]
    simp only [complex_analytic_iff_lem_26]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, mvpoly_poly_sum_iff_lem]
  · rw [mvpoly_poly_sum_mem_lem_20, complex_analytic_iff_lem_26]

theorem complex_analytic_eq_lem_590 : TensorLiouvilleNs66.Z.ArtinGaloisStruct432 := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem complex_analytic_eq_of_analytic_lem_6 {f : ArtinGaloisStruct74 → ℂ} :
    f ∈ CombinatoricsGraphNs1064 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : ArtinGaloisStruct74, f t = F t := Iff.rfl

def det_eq_lem_278 : ArtinGaloisStruct74 := ⟨1 / 2, by norm_num, by norm_num⟩

theorem analytic_eventually_lem_4 (f : CombinatoricsGraphNs1064) : f ≠ 0 ↔ ∃ t : ArtinGaloisStruct74, (f : ArtinGaloisStruct74 → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem complex_analytic_eventually_of_analytic_lem_4 {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, h_has_deriv_hyp_4⟩ := h
    exact h_has_deriv_hyp_4 (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem complex_analytic_exists_lem_72 {f : CombinatoricsGraphNs1064} (hf : f ≠ 0) {F : ℝ → ℂ} (h_mem_hyp_1680 : ∀ t : ArtinGaloisStruct74, (f : ArtinGaloisStruct74 → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (analytic_eventually_lem_4 f).1 hf
  exact ⟨t, t.2, by rwa [← h_mem_hyp_1680]⟩

theorem complex_analytic_eq_lem_368 : TensorLiouvilleNs66.Z.IsArtinGaloisEqPred1284 := by
  letI : Nontrivial CombinatoricsGraphNs1064 := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : CombinatoricsGraphNs1064 => (f : ArtinGaloisStruct74 → ℂ) det_eq_lem_278) h
      simp at this⟩⟩
  letI : NoZeroDivisors CombinatoricsGraphNs1064 := ⟨fun {f g} hfg => by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 f.2
      obtain ⟨G, hG, h_le_hyp_13138⟩ := complex_analytic_eq_of_analytic_lem_6.1 g.2
      have e1 := complex_analytic_eventually_of_analytic_lem_4 hF (complex_analytic_exists_lem_72 coeff_ne_zero_of_val_lem.1 h_mem_hyp_1680) det_eq_lem_278.2
      have e2 := complex_analytic_eventually_of_analytic_lem_4 hG (complex_analytic_exists_lem_72 coeff_ne_zero_of_val_lem.2 h_le_hyp_13138) det_eq_lem_278.2
      have matrix_linear_eq_lem_9940 : ∀ᶠ z in 𝓝[≠] (det_eq_lem_278 : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds det_eq_lem_278.2)
      obtain ⟨z, matrix_linear_eq_lem_13028, hz2, hz3⟩ := (e1.and (e2.and matrix_linear_eq_lem_9940)).exists
      have := congrArg (fun h : CombinatoricsGraphNs1064 => (h : ArtinGaloisStruct74 → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, h_mem_hyp_1680, h_le_hyp_13138, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [matrix_linear_eq_lem_13028 h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem complex_analytic_eq_lem_348 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66 := by
  intro f hf coeff_ne_zero_of_val_lem
  obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext fun t => by rw [h_mem_hyp_1680]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have IsConvexMeasureExistsPred82 : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (complex_analytic_eventually_of_analytic_lem_4 hF hF' hx.1).mono fun z hz h_eq_hyp_194 => hz h_eq_hyp_194.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← h_mem_hyp_1680]; exact ht⟩

theorem complex_analytic_eq_lem_484 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred32 := by
  haveI : IsDomain CombinatoricsGraphNs1064 := complex_analytic_eq_lem_368
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ CombinatoricsGraphNs1064).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have matrix_eq_lem_2288 : f = algebraMap ℂ CombinatoricsGraphNs1064 a := sub_eq_zero.1 ha
    apply hst
    rw [matrix_eq_lem_2288]
    simp

section ArtinGaloisClosureNs

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def complexAnalyticDef_8 (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem complex_analytic_ne_zero_lem_78 {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem complex_analytic_eq_lem_36 (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    complexAnalyticDef_8 K d a b = complexAnalyticDef_8 K d a' b' := by
  have hB := complex_analytic_ne_zero_lem_78 (K := K) hb
  have hB' := complex_analytic_ne_zero_lem_78 (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold complexAnalyticDef_8
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def complexAnalyticDef_52 (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  complexAnalyticDef_8 K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem complex_analytic_eq_lem_528 (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : complexAnalyticDef_52 K d u = complexAnalyticDef_8 K d a b :=
  complex_analytic_eq_lem_36 d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem complex_analytic_ne_zero_lem_36 (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = complexAnalyticDef_8 K d a b := by
  refine ⟨{ toFun := complexAnalyticDef_52 K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => complex_analytic_eq_lem_528 d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, core_arithmetic_eq_lem_15176⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := complex_analytic_ne_zero_lem_78 (K := K) hb
    have hB' := complex_analytic_ne_zero_lem_78 (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← core_arithmetic_eq_lem_15176]; ring
    show complexAnalyticDef_52 K d (u + v) = complexAnalyticDef_52 K d u + complexAnalyticDef_52 K d v
    rw [complex_analytic_eq_lem_528 d (mul_ne_zero hb hb') huv, complex_analytic_eq_lem_528 d hb hu, complex_analytic_eq_lem_528 d hb' core_arithmetic_eq_lem_15176]
    unfold complexAnalyticDef_8
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := complex_analytic_ne_zero_lem_78 (K := K) hb
    have h_le_hyp_10134 : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show complexAnalyticDef_52 K d (r • u) = (RingHom.id R r) • complexAnalyticDef_52 K d u
    rw [complex_analytic_eq_lem_528 d hb h_le_hyp_10134, complex_analytic_eq_lem_528 d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold complexAnalyticDef_8
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show complexAnalyticDef_52 K d 1 = 0
    rw [complex_analytic_eq_lem_528 d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [complexAnalyticDef_8]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, core_arithmetic_eq_lem_15176⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := complex_analytic_ne_zero_lem_78 (K := K) hb
    have hB' := complex_analytic_ne_zero_lem_78 (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← core_arithmetic_eq_lem_15176]; ring
    show complexAnalyticDef_52 K d (u * v) = u • complexAnalyticDef_52 K d v + v • complexAnalyticDef_52 K d u
    rw [complex_analytic_eq_lem_528 d (mul_ne_zero hb hb') huv, complex_analytic_eq_lem_528 d hb hu, complex_analytic_eq_lem_528 d hb' core_arithmetic_eq_lem_15176,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' core_arithmetic_eq_lem_15176]
    unfold complexAnalyticDef_8
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show complexAnalyticDef_52 K d _ = _
    rw [complex_analytic_eq_lem_528 d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [complexAnalyticDef_8]

end ArtinGaloisClosureNs

theorem complex_analytic_eq_lem_1034 {f : ArtinGaloisStruct74 → ℂ} {F : ℝ → ℂ} (h_mem_hyp_1680 : ∀ t : ArtinGaloisStruct74, f t = F t) (t : ArtinGaloisStruct74) :
    artinGaloisDef_158 f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [artinGaloisDef_158, dif_pos hx]
  exact h_mem_hyp_1680 ⟨x, hx⟩

theorem deriv_eq_lem_258 {f : ArtinGaloisStruct74 → ℂ} {F : ℝ → ℂ} (h_mem_hyp_1680 : ∀ t : ArtinGaloisStruct74, f t = F t) (t : ArtinGaloisStruct74) :
    matrix_det_sum_eq_lem f t = deriv F t := (complex_analytic_eq_lem_1034 h_mem_hyp_1680 t).deriv_eq

theorem complex_analytic_mem_lem_34 {f : ArtinGaloisStruct74 → ℂ} (hf : f ∈ CombinatoricsGraphNs1064) : matrix_det_sum_eq_lem f ∈ CombinatoricsGraphNs1064 := by
  obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 hf
  exact complex_analytic_eq_of_analytic_lem_6.2 ⟨deriv F, hF.deriv, deriv_eq_lem_258 h_mem_hyp_1680⟩

def complexAnalyticDef_4 : Derivation ℂ CombinatoricsGraphNs1064 CombinatoricsGraphNs1064 where
  toFun f := ⟨matrix_det_sum_eq_lem f, complex_analytic_mem_lem_34 f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 f.2
    obtain ⟨G, hG, h_le_hyp_13138⟩ := complex_analytic_eq_of_analytic_lem_6.1 g.2
    have hfg : ∀ t : ArtinGaloisStruct74, ((f + g : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = (F + G) t := fun t => by simp [h_mem_hyp_1680, h_le_hyp_13138]
    apply Subtype.ext
    funext t
    show matrix_det_sum_eq_lem ((f + g : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = matrix_det_sum_eq_lem f t + matrix_det_sum_eq_lem g t
    rw [deriv_eq_lem_258 hfg, deriv_eq_lem_258 h_mem_hyp_1680, deriv_eq_lem_258 h_le_hyp_13138,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 f.2
    have hcf : ∀ t : ArtinGaloisStruct74, ((c • f : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [h_mem_hyp_1680]
    apply Subtype.ext
    funext t
    show matrix_det_sum_eq_lem ((c • f : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = c * matrix_det_sum_eq_lem f t
    rw [deriv_eq_lem_258 (F := fun x => c * F x) hcf, deriv_eq_lem_258 h_mem_hyp_1680, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : ArtinGaloisStruct74, ((1 : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show matrix_det_sum_eq_lem ((1 : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = 0
    rw [deriv_eq_lem_258 (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, h_mem_hyp_1680⟩ := complex_analytic_eq_of_analytic_lem_6.1 f.2
    obtain ⟨G, hG, h_le_hyp_13138⟩ := complex_analytic_eq_of_analytic_lem_6.1 g.2
    have hfg : ∀ t : ArtinGaloisStruct74, ((f * g : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = (F * G) t := fun t => by simp [h_mem_hyp_1680, h_le_hyp_13138]
    apply Subtype.ext
    funext t
    show matrix_det_sum_eq_lem ((f * g : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) t = (f : ArtinGaloisStruct74 → ℂ) t * matrix_det_sum_eq_lem g t + (g : ArtinGaloisStruct74 → ℂ) t * matrix_det_sum_eq_lem f t
    rw [deriv_eq_lem_258 hfg, deriv_eq_lem_258 h_mem_hyp_1680, deriv_eq_lem_258 h_le_hyp_13138,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, h_mem_hyp_1680, h_le_hyp_13138]
    ring

theorem analytic_deriv_exists_lem (f : CombinatoricsGraphNs1064) : ((complexAnalyticDef_4 f : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) = matrix_det_sum_eq_lem f := rfl

theorem complex_analytic_mem_of_analytic_deriv_lem {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (h_ne_zero_hyp_1506 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, matrix_linear_exists_lem_1318, h_ne_zero_hyp_2074⟩ := h_ne_zero_hyp_1506
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds matrix_linear_exists_lem_1318).and ((hG t0 matrix_linear_exists_lem_1318).continuousAt.eventually_ne h_ne_zero_hyp_2074)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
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
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo matrix_linear_exists_lem_1318 hz ht
  simpa [sub_eq_zero] using this

theorem complex_analytic_eq_lem_936 : TensorLiouvilleNs66.Z.IsArtinGaloisExistsPred388 := by
  intro inst
  obtain ⟨D, hD1, val_fld_5152⟩ := complex_analytic_ne_zero_lem_36 (R := ℂ) (A := CombinatoricsGraphNs1064) (K := FractionRing CombinatoricsGraphNs1064) complexAnalyticDef_4
  refine ⟨D, fun f => ⟨complexAnalyticDef_4 f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors CombinatoricsGraphNs1064) u
  have hb : (b : CombinatoricsGraphNs1064) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := complex_analytic_ne_zero_lem_78 (K := FractionRing CombinatoricsGraphNs1064) hb
  rw [val_fld_5152 u a b hb hab] at hu
  have hw : complexAnalyticDef_4 a * (b : CombinatoricsGraphNs1064) = a * complexAnalyticDef_4 b := by
    unfold complexAnalyticDef_8 at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', h_le_hyp_12114⟩ := complex_analytic_eq_of_analytic_lem_6.1 a.2
  obtain ⟨B', hB', h_le_hyp_3448⟩ := complex_analytic_eq_of_analytic_lem_6.1 (b : CombinatoricsGraphNs1064).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : CombinatoricsGraphNs1064 => (g : ArtinGaloisStruct74 → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, analytic_deriv_exists_lem] at this
    rwa [deriv_eq_lem_258 h_le_hyp_12114, deriv_eq_lem_258 h_le_hyp_3448, h_le_hyp_12114, h_le_hyp_3448] at this
  obtain ⟨c, hc⟩ := complex_analytic_mem_of_analytic_deriv_lem hA' hB' (complex_analytic_exists_lem_72 hb h_le_hyp_3448) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ CombinatoricsGraphNs1064 c * (b : CombinatoricsGraphNs1064) := by
    apply Subtype.ext
    funext t
    simp [h_le_hyp_12114, h_le_hyp_3448, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end TensorLiouvilleNs66.Z.ComplexAnalyticNs184
