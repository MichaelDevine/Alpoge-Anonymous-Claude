module
public import Proofs.General.AuxLemmas259
public import Proofs.MvPolynomial.MvpolyFinsetCoeff6
public import Proofs.Scheme.SchemeSheafMvpoly

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs4317
open MvPolynomial Filter Topology

theorem eq_zero_of_complex_deriv_lem_5 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (aux_sym_8036 : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := aux_sym_8036
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have aux_sym_398 : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) aux_sym_398
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem eventually_ne_zero_of_complex_deriv_lem {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU aux_sym_8036
    by_contra hc
    exact h (eq_zero_of_complex_deriv_lem_5 (hf k) hU aux_sym_8036 fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra aux_sym_7787 ℂ]

theorem complex_deriv_of_mvpoly_lem {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι aux_sym_7787) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra aux_sym_7787 ℂ]

theorem aux_lem_21750 : Countable aux_sym_7787 :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans (by simp))

theorem mvpoly_lem_77 {σ : Type} [Countable σ] : Countable (MvPolynomial σ aux_sym_7787) := by
  haveI := aux_lem_21750
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem aux_lem_25788 {E σ : Type} [Field E] [Algebra aux_sym_7787 E] (x : σ → E)
    (hx : IntermediateField.adjoin aux_sym_7787 (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ aux_sym_7787, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin aux_sym_7787 (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem eq_of_intermediate_field_mvpoly_lem_3 {σ : Type} [Algebra aux_sym_7787 ℂ] (φ : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin aux_sym_7787 (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem of_intermediate_field_lem_32 {E σ : Type} [Field E] [Algebra aux_sym_7787 E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin aux_sym_7787 (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ aux_sym_7787) := mvpoly_lem_77
  refine Function.Surjective.countable
    (f := fun aux_sym_9366 : MvPolynomial σ aux_sym_7787 × MvPolynomial σ aux_sym_7787 => aeval x aux_sym_9366.1 / aeval x aux_sym_9366.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := aux_lem_25788 x hx y
  exact ⟨(P, Q), rfl⟩

theorem alg_hom_complex_eq_of_intermediate_field_lem_2 [Algebra aux_sym_7787 ℂ] {E σ : Type} [Field E] [Algebra aux_sym_7787 E] (x : σ → E)
    (hx : IntermediateField.adjoin aux_sym_7787 (Set.range x) = ⊤) (φ : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[aux_sym_7787] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] E)
  let e : MvPolynomial σ aux_sym_7787 ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ aux_sym_7787 ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ aux_sym_7787 ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ aux_sym_7787 ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ aux_sym_7787 ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := aux_lem_25788 x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have aux_sym_398 : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, aux_sym_398⟩
  have := aux_sym_398 (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap aux_sym_7787 ℂ a from φ.commutes a] at this
  exact this

theorem mvpoly_le_lem_62 {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : finsetSumDef_7 β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra aux_sym_7787 ℂ] {g M : ℕ}

def matrixComplexDef_6 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × aux_sym_10374 g M) : ℂ :=
  aux_sym_3667 M τ (w p.1) p.2

def AuxNs4328 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × aux_sym_10374 g M) aux_sym_7787, (∀ w, aeval (matrixComplexDef_6 M τ w) Q = 0) ∨
    aeval (matrixComplexDef_6 M τ z) Q ≠ 0

def auxDef_13540 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : aux_sym_10374 g M) : ℂ :=
  aux_sym_3667 M τ w c / aux_sym_3667 M τ w (aux_sym_5276 hM)

theorem complex_eventually_of_matrix_lem {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : aux_sym_10374 g M, Differentiable ℂ fun z => aux_sym_3667 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), AuxNs4328 M τ z := by
  haveI : Countable (MvPolynomial (J × aux_sym_10374 g M) aux_sym_7787) := mvpoly_lem_77
  have hp : ∀ p : J × aux_sym_10374 g M, Differentiable ℂ fun w : J → Fin g → ℂ => matrixComplexDef_6 M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact eventually_ne_zero_of_complex_deriv_lem (fun Q w => aeval (matrixComplexDef_6 M τ w) Q) fun Q =>
    complex_deriv_of_mvpoly_lem (X := J → Fin g → ℂ) (fun p w => matrixComplexDef_6 M τ w p) hp Q

theorem AuxNs4328.ne_zero_of_matrix_complex_lem_12 {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : AuxNs4328 M τ z) {c : aux_sym_10374 g M} (hc : ∃ w, aux_sym_3667 M τ w c ≠ 0) (j : J) :
    aux_sym_3667 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [matrixComplexDef_6] using h fun _ => w) hw
  · simpa [matrixComplexDef_6] using h

theorem alg_hom_complex_iff_of_mvpoly_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787) :
    P ∈ mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M ↔ ∀ w, aeval (fun c => aux_sym_3667 M τ w c) P = 0 := by
  rw [eval_iff_of_mvpoly_lem_6]
  simp only [eval_map, aeval_def]

end aux_sym_5167.aux_sym_6953.Dual.AuxNs4317
