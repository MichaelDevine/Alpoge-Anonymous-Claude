import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078.AuxNs2023

open MvPolynomial

private theorem aux_sym_3016 {ι : Type} (G : ℂ → ι → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (p : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun t => MvPolynomial.eval (G t) p) (Metric.ball 0 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hG i)

private theorem aux_sym_5320 {h₁ h₂ : ℂ → ℂ}
    (d₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1)) (d₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t * h₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, h₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₀, ht₀, h_step_43780⟩, ⟨t₁, ht₁, h_step_34968⟩⟩ := hc
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have aux_sym_398 : h₂ =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt h₁ t₀ := (d₁.differentiableAt (hopen.mem_nhds ht₀)).continuousAt
    filter_upwards [hcont.eventually_ne h_step_43780, hopen.mem_nhds ht₀] with t ht hb
    exact (mul_eq_zero.1 (h t hb)).resolve_left ht
  exact h_step_34968 ((d₂.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ aux_sym_398 ht₁)

private theorem of_complex_lem_451 {κ κ' : Type} (r n : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ)
    (e : κ' ≃ Fin n) (hr : mvpolyComplexDistDef_12 r s) : mvpolyComplexDistDef_12 (r + n) fun t => Sum.elim (s t) (f t) := by
  classical
  intro j
  by_cases hj : Function.Injective j
  · have : Fintype κ' := Fintype.ofEquiv _ e.symm
    let S := Finset.univ.filter fun i => ∃ k, j i = Sum.inl k
    let T := Finset.univ.filter fun i => ¬ ∃ k, j i = Sum.inl k
    have hT : T.card ≤ n := by
      have hsub : T.image j ⊆ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := (Finset.mem_filter.1 hi).2
        rcases hji : j i with k | k
        · exact absurd ⟨k, hji⟩ hi'
        · simp
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hj, Finset.card_map, Finset.card_univ,
        Fintype.card_congr e, Fintype.card_fin] at this
    have hS : r + 1 ≤ S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (r + n + 1) => ∃ k, j i = Sum.inl k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hST : S.card + T.card = r + n + 1 := h
      omega
    obtain ⟨emb⟩ : Nonempty (Fin (r + 1) ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS)
    have hk : ∀ i, ∃ k, j (emb i) = Sum.inl k := fun i => (Finset.mem_filter.1 (emb i).2).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hinj : Function.Injective fun i => ((emb i : S) : Fin (r + n + 1)) :=
      Subtype.val_injective.comp emb.injective
    refine ⟨rename (fun i => ((emb i : S) : Fin (r + n + 1))) P,
      fun h => hP0 (rename_injective _ hinj (by rw [h, map_zero])), fun t ht => ?_⟩
    rw [eval_rename]
    convert hP t ht using 2
    congr 1
    funext i
    simp [hk]
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, hab, aux_sym_8036⟩ := hj
    refine ⟨X a - X b, ?_, fun t _ => by simp [hab]⟩
    rw [sub_ne_zero]
    exact fun h => aux_sym_8036 (X_injective h)


section h_step_34993

variable {ι : Type} (G : ℂ → ι → ℂ)

private def complexDistDef_14 (i : ι) : Metric.ball (0 : ℂ) 1 → ℂ := fun x => G x i

private abbrev subalgebraComplexDistDef : Subalgebra ℂ (Metric.ball (0 : ℂ) 1 → ℂ) :=
  (aeval (complexDistDef_14 G)).range

private def aevalDef_30 (i : ι) : subalgebraComplexDistDef G := (aeval (complexDistDef_14 G)).rangeRestrict (X i)

private def auxDef_7241 (y : Metric.ball (0 : ℂ) 1) : subalgebraComplexDistDef G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (subalgebraComplexDistDef G).val

private theorem mvpoly_aeval_eq_of_complex_lem_9 (y : Metric.ball (0 : ℂ) 1) (p : MvPolynomial ι ℂ) :
    auxDef_7241 G y ((aeval (complexDistDef_14 G)).rangeRestrict p) = MvPolynomial.eval (G y) p := by
  show (Pi.evalAlgHom ℂ (fun _ => ℂ) y) (aeval (complexDistDef_14 G) p) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem eq_of_complex_dist_lem (y : Metric.ball (0 : ℂ) 1) (i : ι) :
    auxDef_7241 G y (aevalDef_30 G i) = G y i := by
  simp [aevalDef_30, mvpoly_aeval_eq_of_complex_lem_9]

private theorem mvpoly_aeval_eq_of_complex_lem_7 {σ : Type} (y : Metric.ball (0 : ℂ) 1) (e : σ → subalgebraComplexDistDef G)
    (P : MvPolynomial σ ℂ) :
    auxDef_7241 G y (aeval e P) = MvPolynomial.eval (fun i => auxDef_7241 G y (e i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem aux_iff_lem_946 (a : subalgebraComplexDistDef G) : a = 0 ↔ ∀ y, auxDef_7241 G y a = 0 := by
  constructor
  · rintro rfl y
    exact map_zero _
  · intro h
    apply Subtype.ext
    funext y
    exact h y

private theorem of_complex_deriv_lem_16
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    NoZeroDivisors (subalgebraComplexDistDef G) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨p, rfl⟩ := (aeval (complexDistDef_14 G)).rangeRestrict_surjective a
  obtain ⟨q, rfl⟩ := (aeval (complexDistDef_14 G)).rangeRestrict_surjective b
  have hmul : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval (G t) p * MvPolynomial.eval (G t) q = 0 := by
    intro t ht
    have := congrArg (auxDef_7241 G ⟨t, ht⟩) hab
    rwa [map_mul, map_zero, mvpoly_aeval_eq_of_complex_lem_9, mvpoly_aeval_eq_of_complex_lem_9] at this
  rcases aux_sym_5320 (aux_sym_3016 G hG p)
    (aux_sym_3016 G hG q) hmul with h | h
  · left
    rw [aux_iff_lem_946]
    intro y
    rw [mvpoly_aeval_eq_of_complex_lem_9]
    exact h y y.2
  · right
    rw [aux_iff_lem_946]
    intro y
    rw [mvpoly_aeval_eq_of_complex_lem_9]
    exact h y y.2

private theorem aux_lem_14605 : Nontrivial (subalgebraComplexDistDef G) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (auxDef_7241 G ⟨0, Metric.mem_ball_self one_pos⟩) h
    simp at this

private theorem mvpoly_complex_iff_lem_15 {σ : Type} (m : σ → ι) :
    AlgebraicIndependent ℂ (fun i => aevalDef_30 G (m i)) ↔
      ∀ P : MvPolynomial σ ℂ, (∀ t ∈ Metric.ball (0 : ℂ) 1,
        MvPolynomial.eval (fun i => G t (m i)) P = 0) → P = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => imp_congr_left ?_
  rw [aux_iff_lem_946]
  simp only [mvpoly_aeval_eq_of_complex_lem_7, eq_of_complex_dist_lem]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h y => h y y.2⟩

end h_step_34993

private theorem of_mvpoly_poly_lem_59 {κ κ' : Type} [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ)
    (f : ℂ → κ' → ℂ) (hs : aux_sym_8435 s) (hf : aux_sym_8435 f) (hr : mvpolyComplexDistDef_12 r s)
    (halg : ∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (MvPolynomial.eval (s t)) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (MvPolynomial.eval (s t))).eval (f t j) = 0) :
    mvpolyComplexDistDef_12 r f := by
  classical
  set G : ℂ → κ ⊕ κ' → ℂ := fun t => Sum.elim (s t) (f t)
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (k | k)
    · exact hs k
    · exact hf k
  have := of_complex_deriv_lem_16 G hG
  have := aux_lem_14605 G
  have : FaithfulSMul ℂ (subalgebraComplexDistDef G) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  let T : Set (subalgebraComplexDistDef G) := Set.range fun k => aevalDef_30 G (Sum.inl k)
  let B := Algebra.adjoin ℂ T
  have hleft : ∀ k, IsAlgebraic B (aevalDef_30 G (Sum.inl k)) := fun k =>
    isAlgebraic_algebraMap (⟨aevalDef_30 G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩ : B)
  have hright : ∀ j, IsAlgebraic B (aevalDef_30 G (Sum.inr j)) := by
    intro j
    obtain ⟨P, ⟨t₀, ht₀, aux_sym_8036⟩, hP⟩ := halg j
    let θ : MvPolynomial κ ℂ →ₐ[ℂ] B :=
      aeval fun k => ⟨aevalDef_30 G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
    have hθ : ∀ y c, auxDef_7241 G y (θ c : subalgebraComplexDistDef G) = MvPolynomial.eval (s y) c := by
      intro y c
      have : (θ c : subalgebraComplexDistDef G) = aeval (fun k => aevalDef_30 G (Sum.inl k)) c := by
        show B.val (θ c) = _
        rw [← AlgHom.comp_apply, comp_aeval]
        rfl
      rw [this, mvpoly_aeval_eq_of_complex_lem_7]
      simp only [eq_of_complex_dist_lem]
      rfl
    refine ⟨P.map (θ : MvPolynomial κ ℂ →+* B), fun h0 => aux_sym_8036 ?_, ?_⟩
    · ext n : 1
      have := congrArg (fun Q => auxDef_7241 G ⟨t₀, ht₀⟩ ((Q.coeff n : B) : subalgebraComplexDistDef G)) h0
      simpa [Polynomial.coeff_map, hθ] using this
    · rw [aux_iff_lem_946]
      intro y
      rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      have h_step_35653 : ((auxDef_7241 G y : subalgebraComplexDistDef G →+* ℂ).comp
          (algebraMap B (subalgebraComplexDistDef G))).comp (θ : MvPolynomial κ ℂ →+* B) =
            MvPolynomial.eval (s y) := RingHom.ext fun c => hθ y c
      rw [h_step_35653, AlgHom.coe_toRingHom, eq_of_complex_dist_lem, ← Polynomial.eval_map]
      exact hP y y.2
  have : Algebra.IsAlgebraic B (subalgebraComplexDistDef G) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, rfl⟩ := (aeval (complexDistDef_14 G)).rangeRestrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (aeval (complexDistDef_14 G)).rangeRestrict (C c) =
          algebraMap B (subalgebraComplexDistDef G) (algebraMap ℂ B c) := by
        rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with k | k
      · exact hleft k
      · exact hright k
  obtain ⟨u, h_step_3958, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) T
  have hcard : Cardinal.mk u ≤ r := by
    have hfin : u.Finite := (Set.finite_range _).subset h_step_3958
    have := hfin.fintype
    rw [Cardinal.mk_fintype, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := u)
      (by simpa using hlt)
    have hk : ∀ i, ∃ k, aevalDef_30 G (Sum.inl k) = ((emb i : u) : subalgebraComplexDistDef G) :=
      fun i => h_step_3958 (emb i).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hind : AlgebraicIndependent ℂ (fun i => aevalDef_30 G (Sum.inl (k i))) := by
      have := hu.1.comp emb emb.injective
      convert this using 1
      funext i
      exact hk i
    exact hP0 ((mvpoly_complex_iff_lem_15 G _).1 hind P hP)
  intro j
  by_contra hno
  push Not at hno
  have hind : AlgebraicIndependent ℂ (fun i => aevalDef_30 G (Sum.inr (j i))) := by
    rw [mvpoly_complex_iff_lem_15]
    intro P hP
    by_contra hP0
    obtain ⟨t, ht, aux_sym_8036⟩ := hno P hP0
    exact aux_sym_8036 (hP t ht)
  have h1 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, ← hu.cardinalMk_eq_trdeg] at h1
  have h2 := h1.trans hcard
  norm_cast at h2
  omega

end aux_sym_9078.AuxNs2023

theorem aux_sym_9078.AuxNs2023.aux_lem_17674 : aux_sym_9078.aux_sym_2976 := by
  intro κ κ' _ r s f hs hf hr
  exact ⟨fun n e => aux_sym_9078.AuxNs2023.of_complex_lem_451 r n s f e hr, aux_sym_9078.AuxNs2023.of_mvpoly_poly_lem_59 r s f hs hf hr⟩
