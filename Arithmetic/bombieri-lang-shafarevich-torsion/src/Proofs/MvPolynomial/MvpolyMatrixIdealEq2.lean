import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex

variable {g M : ℕ}

private theorem eval_eq_lem_43 {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private theorem mvpoly_complex_mem_of_finset_lem (aux_sym_4350 : aux_sym_2033) (aux_sym_3991 : aux_sym_3149) {c₀ : aux_sym_6119 g M}
    {T : Finset (aux_sym_6119 g M)} (hcard : T.card = 4 ^ g) {W : Set (aux_sym_3628 g)}
    (hW : auxDef_14139 (complexDef_327 M) W) (aux_sym_8036 : ∃ v ∈ aux_sym_1797 M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (complexFinsetOptionDef M c₀ T '' {v ∈ aux_sym_1797 M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, h_step_18403⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, h_step_1481⟩ := aux_sym_8036
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, h_step_1481⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (aux_sym_3991 g M c₀ T hcard).1 f
    obtain ⟨F', hF', h_step_47647⟩ := (aux_sym_3991 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ complexDef_327 M, aux_sym_223 (complexDef_327 M) {τ ∈ aux_sym_5808 g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ aux_sym_5808 g | F τ = 0} ∪ {τ ∈ aux_sym_5808 g | F' τ = 0} := by
      intro τ hτ
      have h_step_52148 : τ ∈ aux_sym_5808 g := by rw [h_step_18403] at hτ; exact hτ.1
      have hsym : sym (aux_sym_1184 τ) = τ := ((aux_sym_4350 g).1 τ h_step_52148)
      have h_step_8873 : aux_sym_1184 τ ∈ aux_sym_7103 g := by show sym (aux_sym_1184 τ) ∈ aux_sym_5808 g; rw [hsym]; exact h_step_52148
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨h_step_10452, hfne⟩ := (hFf _ h_step_8873).1 (by rw [hsym]; exact hcon.1 h_step_52148)
      obtain ⟨-, h_step_18683⟩ := (h_step_47647 _ h_step_8873).1 (by rw [hsym]; exact hcon.2 h_step_52148)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨aux_sym_1184 τ, ⟨h_step_10452, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne h_step_18683
    have hmem : ∀ (G : aux_sym_3628 g → ℂ) (p : MvPolynomial (Option (aux_sym_6119 g M)) ℂ),
        (∀ v ∈ aux_sym_7103 g, (G (sym v) ≠ 0 ↔ v ∈ aux_sym_1797 M c₀ T ∧ MvPolynomial.eval (complexFinsetOptionDef M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ aux_sym_5808 g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (complexFinsetOptionDef M c₀ T '' {v ∈ aux_sym_1797 M c₀ T | sym v ∈ W}) := by
      intro G p h_step_15045 h_step_30533
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨h_step_10452, h_step_144⟩, rfl⟩
      by_contra h_step_10306
      exact (h_step_15045 v h_step_10452.1).2 ⟨h_step_10452, h_step_10306⟩ (h_step_30533 h_step_144).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' h_step_47647 h)

private theorem mvpoly_complex_iff_of_finset_lem (aux_sym_3991 : aux_sym_3149) {c₀ : aux_sym_6119 g M} {T : Finset (aux_sym_6119 g M)}
    (hcard : T.card = 4 ^ g) {W : Set (aux_sym_3628 g)} (hW : auxDef_14139 (complexDef_327 M) W) {v : complexDef_360 g}
    (aux_sym_6589 : v ∈ aux_sym_1797 M c₀ T) :
    complexFinsetOptionDef M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (complexFinsetOptionDef M c₀ T '' {u ∈ aux_sym_1797 M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun h_step_144 => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨aux_sym_6589, h_step_144⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, h_step_18403⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (aux_sym_6119 g M)) ℂ,
      (∀ u ∈ aux_sym_1797 M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (complexFinsetOptionDef M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (complexFinsetOptionDef M c₀ T '' {u ∈ aux_sym_1797 M c₀ T | sym u ∈ W}) := by
    intro F h_step_49295 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, h_step_41661⟩, rfl⟩
    rw [h_step_18403] at h_step_41661
    exact (hf u hu).1 (h_step_41661.2 F h_step_49295)
  rw [h_step_18403]
  refine ⟨aux_sym_6589.1, fun F h_step_49295 => ?_⟩
  obtain ⟨f, hf⟩ := (aux_sym_3991 g M c₀ T hcard).2 F (hS h_step_49295)
  exact (hf v aux_sym_6589).2 (hx f (hfP F h_step_49295 f hf))

private theorem mem_of_mvpoly_complex_lem_4 {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_4350 : aux_sym_2033)
    (hB : Base g M c 𝒯) {c₀ : aux_sym_6119 g M} {T : Finset (aux_sym_6119 g M)} (hT : T ∈ 𝒯)
    (x : Option (aux_sym_6119 g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (aux_sym_6119 g M)) ℂ,
      (∀ v ∈ aux_sym_1797 M c₀ T, MvPolynomial.eval (complexFinsetOptionDef M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ complexFinsetOptionDef M c₀ T '' aux_sym_1797 M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v aux_sym_6589 => by
      simp [complexFinsetOptionDef, aux_sym_177, aux_sym_6589.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v aux_sym_6589 => by
      obtain ⟨-, hn, hχ⟩ := aux_sym_6589
      unfold aux_sym_4076 at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, complexFinsetOptionDef, Option.elim_none,
        Option.elim_some, aux_sym_177, aux_sym_4076]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have aux_sym_8200 : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h_step_17180 : ∀ (k : ℕ) (Q : MvPolynomial (aux_sym_6119 g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ aux_sym_5808 g, MvPolynomial.eval (aux_sym_9136 M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ aux_sym_6647
    have := hx (MvPolynomial.rename some Q) fun v aux_sym_6589 => by
      rw [MvPolynomial.eval_rename]
      have h_step_28292 : complexFinsetOptionDef M c₀ T v ∘ some = (aux_sym_9136 M (sym v) c₀)⁻¹ • aux_sym_9136 M (sym v) := by
        funext i
        simp [complexFinsetOptionDef, aux_sym_177, div_eq_inv_mul]
      rw [h_step_28292, eval_eq_lem_43 hQ, aux_sym_6647 _ aux_sym_6589.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, aux_sym_3988⟩ := hB.image (fun i => x (some i)) ⟨T, hT, aux_sym_8200⟩ h_step_17180
  have hsym : sym (aux_sym_1184 τ) = τ := (aux_sym_4350 g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * aux_sym_9136 M τ i := fun i => congrFun aux_sym_3988 i
  have hn : aux_sym_9136 M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * aux_sym_4076 M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, aux_sym_4076]
  refine ⟨aux_sym_1184 τ, ⟨by show sym (aux_sym_1184 τ) ∈ aux_sym_5808 g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply aux_sym_8200
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [complexFinsetOptionDef, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [complexFinsetOptionDef, Option.elim_some, aux_sym_177, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem aux_lem_17359 : auxDef_7962 := by
  intro aux_sym_4350 aux_sym_3991 g M 𝒯 hL c₀ T hT W hW aux_sym_8036
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (complexFinsetOptionDef M c₀ T '' {v ∈ aux_sym_1797 M c₀ T | sym v ∈ W}),
    mvpoly_complex_mem_of_finset_lem aux_sym_4350 aux_sym_3991 hcard hW aux_sym_8036, fun x hx => ?_,
    fun v aux_sym_6589 => mvpoly_complex_iff_of_finset_lem aux_sym_3991 hcard hW aux_sym_6589⟩
  refine mem_of_mvpoly_complex_lem_4 aux_sym_4350 hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  exact hp v aux_sym_6589.1

end aux_sym_9078.aux_sym_5475
