import Proofs.WittVector.WittNumberFieldPlace26

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
  aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def AuxNs6316 : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, aux_sym_2211 (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        AuxNs1135 κ L y

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
  aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

def mvpolyRingHomEvalDef : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (aux_sym_636 c x g)

def AuxNs1683 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    aux_sym_5221 p K n (β := β) den ≠ 0

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

namespace AuxNs6754

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_zero_lem_460 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, NumberField.house]

theorem aux_eq_lem_9112 (aux_sym_8186 : numberFieldPlaceDef_4) (n : ℕ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := by
  simpa using ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem aux_eq_zero_lem_1262 (aux_sym_8186 : numberFieldPlaceDef_4) : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  simpa [aux_sym_17] using aux_eq_lem_9112 (F := F) aux_sym_8186 1

theorem prod_le_lem_46 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    aux_sym_2211 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, aux_sym_2211 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1262 aux_sym_8186]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((aux_sym_8186 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem aux_le_lem_2234 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  simpa using prod_le_lem_46 aux_sym_8186 (Finset.range n) (fun _ => x)

theorem aux_le_lem_2639 (aux_sym_8186 : numberFieldPlaceDef_4) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, aux_sym_2211 (y j) ≤ B) : aux_sym_2211 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prod_le_lem_46 aux_sym_8186 _ _).trans (Finset.sum_le_sum fun j _ =>
    (aux_le_lem_2234 aux_sym_8186 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem card_sum_le_lem_12 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_2211 (g i) ≤ B) : aux_sym_2211 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_460, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((aux_sym_8186 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (aux_sym_2211 (g a)) (aux_sym_2211 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_le_of_matrix_lem_3 (aux_sym_8186 : numberFieldPlaceDef_4) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, aux_sym_2211 (A i j) ≤ B) :
    aux_sym_2211 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_step_12338 : ∀ π : Equiv.Perm μ, aux_sym_2211 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : aux_sym_2211 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prod_le_lem_46 aux_sym_8186 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((aux_sym_8186 F).2 _ 0).2.2.1]
  refine (card_sum_le_lem_12 aux_sym_8186 _ _ (by positivity) fun π _ => h_step_12338 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end AuxNs6754

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)

namespace AuxNs6316

theorem aux_eq_zero_lem_460 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, NumberField.house]

theorem coeff_sum_eq_lem_15 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_step_16576 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_step_16576.ne hi]
  · simp

theorem coeff_sum_eq_zero_lem_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end AuxNs6316

open AuxNs6316 in
theorem aux_lem_20779 : AuxNs6316 := by
  intro σ μ _ κ mon h_step_16576 aux_sym_8921 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_eq_lem_15 mon h_step_16576 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (aux_sym_8921 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_eq_lem_15 mon h_step_16576 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_eq_zero_lem_2 mon c a ha, aux_eq_zero_lem_460]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V (aux_sym_636)

theorem aux_lem_147 : mvpolyRingHomEvalDef := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, aux_sym_636]
  | add p q hp hq => simp only [specialize, aux_sym_636, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, aux_sym_636, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs1683

theorem witt_coeff_eq_of_mvpoly_lem_2 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem coeff_eval_of_witt_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [wittMvpolyRingHomDef, coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_2, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, witt_coeff_eq_of_mvpoly_lem_2]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aux_sym_3790, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end AuxNs1683

open AuxNs1683 in
theorem aux_lem_30854 : AuxNs1683 := by
  intro p _ K _ n α β den x hn hx h_step_36098
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_step_36098
  rw [aux_sym_5221, map_pow, coeff_eval_of_witt_lem_4 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867

end

end
