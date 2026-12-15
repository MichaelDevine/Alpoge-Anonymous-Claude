module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe

@[expose] public section

open Finset

namespace PlacedTensorLiouville.IsSubadditiveTensorNorm

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem core_arithmetic_prop_of_card_lem_24 {κ : Type} [Fintype κ] [DecidableEq κ] {T : (∀ v, X v) → ℚ}
    (y₀ : ∀ v, X v) (h₀ : T y₀ = 1)
    {m : ℕ} (hm : Fintype.card κ ≤ m) : CoreArithmeticNs1646 (sum_eq_lem_390 (X := fun _ : κ => X) fun _ => T) (tensorPower m T) := by
  obtain ⟨e⟩ :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm : _ ≤ Fintype.card (Fin m))
  refine CoreArithmeticNs1646.sub' (fun v x => Function.extend e x fun _ => y₀ v) fun x => ?_
  refine Fintype.prod_of_injective e e.injective _ _ (fun i hi => ?_) fun k => ?_
  · rw [← h₀]; congr 1; funext v; exact Function.extend_apply' _ _ _ hi
  · simp only [e.injective.extend_apply]

variable {W : Type} [Fintype W] [DecidableEq W] (A : W → Type) [∀ w, Fintype (A w)]

theorem core_arithmetic_iff_lem_4 (s : Finset W) {B : Type} [Fintype B]
    (h : ∏ w ∈ s, Fintype.card (A w) ≤ Fintype.card B) :
    ∃ c : (∀ w, A w) → B, ∀ x y, c x = c y ↔ ∀ w ∈ s, x w = y w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ∀ w : s, A w) (β := B)
    (by rwa [Fintype.card_pi, Finset.prod_coe_sort s fun w => Fintype.card (A w)])
  exact ⟨fun x => e fun w => x w, fun x y => by
    simp only [e.injective.eq_iff, funext_iff, Subtype.forall]⟩

def absDef_374 (en : W → Bool → V) (e : V × V) : Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}

private theorem tensor_liouville_prop_lem_76 {B : Type} [DecidableEq B] (u v : V) (y : V → B) :
    core_arithmetic_prop_lem_1934 {u, v} y = if y u = y v then 1 else 0 := by
  by_cases h : y u = y v
  · simp [core_arithmetic_prop_lem_1934, h]
  · simp [core_arithmetic_prop_lem_1934, h, Ne.symm h]

theorem core_arithmetic_prop_of_card_prod_lem [∀ w, DecidableEq (A w)] (en : W → Bool → V) (E : Finset (V × V))
    (m N : E → ℕ)
    (hE : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h : ∀ e : E, ∏ w ∈ absDef_374 en e, Fintype.card (A w) ≤ N e ^ m e) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 en A) (sum_eq_lem_390 (ι := Σ e : E, Fin (m e)) (X := fun k _ => Fin (N k.1))
      fun k => core_arithmetic_prop_lem_1934 {k.1.1.1, k.1.1.2}) := by
  choose c hc using fun e : E =>
    core_arithmetic_iff_lem_4 A (absDef_374 en e) (B := Fin (m e) → Fin (N e)) (by simpa using h e)
  refine CoreArithmeticNs1646.sub' (fun _ x k => c k.1 x k.2) fun z => ?_
  simp only [log_card_sum_eq_lem_8, sum_eq_lem_390, tensor_liouville_prop_lem_76, Fintype.prod_boole]
  refine if_congr ⟨fun hz k => ?_, fun hz w => ?_⟩ rfl rfl
  · refine congrFun ((hc k.1 _ _).2 fun w hw => ?_) k.2
    simp only [absDef_374, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← hw.2]
    exact hz w
  · by_cases h0 : en w false = en w true
    · rw [h0]
    · have hw : (en w false, en w true) ∈ E := (hE w).resolve_left h0
      exact (hc ⟨_, hw⟩ _ _).1 (funext fun j => hz ⟨⟨_, hw⟩, j⟩) w (by simp [absDef_374, h0])

theorem exp_card_le_of_log_lem_6 [∀ w, Nonempty (A w)] (s : Finset W) {x : ℝ} {m : ℕ}
    (h : ∑ w ∈ s, Real.log (Fintype.card (A w)) ≤ m * x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈Real.exp x⌉₊ ^ m := by
  have hpos : ∀ w, (0 : ℝ) < Fintype.card (A w) := fun w => by exact_mod_cast Fintype.card_pos
  have key : ((∏ w ∈ s, Fintype.card (A w) : ℕ) : ℝ) ≤ ((⌈Real.exp x⌉₊ ^ m : ℕ) : ℝ) := by
    push_cast
    calc ∏ w ∈ s, (Fintype.card (A w) : ℝ)
        = Real.exp (∑ w ∈ s, Real.log (Fintype.card (A w))) := by
          rw [Real.exp_sum]
          exact prod_congr rfl fun w _ => (Real.exp_log (hpos w)).symm
      _ ≤ Real.exp (m * x) := Real.exp_le_exp.2 h
      _ = Real.exp x ^ m := Real.exp_nat_mul x m
      _ ≤ (⌈Real.exp x⌉₊ : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos x).le (Nat.le_ceil _) m
  exact_mod_cast key

theorem sum_le_lem_1010 (en : W → Bool → V) (E : Finset (V × V)) {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ e : E, ∑ w ∈ absDef_374 en e, f w ≤ ∑ w, f w := by
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_univ_sum_of_nonneg hf
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun w ha hb => hab ?_
    simp only [absDef_374, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Subtype.ext (ha.2.symm.trans hb.2)

end PlacedTensorLiouville.IsSubadditiveTensorNorm
