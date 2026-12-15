module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic3832Part2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem core_arithmetic_eq_lem_17136 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def IsCoreArithmeticEqPred2836 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then core_arithmetic_prop_lem_1934 S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def absDef_24 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem core_arithmetic_iff_lem_4 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem core_arithmetic_mem_lem_1106 (z : ∀ v, Fin n → X v × M) :
    tensorPower n (IsCoreArithmeticEqPred2836 b o S m₀ T) z = tensorPower n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ absDef_24 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ absDef_24 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [tensorPower, IsCoreArithmeticEqPred2836, core_arithmetic_prop_lem_1934, prod_mul_distrib, absDef_24, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v core_arithmetic_eq_lem_15176 => hc.1 u hu v core_arithmetic_eq_lem_15176 i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v core_arithmetic_eq_lem_15176 i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact core_arithmetic_eq_lem_17136 this u hu v core_arithmetic_eq_lem_15176
    · have := h' i; rw [ite_eq_right hi] at this; exact core_arithmetic_eq_lem_17136 this v

private theorem core_arithmetic_eq_lem_24976 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) (v : V) : absDef_24 (b v) (x v) = absDef_24 (b o) (x o) := by
  unfold absDef_24
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem log_card_eq_lem_2 (φ : CoreArithmeticNs1488 V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (x v) = τ v) :
    IsSumEqPred24 (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      IsSumEqPred24 wt τ + #(absDef_24 (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [sum_eq_lem_1074 _ h, sum_eq_lem_1074 _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
  simp [absDef_24, ← sum_filter]

private theorem artin_galois_eq_zero_lem_766 [Nonempty M] (φ : CoreArithmeticNs1488 V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (tensorKronecker R (core_arithmetic_prop_lem_1934 (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem core_arithmetic_eq_lem_11564 {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : card_le_of_mvpoly_poly_lem_20 (fun x => x) a = card_le_of_mvpoly_poly_lem_20 (fun x => x) a') :
    #(absDef_24 c fun i => f (a i)) = #(absDef_24 c fun i => f (a' i)) := by
  have := congrFun (core_arithmetic_eq_lem_19602 (fun x => c (f x)) h) true
  unfold card_le_of_mvpoly_poly_lem_20 at this; unfold absDef_24; convert this

theorem core_arithmetic_ne_zero_lem_524 (h0 : T ≠ 0) : IsCoreArithmeticEqPred2836 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [IsCoreArithmeticEqPred2836, core_arithmetic_prop_lem_1934] using hx⟩

theorem log_card_eq_lem_8 (φ : CoreArithmeticNs1488 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.IsAbsExistsPred88 (IsCoreArithmeticEqPred2836 b o S m₀ T) (fun v a => wt v a.1) =
      φ.IsAbsExistsPred88 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.core_arithmetic_le_lem_1420 (core_arithmetic_ne_zero_lem_524 h0) fun n σ hσ => ?_)
    (φ.core_arithmetic_le_lem_1420 h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := core_arithmetic_eq_lem_23474 hz
    have hx : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (fun i => (z v i).1) = card_le_of_mvpoly_poly_lem_20 Prod.fst (z v) := fun _ => rfl
    rw [core_arithmetic_eq_lem_2220 _ _ hzt, core_arithmetic_mem_lem_1106] at hz
    have hK : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n (fun v => card_le_of_mvpoly_poly_lem_20 Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [core_arithmetic_eq_lem_2220 _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, h_exp_eq_hyp_4⟩ := core_arithmetic_iff_lem_4 m₀ n #(absDef_24 (b o) fun i => (z o i).1)
    have := φ.mono (core_arithmetic_prop_lem_974 (R := poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (IsCoreArithmeticEqPred2836 b o S m₀ T) n σ)
      (T := tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n fun v => card_le_of_mvpoly_poly_lem_20 Prod.fst (z v)) (core_arithmetic_prop_lem_1934 (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (absDef_24 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a = σ v ∧ ∀ i ∉ absDef_24 (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?h_step_hyp_14068)) hσ
    case hR =>
      simp only [tensorKronecker]
      rw [core_arithmetic_eq_lem_2220 _ _ fun v => (hy v).1, core_arithmetic_mem_lem_1106,
        core_arithmetic_eq_lem_2220 (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => core_arithmetic_eq_lem_19602 Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h_step_hyp_18096 => ?_)
      have hm := core_arithmetic_eq_lem_24976 hb h_step_hyp_18096
      have hc := h_exp_eq_hyp_4 _ (core_arithmetic_eq_lem_11564 Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold core_arithmetic_prop_lem_1934; beta_reduce
      refine core_arithmetic_eq_lem_6280 ⟨fun h u hu v core_arithmetic_eq_lem_15176 => ?_, fun h => ⟨fun u hu v core_arithmetic_eq_lem_15176 => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v core_arithmetic_eq_lem_15176)
      · have := h u hu v core_arithmetic_eq_lem_15176; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case h_step_hyp_14068 =>
      by_cases ht : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (y v) = σ v
      · rw [core_arithmetic_eq_lem_2220 _ _ ht, core_arithmetic_mem_lem_1106]
        by_cases h_step_hyp_18096 : tensorPower n T (fun v i => (y v i).1) = 0
        · rw [h_step_hyp_18096, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← core_arithmetic_eq_lem_24976 hb h_step_hyp_18096 v])
      · exact core_arithmetic_eq_zero_lem_242 _ _ ht
    refine le_trans ?_ (φ.core_arithmetic_le_lem_1916 (fun _ a => a) _ T n _ hK)
    rw [artin_galois_eq_zero_lem_766 φ hK] at this
    rw [log_card_eq_lem_2 φ wt hx, sum_eq_lem_1074 _ hzt, sum_eq_lem_1074 wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := core_arithmetic_eq_lem_23474 hz
    obtain ⟨enc, dec, h_exp_eq_hyp_4⟩ := core_arithmetic_iff_lem_4 m₀ n #(absDef_24 (b o) (z o))
    refine Eq.trans_le ?eq (φ.core_arithmetic_le_of_sum_lem_36
      (R := tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) (core_arithmetic_prop_lem_1934 (A := Fin #(absDef_24 (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (absDef_24 (b v) a.1) a.2 i)) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?h_step_hyp_14068) (fun x hx => (sum_eq_lem_1074 wt hx).le)
      (core_arithmetic_ne_zero_lem_108 hτ (core_arithmetic_ne_zero_lem_664 S)))
    case eq => rw [log_card_eq_lem_2 φ wt hzt, artin_galois_eq_zero_lem_766 φ hτ]; ring
    case hR =>
      simp only [tensorKronecker]
      rw [core_arithmetic_eq_lem_2220 _ _ hx, core_arithmetic_mem_lem_1106]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := core_arithmetic_eq_lem_24976 hb h0x
      have hc := h_exp_eq_hyp_4 _ (core_arithmetic_eq_lem_11564 (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold core_arithmetic_prop_lem_1934; beta_reduce
      refine core_arithmetic_eq_lem_6280 ⟨fun h => ⟨fun u hu v core_arithmetic_eq_lem_15176 i _ => by rw [hm u, hm v, h u hu v core_arithmetic_eq_lem_15176],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v core_arithmetic_eq_lem_15176 => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v core_arithmetic_eq_lem_15176 i hi
      rwa [hm u, hm v] at this
    case h_step_hyp_14068 =>
      simp only [tensorKronecker]
      rw [core_arithmetic_eq_zero_lem_242 _ _ hx, zero_mul]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
