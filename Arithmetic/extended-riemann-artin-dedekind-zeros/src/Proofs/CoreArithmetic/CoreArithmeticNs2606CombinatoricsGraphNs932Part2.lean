module
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs2606SumEq2472Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : TensorLiouvilleNs32}

abbrev CombinatoricsGraphNs932 (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (CoreArithmeticNs1946 x w → F) → (CoreArithmeticNs1946 c w → F) →
  (CoreArithmeticNs1946 (x + 1 - c) w → F) → ConvexMeasureNs1494

def hat (P : CombinatoricsGraphNs932 x w) (c : Fin (x + 1)) (X : Fin 4 → CoreArithmeticNs1946 x w → F) : ConvexMeasureNs1494 :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure MatrixLinearNs1734 (D i : ℕ) (p : TensorLiouvilleNs32) (x w s : ℕ) where
  P : CombinatoricsGraphNs932 x w
  G : Bool → (Fin 4 → CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494
  prop_fld_486 : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → CoreArithmeticNs1946 x w → F}
    {f : (ι → F) → CoreArithmeticNs1946 c w → F} {t : (ι → F) → CoreArithmeticNs1946 (x + 1 - c) w → F},
    (∀ k, LinearRecurrenceNs152 (θ · k)) → (∀ k, LinearRecurrenceNs152 (X · k)) → (∀ k, LinearRecurrenceNs152 (f · k)) → (∀ k, LinearRecurrenceNs152 (t · k)) →
    CoreArithmeticNs3620 D i s fun z => P c v (θ z) (X z) (f z) (t z)
  prop_fld_2324 : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → CoreArithmeticNs1946 x w → F}, (∀ v k, LinearRecurrenceNs152 (X · v k)) → TensorLiouvilleNs122 s fun z => G b (X z)
  prop_fld_2052 : ∀ b X, norm_integral_eq_of_measurable_lem D (G b X) ≤ 2 ^ (2 * s)
  det_eq_lem_342 : ∀ X, CoreArithmeticNs1322 D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma MatrixLinearNs1734.core_arithmetic_eq_lem_3536 (S : MatrixLinearNs1734 D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → CoreArithmeticNs1946 x w → F}
    (h : ∀ v k, LinearRecurrenceNs152 (X · v k)) : CoreArithmeticNs3620 D i s fun z => S.G b (X z) :=
  ⟨S.prop_fld_2324 b h, fun z => ⟨(S.det_eq_lem_342 (X z)).tensor_liouville_eq_lem (some b), S.prop_fld_2052 b (X z)⟩⟩

lemma supp_coeff_sum_mem_lem_26 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → ConvexMeasureNs1494)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_exists_lem_210]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [core_arithmetic_eq_zero_lem_194 (h y hy), one_mul]

lemma sum_eq_lem_986 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → ConvexMeasureNs1494) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (supp_coeff_sum_mem_lem_26 e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (supp_coeff_sum_mem_lem_26 e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (supp_coeff_sum_mem_lem_26 e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => supp_coeff_sum_mem_lem_26 e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma sum_eq_lem_1774 {α : Type} [Fintype α] (H : α → α → α → α → ConvexMeasureNs1494) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : CoreArithmeticNs1946 c w ↪ CoreArithmeticNs1946 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def polynomial_rings_prop_lem_12 (c : Fin (x + 1)) : CoreArithmeticNs1946 (x + 1 - c) w ↪ CoreArithmeticNs1946 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma core_arithmetic_exists_lem_156 {c : Fin (x + 1)} {q : CoreArithmeticNs1946 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma core_arithmetic_exists_lem_1312 {c : Fin (x + 1)} {q : CoreArithmeticNs1946 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, polynomial_rings_prop_lem_12 c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma core_arithmetic_eq_lem_1482 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, LinearRecurrenceNs152 (f · k)) (b) :
    LinearRecurrenceNs152 fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => hf _) fun _ => Comp.LinearRecurrenceNs152.const 0

theorem core_arithmetic_eq_lem_15290 (h : CoreArithmeticNs2110 D i p x w s) : Nonempty (MatrixLinearNs1734 D i p x w s) := by
  obtain ⟨A, G, hA, hG, h_step_hyp_12108, h_step_hyp_55716, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (polynomial_rings_prop_lem_12 c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    prop_fld_486 := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => CoreArithmeticNs3620.comp ⟨hA c v, h_step_hyp_12108 c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact core_arithmetic_eq_lem_1482 (lo c) hf j
      · exact core_arithmetic_eq_lem_1482 (polynomial_rings_prop_lem_12 c) ht j
    prop_fld_2324 := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    prop_fld_2052 := fun b X => h_step_hyp_55716 b _
    det_eq_lem_342 := fun X => ?_ }⟩
  refine (congrArg₂ (CoreArithmeticNs1322 D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (CoreArithmeticNs1946 (x + 1) w → F) → (CoreArithmeticNs1946 (x + 1) w → F) → (CoreArithmeticNs1946 (x + 1) w → F) → (CoreArithmeticNs1946 (x + 1) w → F) → ConvexMeasureNs1494 :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, polynomial_rings_prop_lem_12 c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : CoreArithmeticNs1946 (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (core_arithmetic_exists_lem_156 hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : CoreArithmeticNs1946 (x + 1) w, (¬ ∃ r, polynomial_rings_prop_lem_12 c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (core_arithmetic_exists_lem_1312 hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((sum_eq_lem_986 (lo c) (polynomial_rings_prop_lem_12 c) H hs).symm.trans (sum_eq_lem_1774 H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
