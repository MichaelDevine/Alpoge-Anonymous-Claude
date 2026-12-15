module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2606SumEq2472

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
  ⟨S.prop_fld_2324 b h, fun z => ⟨(S.det_eq_lem_342 (X z)).tensor_liouville_eq_lem (some b), S.prop_fld_2052 ..⟩⟩

lemma supp_coeff_sum_mem_lem_26 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → ConvexMeasureNs1494)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_exists_lem_210]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [core_arithmetic_eq_zero_lem_194 (h y q), one_mul]

lemma sum_eq_lem_986 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → ConvexMeasureNs1494) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → ConvexMeasureNs1494}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (supp_coeff_sum_mem_lem_26 e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (supp_coeff_sum_mem_lem_26 e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (supp_coeff_sum_mem_lem_26 e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => supp_coeff_sum_mem_lem_26 e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_eq_lem_1774 {α : Type} [Fintype α] (H : α → α → α → α → ConvexMeasureNs1494) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : CoreArithmeticNs1946 c w ↪ CoreArithmeticNs1946 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def polynomial_rings_prop_lem_12 (c : Fin (x + 1)) : CoreArithmeticNs1946 (x + 1 - c) w ↪ CoreArithmeticNs1946 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma core_arithmetic_exists_lem_156 {c : Fin (x + 1)} {q : CoreArithmeticNs1946 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma core_arithmetic_exists_lem_1312 {c : Fin (x + 1)} {q : CoreArithmeticNs1946 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, polynomial_rings_prop_lem_12 c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma core_arithmetic_eq_lem_1482 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, LinearRecurrenceNs152 (f · k)) (b) :
    LinearRecurrenceNs152 fun z => Function.extend e (f z) 0 b := LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => hf _) fun _ => .const _

theorem core_arithmetic_eq_lem_15290 (h : CoreArithmeticNs2110 D i p x w s) : Nonempty (MatrixLinearNs1734 D i p x w s) := by
  obtain ⟨A, G, hA, hG, norm_le_lem, h_le_hyp_672, -, supp, det_eq_lem_342⟩ := h
  let A' := fun c v θ X (f t : CoreArithmeticNs1946 (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt core_arithmetic_exists_lem_156 hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, polynomial_rings_prop_lem_12 c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt core_arithmetic_exists_lem_1312 hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (polynomial_rings_prop_lem_12 c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => CoreArithmeticNs3620.comp ⟨hA c v, norm_le_lem c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => h_le_hyp_672 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, core_arithmetic_eq_lem_1482 _ h3 k, core_arithmetic_eq_lem_1482 _ h4 k]
  have := det_eq_lem_342 fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (tensorLiouvilleDef_30 v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × CoreArithmeticNs1946 (x + 1) w => u (tensorLiouvilleDef_30 v q.1) q.2) =
        fun q => cond q.1 (u (tensorLiouvilleDef_30 v true)) (u (tensorLiouvilleDef_30 v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_eq_lem_1774 fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_eq_lem_986 (lo c) (polynomial_rings_prop_lem_12 c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
