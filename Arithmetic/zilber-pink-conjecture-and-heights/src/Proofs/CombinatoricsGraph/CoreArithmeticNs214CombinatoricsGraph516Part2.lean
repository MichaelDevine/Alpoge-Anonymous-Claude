module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214TensorLiouvilleLt

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander

def combinatoricsGraphDef_516 : Bool ⊕ Unit → tensorLiouvilleDef_140 := Sum.elim some fun _ => none
def IsCombinatoricsGraphIffPred32 (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def tensorLiouvilleDef_16 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) (b : Bool ⊕ Unit → F) : ConvexMeasureNs1494 :=
  propIndicator ((act → IsCombinatoricsGraphIffPred32 b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (combinatoricsGraphDef_516 t) else 1

private lemma combinatorics_graph_eq_lem_6118 {act : Prop} (ha : act) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : tensorLiouvilleDef_16 act g b = g (combinatoricsGraphDef_516 s) := by
  unfold tensorLiouvilleDef_16
  rw [core_arithmetic_eq_zero_lem_194 ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma combinatorics_graph_eq_zero_lem_246 {act : Prop} (ha : act) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : tensorLiouvilleDef_16 act g b = 0 := by
  unfold tensorLiouvilleDef_16
  rw [core_arithmetic_eq_zero_lem_742, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma combinatorics_graph_eq_lem_2538 {act : Prop} (ha : ¬ act) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : tensorLiouvilleDef_16 act g b = 1 := by
  unfold tensorLiouvilleDef_16
  rw [core_arithmetic_eq_zero_lem_194 ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma combinatorics_graph_eq_zero_lem_540 {act : Prop} (ha : ¬ act) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : tensorLiouvilleDef_16 act g b = 0 := by
  unfold tensorLiouvilleDef_16
  rw [core_arithmetic_eq_zero_lem_742 fun h => h.2 ha t hb, zero_mul]

private lemma combinatorics_graph_eq_zero_lem_274 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : tensorLiouvilleDef_16 act g b = 0 := by
  unfold tensorLiouvilleDef_16
  rw [core_arithmetic_eq_zero_lem_742, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma combinatorics_graph_eq_zero_lem_624 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : tensorLiouvilleDef_16 act g b = 0 := by
  exact combinatorics_graph_eq_zero_lem_274 act g (by simp) h0 h1

lemma combinatorics_graph_eq_of_sum_lem_46 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) (s : tensorLiouvilleDef_140) : (if act then g s else propIndicator (s = none)) =
    ∑ b : Bool ⊕ Unit → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * tensorLiouvilleDef_16 act g b := by
  rw [sum_eq_lem_2580]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (propIndicator (∀ c, u c = propIndicator (s = some c)) : ConvexMeasureNs1494) = propIndicator (u = fun c => propIndicator (s = some c))
    from fun u => core_arithmetic_eq_lem_7614 funext_iff.symm, ← mul_sum, sum_exists_lem_338]
  have matrix_linear_le_lem_662 : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ matrix_linear_le_lem_662 fun v core_arithmetic_eq_lem_15176 => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact core_arithmetic_eq_lem_15176.1 (funext fun u => by cases u; exact h)
    · exact core_arithmetic_eq_lem_15176.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [combinatorics_graph_eq_zero_lem_246 ha g (by rintro ((_ | _) | _) <;> simp [propIndicator]),
      combinatorics_graph_eq_lem_6118 ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [propIndicator]), zero_add]
    simp [ha, combinatoricsGraphDef_516]
  · rw [combinatorics_graph_eq_lem_6118 ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [propIndicator]),
      combinatorics_graph_eq_zero_lem_274 act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [propIndicator]) (by simp), add_zero]
    simp [ha, combinatoricsGraphDef_516]
  · rw [combinatorics_graph_eq_lem_2538 ha g (by rintro ((_ | _) | _) <;> simp [propIndicator]),
      combinatorics_graph_eq_zero_lem_540 ha g (.inr ()) (by simp), add_zero]
    simp [ha, propIndicator]
  · rw [combinatorics_graph_eq_zero_lem_540 ha g (.inl c) (by simp [propIndicator]), combinatorics_graph_eq_zero_lem_540 ha g (.inl c) (by simp [propIndicator]), add_zero]
    simp [ha, propIndicator]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : CoreArithmeticNs2594}

abbrev UniformBounds (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def IsCombinatoricsGraphLtPred12 (β ld r : ℕ) (b : UniformBounds z H → F) (i : UniformBounds z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2) else 0
def IsCombinatoricsGraphLePred68 (r : ℕ) (b : UniformBounds z H → F) : ℕ := absDef fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma abs_le_lem_1590 : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma combinatorics_graph_le_lem_1486 (T : Type) [Fintype T] : absDef (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold absDef
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact abs_le_lem_1590

lemma sum_le_lem_976 (b : UniformBounds z H → F) : IsCombinatoricsGraphLePred68 r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((combinatorics_graph_le_lem_1486 (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma sum_le_lem_454 (b : UniformBounds z H → F) :
    ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * IsCombinatoricsGraphLePred68 r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, IsCombinatoricsGraphLtPred12 β ld r b (j, .inl c) = 2 * β * card H * IsCombinatoricsGraphLePred68 r b := by
    rw [← Fintype.sum_prod_type', IsCombinatoricsGraphLePred68, absDef, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold IsCombinatoricsGraphLtPred12
    split_ifs <;> simp [combinatoricsGraphDef_516, combinatoricsGraphDef_360]
  have hB : ∑ j : Fin z × H, IsCombinatoricsGraphLtPred12 β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold IsCombinatoricsGraphLtPred12; split_ifs <;> simp_all [combinatoricsGraphDef_516, combinatoricsGraphDef_360]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact abs_le_lem_1590
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma sum_le_lem_476 (b : UniformBounds z H → F) : ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := sum_le_lem_454 b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact sum_le_lem_976 b
    _ = _ := by ring

def core_arithmetic_eq_lem_258 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma abs_exists_lem_70 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, combinatoricsGraphDef_280 fl (core_arithmetic_eq_lem_258 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [combinatoricsGraphDef_280, core_arithmetic_eq_lem_258]⟩

def IsAbsSumProdNeZeroPred (fl : G → Equiv.Perm H) (A : IsLogSumNeZeroPred6 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : tensorLiouvilleDef_140) : ConvexMeasureNs1494 :=
  ∑ θ : H × G → Fin (combinatoricsGraphDef_360 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (core_arithmetic_eq_lem_258 fl v q.1) q.2)

def schemes_curves_prop_lem_1272 (r : ℕ) (b : UniformBounds z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsCombinatoricsGraphIffPred32 fun t => b (j, t)

lemma combinatorics_graph_le_lem_1092 (b : UniformBounds z H → F) : absDef (schemes_curves_prop_lem_1272 r b) ≤ 1 + r * card H := by
  unfold absDef
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if schemes_curves_prop_lem_1272 r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact abs_le_lem_1590
  have h1 : (if schemes_curves_prop_lem_1272 r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma combinatorics_graph_ne_lem_26 (b : UniformBounds z H → F) : (∀ i, ¬ schemes_curves_prop_lem_1272 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsCombinatoricsGraphIffPred32 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [schemes_curves_prop_lem_1272, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

variable [Fact (2 ≤ z)]
def combinatoricsGraphDef_530 (fl : G → Equiv.Perm H) (A : H → IsLogSumNeZeroPred6 𝓦.W H G β ld) (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBounds z H → F) (v : H) (c : UniformBounds z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → ConvexMeasureNs1494 :=
  c.elim (fun i => coreArithmeticDef_592 (core_arithmetic_eq_lem_258 fl) (fun v w => A i.1.2 (combinatoricsGraphDef_516 i.2) v fun l => w (l.map (matrix_linear_eq_lem_2250 v i.1) id))
    (i.1.1 < r ∧ b i = 1) (IsTensorLiouvilleLtPred (IsCombinatoricsGraphLtPred12 β ld r b) i) v) fun i _ => propIndicator (¬ schemes_curves_prop_lem_1272 r b i)

lemma sum_prod_lt_lem_2 [Nonempty H] (fl : G → Equiv.Perm H) (A : H → IsLogSumNeZeroPred6 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.ArtinGaloisNs1958 _ (A q s v))
    (matrix_linear_eq_lem_2250 : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBounds z H → F) (hz : ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i ≤ z) :
    CoreArithmeticNs1002 (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (combinatoricsGraphDef_280 fl)
      (fun _ => ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i)
      (fun x => ∏ j : Fin z × H, tensorLiouvilleDef_16 (j.1 < r) (IsAbsSumProdNeZeroPred fl (A j.2) fun v t => x v (matrix_linear_eq_lem_2250 v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, combinatoricsGraphDef_280 fl s.1 c = v) ∧ s.2 < ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i)
      (combinatoricsGraphDef_530 fl A matrix_linear_eq_lem_2250 r b) := by
  obtain ⟨h1, h2, h3⟩ := CoreArithmeticNs1002.guard (sum_prod_eq_lem_56 (core_arithmetic_eq_lem_258 fl) (abs_exists_lem_70 fl) (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1)
    (fun i => combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2)) (fun i v w => A i.1.2 (combinatoricsGraphDef_516 i.2) v fun l => w (l.map (matrix_linear_eq_lem_2250 v i.1) id))
    (fun i v => CoreArithmeticNs2594.comp (hA _ _ v) _) (wd := IsCombinatoricsGraphLtPred12 β ld r b) (fun i => by unfold IsCombinatoricsGraphLtPred12; split_ifs <;> rfl) rfl hz) (schemes_curves_prop_lem_1272 r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := sum_le_lem_476 (β := β) (ld := ld) (r := r) b
    have e2 : absDef (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((combinatorics_graph_le_lem_1486 (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold absDef
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_1092 (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [tensorLiouvilleDef_16, prod_mul_distrib, prod_eq_lem_438]
    rw [← combinatorics_graph_ne_lem_26, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold IsAbsSumProdNeZeroPred
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
