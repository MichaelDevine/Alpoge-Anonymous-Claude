module

public import Proofs.CoreArithmetic.CoreArithmeticNs214TensorLiouvilleLt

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

lemma combinatorics_graph_eq_zero_lem_624 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : tensorLiouvilleDef_16 act g b = 0 := by
  rw [tensorLiouvilleDef_16, core_arithmetic_eq_zero_lem_742, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma combinatorics_graph_eq_of_sum_lem_46 (act : Prop) (g : tensorLiouvilleDef_140 → ConvexMeasureNs1494) (s : tensorLiouvilleDef_140) : (if act then g s else propIndicator (s = none)) =
    ∑ b : Bool ⊕ Unit → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * tensorLiouvilleDef_16 act g b := by
  have two : ∀ Φ : (Unit → F) → ConvexMeasureNs1494, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_eq_lem_2580]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_exists_lem_338]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [tensorLiouvilleDef_16, IsCombinatoricsGraphIffPred32, ha, combinatoricsGraphDef_516, Fintype.prod_sum_type, tensor_liouville_eq_lem_104]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : CoreArithmeticNs2594}

abbrev UniformBounds (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def IsCombinatoricsGraphLtPred12 (β ld r : ℕ) (b : UniformBounds z H → F) (i : UniformBounds z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2) else 0
def IsCombinatoricsGraphLePred68 (r : ℕ) (b : UniformBounds z H → F) : ℕ := absDef fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma combinatorics_graph_le_lem_1486 (T : Type) [Fintype T] : absDef (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : absDef (fun i : Fin z => i < r) ≤ r := by simp [card_le_lem_1030, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [sum_eq_lem_294, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma sum_le_lem_976 (b : UniformBounds z H → F) : IsCombinatoricsGraphLePred68 r b ≤ r * card H * 2 :=
  (inj_sum_prod_exists_lem fun _ h => h.1).trans ((combinatorics_graph_le_lem_1486 Bool).trans_eq (by simp))

lemma sum_le_lem_454 (b : UniformBounds z H → F) :
    ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * IsCombinatoricsGraphLePred68 r b := by
  have e : ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i = ∑ p : (Fin z × H) × Bool, IsCombinatoricsGraphLtPred12 β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, IsCombinatoricsGraphLtPred12 β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((combinatorics_graph_le_lem_1486 (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [sum_eq_lem_294, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [IsCombinatoricsGraphLtPred12]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [IsCombinatoricsGraphLePred68, sum_eq_lem_294, mul_sum]
    exact sum_congr rfl fun p _ => by simp [IsCombinatoricsGraphLtPred12, combinatoricsGraphDef_516, combinatoricsGraphDef_360]

lemma sum_le_lem_476 (b : UniformBounds z H → F) : ∑ i, IsCombinatoricsGraphLtPred12 β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (sum_le_lem_454 b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_lem_976 b)) _).trans_eq (by ring))

def core_arithmetic_eq_lem_258 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma abs_exists_lem_70 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, combinatoricsGraphDef_280 fl (core_arithmetic_eq_lem_258 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [combinatoricsGraphDef_280, core_arithmetic_eq_lem_258]⟩]

def IsAbsSumProdNeZeroPred (fl : G → Equiv.Perm H) (A : IsLogSumNeZeroPred6 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : tensorLiouvilleDef_140) : ConvexMeasureNs1494 :=
  ∑ θ : H × G → Fin (combinatoricsGraphDef_360 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (core_arithmetic_eq_lem_258 fl v q.1) q.2)

def schemes_curves_prop_lem_1272 (r : ℕ) (b : UniformBounds z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBounds z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ IsCombinatoricsGraphIffPred32 fun t => b (j, t)

lemma combinatorics_graph_le_lem_1092 (b : UniformBounds z H → F) : absDef (schemes_curves_prop_lem_1272 r b) ≤ 1 + r * card H := by
  rw [sum_eq_lem_294, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← sum_eq_lem_294 fun j => schemes_curves_prop_lem_1272 r b (some j)]
  refine (core_arithmetic_le_lem_2048 (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using combinatorics_graph_le_lem_1486 (z := z) (H := H) (r := r) Unit

lemma combinatorics_graph_ne_lem_26 (b : UniformBounds z H → F) : (∀ i, ¬ schemes_curves_prop_lem_1272 r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → IsCombinatoricsGraphIffPred32 fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, schemes_curves_prop_lem_1272, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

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
  obtain ⟨h1, h2, h3⟩ := CoreArithmeticNs1002.guard (sum_prod_eq_lem_56 (Λ := Λ) (core_arithmetic_eq_lem_258 fl) (abs_exists_lem_70 fl) (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1)
    (fun i => combinatoricsGraphDef_360 (card H) β ld (combinatoricsGraphDef_516 i.2)) (fun i v w => A i.1.2 (combinatoricsGraphDef_516 i.2) v fun l => w (l.map (matrix_linear_eq_lem_2250 v i.1) id))
    (fun i v => CoreArithmeticNs2594.comp (hA ..) _) (wd := IsCombinatoricsGraphLtPred12 β ld r b) (fun i => by rw [IsCombinatoricsGraphLtPred12]; congr) rfl hz) (schemes_curves_prop_lem_1272 r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have linear_recurrence_eq_lem_486 : absDef (fun i : UniformBounds z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (inj_sum_prod_exists_lem fun _ h => h.1).trans ((combinatorics_graph_le_lem_1486 _).trans_eq (by simp))
    have linear_recurrence_eq_lem_500 := Nat.mul_le_mul_left (card H * card G) (sum_le_lem_476 (β := β) (ld := ld) (r := r) b)
    have linear_recurrence_eq_lem_320 := combinatorics_graph_le_lem_1092 (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (matrix_linear_eq_lem_2250 v j) id l)) = Sum.elim (fun t => x v (matrix_linear_eq_lem_2250 v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [tensorLiouvilleDef_16, prod_mul_distrib, prod_eq_lem_438, combinatorics_graph_ne_lem_26, e, IsAbsSumProdNeZeroPred, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
