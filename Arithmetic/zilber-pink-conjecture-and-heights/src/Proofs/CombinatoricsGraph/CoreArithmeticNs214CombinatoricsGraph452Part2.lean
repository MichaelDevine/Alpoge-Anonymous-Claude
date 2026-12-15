module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CombinatoricsGraphNs314
variable {D X Λ C MatrixLinearNs1324 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option MatrixLinearNs1324)) (op : X → C → (Λ → W) → ConvexMeasureNs1494)

def combinatoricsGraphDef_452 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma combinatorics_graph_lt_lem_580 (k : D) (b : Bool) (o : X) : combinatoricsGraphDef_452 π k b (combinatorics_graph_eq_lem_5482 π k b o) = o := by
  cases b <;> simp [combinatoricsGraphDef_452, combinatorics_graph_eq_lem_5482]
lemma combinatorics_graph_lt_lem_136 (k : D) (b : Bool) (v : X) : combinatorics_graph_eq_lem_5482 π k b (combinatoricsGraphDef_452 π k b v) = v := by
  cases b <;> simp [combinatoricsGraphDef_452, combinatorics_graph_eq_lem_5482]

def IsCombinatoricsGraphLtPred6 (MatrixLinearNs1324 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (MatrixLinearNs1324 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, combinatoricsGraphDef_452 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def IsCombinatoricsGraphLtPred24 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → ConvexMeasureNs1494 :=
  if i.2.2 < t then fun w => propIndicator (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def combinatoricsGraphDef_212 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (MatrixLinearNs1324 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => IsCombinatoricsGraphLtPred6 π MatrixLinearNs1324 v i (m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v))
def IsCombinatoricsGraphIffPred28 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → ConvexMeasureNs1494 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => IsCombinatoricsGraphLtPred24 cl W i (m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v))

lemma combinatorics_graph_iff_lem_208 (v i) (t : D × X × Fin z) (b : Bool) : combinatoricsGraphDef_212 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (combinatorics_graph_eq_lem_5482 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [combinatorics_graph_lt_lem_136, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [combinatorics_graph_lt_lem_580, h]

lemma combinatorics_graph_iff_lem_142 (t : D × X × Fin z) :
    (∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, combinatorics_graph_iff_lem_208, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma combinatorics_graph_exists_lem_378 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), combinatoricsGraphDef_212 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, combinatorics_graph_iff_lem_208, h]

lemma combinatorics_graph_eq_lem_6246 {o : MatrixLinearNs1324} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), combinatoricsGraphDef_212 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [combinatoricsGraphDef_212, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma card_sum_le_lem_116 :
    ∑ v, absDef (fun i : D × Bool × Fin z => i.2.2 < m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [sum_eq_lem_1042]
  simp only [card_le_lem_1030, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (combinatoricsGraphDef_452 π k true) (m k),
    Equiv.sum_comp (combinatoricsGraphDef_452 π k false) (m k), two_mul]

private lemma convex_measure_eq_lem_30 {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v)) :
    absDef p ≤ ∑ v, absDef (q v) + 2 * ∑ k, ∑ o, m k o :=
  (sum_eq_lem_1042 p).trans_le ((sum_le_sum fun v _ => (core_arithmetic_eq_lem_20748 _).trans_le
    (add_le_add (inj_sum_prod_exists_lem (h1 v)) (inj_sum_prod_exists_lem (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (card_sum_le_lem_116 π m) _))

lemma matrix_linear_prop_of_poly_inj_lem : absDef (fun p : X × _ => combinatoricsGraphDef_212 (z := z) π m st p.1 p.2 ≠ none) +
    absDef (fun p : X × _ => IsCombinatoricsGraphIffPred28 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (absDef (st v · ≠ none) + absDef (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (convex_measure_eq_lem_30 π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (convex_measure_eq_lem_30 π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [combinatoricsGraphDef_212, IsCombinatoricsGraphIffPred28, IsCombinatoricsGraphLtPred6, IsCombinatoricsGraphLtPred24, funext_iff])

lemma sum_exists_lem_94 :
    absDef (fun p : X × _ => ∃ t, combinatoricsGraphDef_212 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (convex_measure_eq_lem_30 π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6])

variable [Fintype W] [Zero W]
lemma abs_exists_lem_108 (x : MatrixLinearNs1324 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (combinatoricsGraphDef_212 π m st v i) (w i)) *
      ∏ c, IsCombinatoricsGraphIffPred28 π cl m op v c w =
      ∑ w, propIndicator (∀ i, IsSaturated x (st v i) (w i)) * (∏ c, op v c w) *
        propIndicator (∀ k b (j : Fin z), j < m k (combinatoricsGraphDef_452 π k b v) → w (cl k b j) = y (k, combinatoricsGraphDef_452 π k b v, j)) := by
  simp only [sum_eq_lem_2580]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (combinatoricsGraphDef_212 π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (combinatoricsGraphDef_452 π n.1 n.2.1 v) then y (n.1, combinatoricsGraphDef_452 π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, IsSaturated x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, combinatoricsGraphDef_212, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [IsCombinatoricsGraphLtPred6]
      split_ifs <;> simp [IsSaturated]
    · rcases st v i with _ | _ | o <;> simp [IsSaturated]
  simp only [hS, ← tensor_liouville_eq_zero_lem_10, mul_assoc, sum_exists_lem_338, Fintype.prod_sum_type]
  simp only [IsCombinatoricsGraphIffPred28, Sum.elim_inl, Sum.elim_inr, IsCombinatoricsGraphLtPred24, ite_apply, Pi.one_apply, ← prod_eq_lem_438,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma combinatorics_graph_eq_zero_of_sum_lem_14 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (propIndicator ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (combinatoricsGraphDef_452 π k b v) → a v (cl k b j) = y (k, combinatoricsGraphDef_452 π k b v, j)) : ConvexMeasureNs1494) =
      propIndicator (∀ k o (j : Fin z), j < m k o →
        a (combinatorics_graph_eq_lem_5482 π k false o) (cl k false j) = a (combinatorics_graph_eq_lem_5482 π k true o) (cl k true j)) := by
  refine sum_eq_lem_2162 (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (combinatorics_graph_eq_lem_5482 π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, combinatorics_graph_lt_lem_580, combinatorics_graph_lt_lem_580] <;> rwa [combinatorics_graph_lt_lem_580]
  · cases b <;> simp only [if_pos hj, combinatorics_graph_lt_lem_136, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, combinatorics_graph_lt_lem_580]
      rwa [combinatorics_graph_lt_lem_580]
    · exact h0 _ hj

lemma value_2 (x : MatrixLinearNs1324 → W) :
    ∑ a : X → Λ → W, (∏ v, propIndicator (∀ i, IsSaturated x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      propIndicator (∀ k o (j : Fin z), j < m k o →
        a (combinatorics_graph_eq_lem_5482 π k false o) (cl k false j) = a (combinatorics_graph_eq_lem_5482 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      propIndicator (∀ t, (∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (combinatoricsGraphDef_212 π m st v i) (w i)) *
        ∏ c, IsCombinatoricsGraphIffPred28 π cl m op v c w := by
  simp only [abs_exists_lem_108, combinatorics_graph_iff_lem_142, ← sum_prod_eq_lem_138, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, prod_eq_lem_438]
  rw [← combinatorics_graph_eq_zero_of_sum_lem_14 π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← tensor_liouville_eq_zero_lem_10]
  ring

end CombinatoricsGraphNs314

lemma sum_le_lem_1442 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma CoreArithmeticNs16.combinatorics_graph_prop_lem_1000 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : CoreArithmeticNs16 m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    CoreArithmeticNs2546 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    tensor_liouville_eq_lem_548 (V₀ := Val.witt_subspace_exists_lem_2) c h2⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
