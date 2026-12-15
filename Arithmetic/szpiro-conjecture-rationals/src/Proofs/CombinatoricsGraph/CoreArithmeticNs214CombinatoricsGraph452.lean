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
variable {D X Λ C MatrixLinearNs1324 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option MatrixLinearNs1324)) (op : X → C → (Λ → W) → ConvexMeasureNs1494)

def combinatoricsGraphDef_452 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma combinatorics_graph_lt_lem_580 (k : D) (b : Bool) (o : X) : combinatoricsGraphDef_452 π k b (combinatorics_graph_eq_lem_5482 π k b o) = o := by cases b <;> simp [combinatoricsGraphDef_452, combinatorics_graph_eq_lem_5482]
lemma combinatorics_graph_lt_lem_136 (k : D) (b : Bool) (v : X) : combinatorics_graph_eq_lem_5482 π k b (combinatoricsGraphDef_452 π k b v) = v := by cases b <;> simp [combinatoricsGraphDef_452, combinatorics_graph_eq_lem_5482]

def IsCombinatoricsGraphLtPred6 (MatrixLinearNs1324 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (MatrixLinearNs1324 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, combinatoricsGraphDef_452 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def IsCombinatoricsGraphLtPred24 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → ConvexMeasureNs1494 :=
  if i.2.2 < t then fun w => propIndicator (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def combinatoricsGraphDef_212 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (MatrixLinearNs1324 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => IsCombinatoricsGraphLtPred6 π MatrixLinearNs1324 v i (m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v))
def IsCombinatoricsGraphIffPred28 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → ConvexMeasureNs1494 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => IsCombinatoricsGraphLtPred24 cl W i (m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v))

lemma combinatorics_graph_iff_lem_208 (v i) (t : D × X × Fin z) (b : Bool) : combinatoricsGraphDef_212 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (combinatorics_graph_eq_lem_5482 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6, combinatorics_graph_lt_lem_580, h]⟩
  rcases i with i | i
  · simp [combinatoricsGraphDef_212] at h
  · simp only [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [combinatorics_graph_lt_lem_136]⟩

lemma combinatorics_graph_iff_lem_142 (t : D × X × Fin z) :
    (∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((combinatorics_graph_iff_lem_208 ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((combinatorics_graph_iff_lem_208 ..).1 e).1⟩

lemma combinatorics_graph_exists_lem_378 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), combinatoricsGraphDef_212 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b))) := by
  rw [combinatorics_graph_iff_lem_142]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (combinatorics_graph_iff_lem_208 ..).2 ⟨h, rfl⟩, fun p hp => ((combinatorics_graph_iff_lem_208 ..).1 hp).2⟩

lemma combinatorics_graph_eq_lem_6246 {o : MatrixLinearNs1324} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), combinatoricsGraphDef_212 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [combinatoricsGraphDef_212] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [combinatoricsGraphDef_212] using hq)
    rfl
  · simp [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma card_sum_le_lem_116 : ∑ v, absDef (fun i : D × Bool × Fin z => i.2.2 < m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [sum_eq_lem_1042]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (combinatoricsGraphDef_452 π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [card_le_lem_1030, Fin.card_filter_val_lt]; exact min_le_right ..

lemma matrix_linear_prop_of_poly_inj_lem : absDef (fun p : X × _ => combinatoricsGraphDef_212 (z := z) π m st p.1 p.2 ≠ none) +
    absDef (fun p : X × _ => IsCombinatoricsGraphIffPred28 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (absDef (st v · ≠ none) + absDef (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := card_sum_le_lem_116 (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (absDef (st v · ≠ none) + absDef (op v · ≠ 1)))).trans (by omega))
  simp only [sum_eq_lem_1042 (α := X), core_arithmetic_eq_lem_20748, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (inj_sum_prod_exists_lem (by simp [combinatoricsGraphDef_212]))
    (inj_sum_prod_exists_lem fun j => mt fun e => ?_)) (add_le_add (inj_sum_prod_exists_lem (by simp [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6])) (inj_sum_prod_exists_lem fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [IsCombinatoricsGraphIffPred28, Sum.elim_inl, e]
  rfl

lemma sum_exists_lem_94 : absDef (fun p : X × _ => ∃ t, combinatoricsGraphDef_212 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (card_sum_le_lem_116 (z := z) π m)
  simp only [sum_eq_lem_1042 (α := X), core_arithmetic_eq_lem_20748]
  exact sum_le_sum fun v _ => (add_le_add ((inj_sum_prod_exists_lem (by simp [combinatoricsGraphDef_212])).trans_eq core_arithmetic_exists_lem_992) le_rfl).trans
    ((zero_add _).trans_le (inj_sum_prod_exists_lem (by simp +contextual [combinatoricsGraphDef_212, IsCombinatoricsGraphLtPred6])))

variable [Fintype W] [Zero W]
lemma abs_exists_lem_108 (x : MatrixLinearNs1324 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (combinatoricsGraphDef_212 π m st v i) (w i)) * ∏ c, IsCombinatoricsGraphIffPred28 π cl m op v c w =
      ∑ w, propIndicator (∀ i, IsSaturated x (st v i) (w i)) * (∏ c, op v c w) *
        propIndicator (∀ k b (j : Fin z), j < m k (combinatoricsGraphDef_452 π k b v) → w (cl k b j) = y (k, combinatoricsGraphDef_452 π k b v, j)) := by
  have e1 : ∀ s w, IsSaturated (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturated x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturated (Sum.elim x fun t : _ × Bool => y t.1) (IsCombinatoricsGraphLtPred6 π MatrixLinearNs1324 v i t) w ↔
      w = if i.2.2 < t then y (i.1, combinatoricsGraphDef_452 π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold IsCombinatoricsGraphLtPred6
    split_ifs <;> rfl
  rw [sum_eq_lem_2580]
  refine sum_congr rfl fun w _ => ?_
  have matrix_linear_eq_lem_9940 : ∀ (g : D × Bool × Fin z → W) (f : _ → ConvexMeasureNs1494), ∑ u : _ → W, propIndicator (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_exists_lem_338]
  simp only [Sum.forall, combinatoricsGraphDef_212, IsCombinatoricsGraphIffPred28, Sum.elim_inl, Sum.elim_inr, e1, e2, ← tensor_liouville_eq_zero_lem_10, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, matrix_linear_eq_lem_9940]
  refine congrArg _ (congrArg _ ?_)
  rw [core_arithmetic_eq_lem_7614 (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (combinatoricsGraphDef_452 π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, combinatoricsGraphDef_452 π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_eq_lem_438]
  refine prod_congr rfl fun i _ => ?_
  unfold IsCombinatoricsGraphLtPred24
  split_ifs with e <;> simp [e]

lemma combinatorics_graph_eq_zero_of_sum_lem_14 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (propIndicator ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (combinatoricsGraphDef_452 π k b v) → a v (cl k b j) = y (k, combinatoricsGraphDef_452 π k b v, j)) : ConvexMeasureNs1494) =
      propIndicator (∀ k o (j : Fin z), j < m k o → a (combinatorics_graph_eq_lem_5482 π k false o) (cl k false j) = a (combinatorics_graph_eq_lem_5482 π k true o) (cl k true j)) := by
  refine sum_eq_lem_2162 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (combinatorics_graph_eq_lem_5482 π k b o) k b j (by rwa [combinatorics_graph_lt_lem_580])
    rw [k, k, combinatorics_graph_lt_lem_580, combinatorics_graph_lt_lem_580]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [combinatorics_graph_lt_lem_136] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value_2 (x : MatrixLinearNs1324 → W) :
    ∑ a : X → Λ → W, (∏ v, propIndicator (∀ i, IsSaturated x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      propIndicator (∀ k o (j : Fin z), j < m k o → a (combinatorics_graph_eq_lem_5482 π k false o) (cl k false j) = a (combinatorics_graph_eq_lem_5482 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, propIndicator (∀ t, (∀ b v i, combinatoricsGraphDef_212 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, propIndicator (∀ i, IsSaturated (Sum.elim x fun t => y t.1) (combinatoricsGraphDef_212 π m st v i) (w i)) *
        ∏ c, IsCombinatoricsGraphIffPred28 π cl m op v c w := by
  simp only [abs_exists_lem_108, combinatorics_graph_iff_lem_142, ← sum_prod_eq_lem_138, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← combinatorics_graph_eq_zero_of_sum_lem_14, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => propIndicator _), prod_eq_lem_438, mul_left_comm, tensor_liouville_eq_zero_lem_10]

end CombinatoricsGraphNs314

lemma sum_le_lem_1442 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have linear_recurrence_eq_lem_486 : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at linear_recurrence_eq_lem_486
  exact_mod_cast linear_recurrence_eq_lem_486

lemma CoreArithmeticNs16.combinatorics_graph_prop_lem_1000 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : CoreArithmeticNs16 m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    CoreArithmeticNs2546 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @tensor_liouville_eq_lem_548 Val.witt_subspace_exists_lem_2 _ _ _ _ c h2⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
