module

public import Proofs.Finset.FinsetCardOption10
public import Proofs.Finset.FinsetCardSum9

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AuxNs841} {J AuxStruct224 : Type} [Fintype J] [Fintype AuxStruct224] (A : AuxNs4452 x w)

def sumProdDef_14 (D i : ℕ) (p : AuxNs841) : Prop := ∀ (y : Bool → aux_sym_5109 x w → F) t,
  AuxNs2322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, aux_sym_294 (aux_sym_10362 a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev aux_sym_140 (b : Bool) : aux_sym_604 x w ⊕ AuxStruct242 x w := .inl (.inl (.inl (.inl b)))
def aux_sym_5369 (c : J → Bool ⊕ AuxStruct224 → F) (y : J → aux_sym_5109 x w → F) (t : J → Bool × aux_sym_5109 x w → F) (v : J → aux_sym_604 x w ⊕ AuxStruct242 x w → F) : aux_sym_7418 :=
  aux_sym_294 (aux_sym_1152 c) * (aux_sym_294 (∀ j, v j = v (aux_sym_8561 c j)) *
    ∏ j, aux_decl_26 A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_eq_lem_34 {R : Type} {a : Bool ⊕ R → F} (h : aux_sym_6589 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : optionDef_97, aux_sym_294 ((fun c => if st = some c then 1 else 0) = k) * aux_sym_294 (aux_sym_10362 a st) =
      (aux_sym_294 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : aux_sym_7418) := by
  obtain ⟨s, hs⟩ : ∃ s : optionDef_97, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [aux_sym_6589, sum_eq_lem_243, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, aux_sym_10362 a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← aux_eq_lem_4920 (hs c), aux_eq_lem_3674]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, aux_sym_9302]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (aux_sym_294 (_ = s)), sum_eq_lem_921]

lemma aux_lem_5034 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_14 A D i p) (y y' : aux_sym_5109 x w → F) (t t' : Bool × aux_sym_5109 x w → F) :
    AuxNs408 D i p 1 0 (fun _ : Unit => aux_sym_294 (y = y') * aux_sym_7938 t * aux_sym_7938 t')
      (fun _ (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * aux_sym_7938 t'))
      fun _ v c => if v (aux_sym_140 c) = 1 then 1 else 0 := by
  refine (aux_lem_274 (m' := 0) (AuxNs408.aux_sym_62 fun _ : Unit => h2 (cond · y' y) t) (fun _ => aux_sym_7938 t') (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2)
    fun _ => by simpa [aux_sym_7938] using aux_le_lem_3759 _).congr (fun _ => by simp only [aux_sym_7938, ← aux_eq_lem_2442, cond]; ring) fun _ k => ?_
  simp only [aux_sym_10983, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset optionDef_97))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_eq_lem_34 (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma aux_eq_zero_lem_1795 (t : Bool × aux_sym_5109 x w → F) : AuxNs408 D i p 1 0 (fun _ : Unit => aux_sym_7938 t)
    (fun _ (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) => aux_sym_294 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * aux_sym_7938 t)
    fun _ v c => if v (aux_sym_140 c) = 1 then 1 else 0 := by
  refine ((AuxNs408.const (f := fun _ : Unit => aux_sym_7938 t) (m := 0) (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2)
    fun _ => by simpa [aux_sym_7938] using aux_le_lem_3759 _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : aux_sym_604 x w ⊕ AuxStruct242 x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (aux_sym_294 (_ = (0 : aux_sym_604 x w ⊕ AuxStruct242 x w → F))), sum_eq_lem_921]
  simp

lemma aux_lem_7422 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_14 A D i p) (c : J → Bool ⊕ AuxStruct224 → F) (y : J → aux_sym_5109 x w → F)
    (t : J → Bool × aux_sym_5109 x w → F) :
    AuxNs408 D i p (card J) 0 (fun _ : Unit => aux_sym_294 (aux_sym_1152 c ∧ ∀ i j, auxDef_73 c i j → ∀ k, y i k = y j k) * ∏ j, aux_sym_7938 (t j))
      (fun _ => aux_sym_5369 A c y t) fun _ v b => wt fun j => v j (aux_sym_140 b) * c j (.inl false) := by
  by_cases aux_sym_6589 : aux_sym_1152 c
  swap
  · exact aux_lem_527 (fun _ => by simp [aux_sym_6589]) fun _ _ => by simp [aux_sym_5369, aux_sym_6589]
  have h := aux_lem_11034 c aux_sym_6589
  let f := fun j (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) => aux_decl_26 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => aux_sym_294 (c j (.inl true) = 1 → ∀ k, y j k = y (aux_sym_8561 c j) k) * aux_sym_7938 (t j)
  have one : ∀ j : {j // aux_sym_96 c j}, AuxNs408 D i p 1 0 (fun _ : Unit => g j * if aux_sym_8561 c j = j then 1 else g (aux_sym_8561 c j))
      (fun _ v => f j v * if aux_sym_8561 c j = j then 1 else f (aux_sym_8561 c j) v)
      fun _ v b => if v (aux_sym_140 b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : aux_sym_8561 c j = j
    · simpa only [f, g, aux_decl_26, n, aux_ne_lem_105 h n, ite_true, ite_false, mul_one, false_imp_iff, aux_eq_lem_14101, one_mul]
        using aux_eq_zero_lem_1795 (t j)
    · have k := aux_ne_lem_133 h n a
      refine (aux_lem_5034 h0 h1 h2 (y j) (y (aux_sym_8561 c j)) (t j) (t (aux_sym_8561 c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (aux_sym_8561 c j) <;> simp [e]
      · simp only [f, aux_decl_26, n, k, ite_true, ite_false]
  refine aux_lem_22596 (n := fun _ v b => ∑ j : {j // aux_sym_96 c j}, if v j (aux_sym_140 b) = 1 then 1 else 0)
    (((AuxNs408.aux_decl_100 one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [aux_eq_lem_4920 (and_iff_right aux_sym_6589), aux_iff_lem_1375 h, ← prod_eq_lem_128, ← prod_mul_distrib, prod_pair (aux_iff_lem_1931 h)]
  · simp only [aux_sym_5369, aux_sym_6589, aux_eq_lem_14101, one_mul]
    exact sum_prod_eq_lem_11 (aux_iff_lem_1931 h) (fun v : {j // aux_sym_96 c j} → aux_sym_604 x w ⊕ AuxStruct242 x w → F =>
      aux_sym_294 ((fun b => ∑ j, if v j (aux_sym_140 b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (aux_decl_429 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (aux_sym_96 c)) (by simp) fun j => if v j (aux_sym_140 b) = 1 then 1 else 0, sum_filter,
      sum_eq_lem_243]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (aux_sym_140 b) = 1
    · have := not_not.1 fun o => aux_lem_202.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, aux_sym_96, this]
    · simp [aux_lem_202.1 a]

end
end aux_sym_4249.AuxNs385.AuxNs5553
