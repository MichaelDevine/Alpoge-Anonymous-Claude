module

public import Proofs.Topology.FilterLogFinsetLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : AuxNs6751 B}

theorem aux_eq_lem_8561 (t : AuxNs5457 D Z' W') {S : AuxStruct302 B Z' W' V X'} {T : AuxStruct302 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : AuxNs5457 D Z W, (∀ b, t'.aux_decl_60 b = t.aux_decl_60 b) ∧ (∀ i, t'.aux_decl_754 i = t.aux_decl_754 i) ∧
      AuxNs451 (t.aux_sym_1333 S) (t'.aux_sym_1333 T) := by
  let t' : AuxNs5457 D Z W :=
    { aux_sym_1288 := t.aux_sym_1288, aux_sym_9049 := t.aux_sym_9049, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, aux_sym_10363 X' t.auxDef_6352 p → aux_sym_10363 X t'.auxDef_6352 p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, AuxNs451.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {aux_sym_1288 aux_sym_9049 : Type} {Dc : D.J → Type} [Fintype aux_sym_1288] [Nonempty aux_sym_1288] [Fintype aux_sym_9049] [Nonempty aux_sym_9049]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def aux_sym_84 (l : B → Fin n → aux_sym_1288) (x : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.auxDef_12353 j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem aux_eq_lem_16663 (T : AuxStruct302 B Z W V X) (z : B → Fin n → Z × aux_sym_1288) (w : B → Fin n → W)
    (x : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) : (auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T).aux_sym_9569 n z w x =
      if x = aux_sym_84 (fun b i => (z b i).2) x ∧
          ∀ a, D.aux_sym_3239 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.aux_sym_9569 n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [AuxStruct302.aux_sym_9569, auxDef_136, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def auxDef_7017 (u : B → (Fin n → Z × aux_sym_1288) → Fin n → W) (θ : B → (Fin n → Z × aux_sym_1288) → ℚ)
    (φ : D.J → (∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) :
    AuxNs5457 D (Fin n → Z) (Fin n → W) where
  aux_sym_1288 := Fin n → aux_sym_1288
  aux_sym_9049 := Fin n → aux_sym_9049
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def auxDef_7173 (u : B → (Fin n → Z × aux_sym_1288) → Fin n → W) (θ : B → (Fin n → Z × aux_sym_1288) → ℚ)
    (φ : D.J → (∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) :
    ∀ p, (Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X (.inl p)) → aux_sym_10363 (fun v => Fin n → X v) (auxDef_7017 u θ φ x₀).auxDef_6352 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def aux_decl_780 : (B → Fin n → aux_sym_1288) × (B → Fin n → Z) ≃ (B → Fin n → Z × aux_sym_1288) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_eq_lem_6 {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem aux_lem_14888 {P₀ : Type} (T : AuxStruct302 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × aux_sym_1288) → Fin n → W) (θ : B → (Fin n → Z × aux_sym_1288) → ℚ)
    {φ : D.J → (∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) → ℚ} (hφ : auxDef_4831 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) :
    sumProdDef_15 (Sum.map pl id) φ (((auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T).aux_sym_9569 n).aux_decl_17 u θ) x =
      (auxDef_7017 u θ φ x₀).aux_sym_1333 (T.aux_sym_9569 n) fun p => auxDef_7173 u θ φ x₀ p (x (.inl p)) := by
  classical
  have aux_sym_6193 : ∀ (l : B → Fin n → aux_sym_1288) (x' : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = aux_sym_84 l x' → x' = aux_sym_84 l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [aux_sym_84, h3]
  have hnew : ∀ (l : B → Fin n → aux_sym_1288) p, (Sum.map pl id p).isLeft → aux_sym_84 l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → aux_sym_1288) j, φ j (aux_sym_84 l x) = (auxDef_7017 u θ φ x₀).η j (l (D.auxDef_12353 j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [sumProdDef_15, AuxStruct302.aux_decl_17, mul_sum, AuxNs5457.aux_sym_1333]
  simp only [sum_eq_lem_6]
  rw [sum_comm, ← (aux_decl_780 (B := B) (Z := Z) (aux_sym_1288 := aux_sym_1288) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (aux_sym_84 l x) _ (by simp), ite_eq_left (hnew l), aux_eq_lem_16663, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [aux_eq_lem_16663, ite_eq_right fun h => hx (aux_sym_6193 l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end aux_sym_4249.AuxNs65.AuxNs2354
