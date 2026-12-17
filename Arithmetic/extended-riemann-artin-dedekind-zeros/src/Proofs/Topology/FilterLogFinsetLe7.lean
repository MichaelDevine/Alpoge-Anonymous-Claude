module

public import Proofs.Topology.FilterLogFinsetLe5

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem aux_le_lem_7271 (ψ : AuxNs5882 P B G) {S : AuxStruct302 B Z' W' V X'} {T : AuxStruct302 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : AuxStruct302 B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, prod_eq_lem_119 (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : AuxNs6751 B)

abbrev auxDef_5908 : Type := {a : D.A // D.aux_sym_3239 a = none} ⊕ D.J

def aux_sym_10268 : auxDef_5908 D → B := Sum.elim (fun a => D.node a) D.auxDef_12353

abbrev aux_sym_5591 (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def aux_sym_5649 : auxDef_5908 D → aux_sym_5591 D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (aux_sym_1288 aux_sym_9049 : Type) (Dc : D.J → Type)

@[reducible] def auxDef_10142 (X : V → Type) : aux_sym_5591 D V → Type :=
  aux_sym_10363 (aux_sym_10363 X (aux_sym_10363 (fun _ => aux_sym_1288) (aux_sym_10363 Dc fun _ => aux_sym_9049))) fun j => aux_sym_1288 × Dc j × aux_sym_9049

def auxDef_136 (T : AuxStruct302 B Z W V X) : AuxStruct302 B (Z × aux_sym_1288) W (aux_sym_5591 D V) (auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.aux_sym_3239 a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.auxDef_12353 j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def aux_sym_1207 : D.J ⊕ D.J → Bool → aux_sym_5591 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def auxDef_13258 : V ⊕ auxDef_5908 D → aux_sym_5591 D V := Sum.elim (fun v => .inl (.inl v)) (aux_sym_5649 D)

variable [Fintype aux_sym_1288] [Nonempty aux_sym_1288] [Fintype aux_sym_9049] [Nonempty aux_sym_9049] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance h_step_3353 (p : aux_sym_5591 D V) : Fintype (auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) :=
  inferInstanceAs (Fintype (aux_sym_10363 (aux_sym_10363 X (aux_sym_10363 (fun _ => aux_sym_1288) (aux_sym_10363 Dc fun _ => aux_sym_9049)))
    (fun j => aux_sym_1288 × Dc j × aux_sym_9049) p))

open Classical in
def finsetDef_33 (T : AuxStruct302 B Z W V X) : AuxStruct302 B ((Z × aux_sym_1288) × Unit) (W × Unit) (aux_sym_5591 D V) fun _ =>
    (∀ p, aux_sym_10363 X (fun _ : auxDef_5908 D => aux_sym_1288) p) × ∀ e, aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e :=
  ((T.finsetDef_10 (aux_sym_10268 D) fun _ => (univ : Finset aux_sym_1288)).push (auxDef_13258 D)).aux_sym_6806
    (AuxStruct302.auxDef_12120 B (aux_decl_662 (aux_sym_1207 D) (aux_sym_10363 Dc fun _ => aux_sym_9049)))

def aux_sym_724 : ∀ p : aux_sym_5591 D V, (∀ p, aux_sym_10363 X (fun _ : auxDef_5908 D => aux_sym_1288) p) ×
    (∀ e, aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e) → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.aux_sym_3239 a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary aux_sym_1288
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem aux_lem_29995 (T : AuxStruct302 B Z W V X) (z w x) : finsetDef_33 D aux_sym_1288 aux_sym_9049 Dc T z w x =
    auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => aux_sym_724 D aux_sym_1288 aux_sym_9049 Dc p (x p) := by
  classical
  simp only [finsetDef_33, auxDef_136, AuxStruct302.aux_sym_6806, AuxStruct302.push, AuxStruct302.finsetDef_10, AuxStruct302.auxDef_12120, aux_sym_4249.aux_sym_6806, aux_sym_4249.push, aux_decl_662,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [aux_sym_724, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [aux_sym_724, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem finset_ne_zero_lem_21 {A : Type} {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.finsetDef_10 node (fun _ => (univ : Finset aux_sym_1288)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary aux_sym_1288
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => aux_sym_10363 X (fun _ => aux_sym_1288) p) x fun _ => m, ?_⟩⟩⟩
  simp only [AuxStruct302.finsetDef_10]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem aux_ne_zero_lem_890 {V' : Type} [Fintype V'] [DecidableEq V'] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, aux_sym_4249.aux_ne_zero_lem_129 hw f⟩⟩

theorem aux_nonempty_lem_39 : ∀ e, Nonempty (aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty aux_sym_9049)

open Classical in
theorem aux_ne_zero_lem_1173 : aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (aux_nonempty_lem_39 D aux_sym_9049 Dc e).some, by simp [aux_decl_662]⟩

theorem aux_ne_zero_lem_621 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) : finsetDef_33 D aux_sym_1288 aux_sym_9049 Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (aux_ne_zero_lem_890 (finset_ne_zero_lem_21 aux_sym_1288 h0 (aux_sym_10268 D)) (auxDef_13258 D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), aux_sym_4249.aux_ne_zero_lem_132 hw (aux_ne_zero_lem_1173 D aux_sym_9049 Dc)⟩⟩

theorem aux_ne_zero_lem_273 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) : auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T ≠ 0 := fun h =>
  aux_ne_zero_lem_621 D aux_sym_1288 aux_sym_9049 Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (aux_lem_29995 D aux_sym_1288 aux_sym_9049 Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem log_card_le_lem_78 (hG : 0 < G) (ψ : AuxNs5882 P B G) {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id)
    {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (π : aux_sym_5591 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // aux_sym_10268 D h = b} => π (aux_sym_5649 D h)) * Real.log (Fintype.card aux_sym_1288) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card aux_sym_9049)) ≤
      ψ.val (auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T) π := by
  classical
  haveI := aux_nonempty_lem_39 D aux_sym_9049 Dc
  have hL := finset_ne_zero_lem_21 aux_sym_1288 h0 (aux_sym_10268 D)
  have hW : AuxStruct302.auxDef_12120 B (aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049)) ≠ 0 := fun h =>
    aux_ne_zero_lem_1173 D aux_sym_9049 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ auxDef_13258 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (aux_sym_5649 D h) :=
    funext fun p => by cases p <;> rfl
  have aux_sym_755 := hF (aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049)) π
  rw [Function.id_comp] at aux_sym_755
  refine le_trans (le_of_eq ?_) (aux_le_lem_7271 ψ (Equiv.prodUnique (Z × aux_sym_1288) Unit) Prod.fst
    (aux_sym_724 D aux_sym_1288 aux_sym_9049 Dc) (aux_lem_29995 D aux_sym_1288 aux_sym_9049 Dc T) (aux_ne_zero_lem_621 D aux_sym_1288 aux_sym_9049 Dc h0) π)
  rw [finsetDef_33, ψ.mul π (aux_ne_zero_lem_890 hL _) hW, ψ.push _ π hL, hπ,
    ψ.log_card_eq_of_finset_lem_5 hG h0 _ _ _ (fun _ => (univ : Finset aux_sym_1288)) fun _ => univ_nonempty,
    aux_sym_755, F.aux_decl_662, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end aux_sym_4249.AuxNs65.AuxNs2354
