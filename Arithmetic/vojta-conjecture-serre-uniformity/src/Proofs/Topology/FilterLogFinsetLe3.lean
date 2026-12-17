module

public import Proofs.Topology.FilterLogFinsetLe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem aux_le_lem_7271 (ψ : AuxNs5882 P B G) {S : AuxStruct302 B Z' W' V X'} {T : AuxStruct302 B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : AuxStruct302 B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.AuxNs451 U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [prod_eq_lem_119 (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have aux_sym_5024 : U.AuxNs57 T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun aux_sym_3246 => hz (funext fun b => ?_)
      rw [← aux_sym_3246 b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y aux_sym_5024 hU)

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
      ∀ j, x (.inr j) = ((z (D.auxDef_12353 j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def aux_sym_1207 : D.J ⊕ D.J → Bool → aux_sym_5591 D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def auxDef_13258 : V ⊕ auxDef_5908 D → aux_sym_5591 D V := Sum.elim (fun v => .inl (.inl v)) (aux_sym_5649 D)

variable [Fintype aux_sym_1288] [Nonempty aux_sym_1288] [Fintype aux_sym_9049] [Nonempty aux_sym_9049] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance h_step_3353 (p : aux_sym_5591 D V) : Fintype (auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) :=
  inferInstanceAs (Fintype (aux_sym_10363 (aux_sym_10363 X (aux_sym_10363 (fun _ => aux_sym_1288) (aux_sym_10363 Dc fun _ => aux_sym_9049))) (fun j => aux_sym_1288 × Dc j × aux_sym_9049) p))

open Classical in
def finsetDef_33 (T : AuxStruct302 B Z W V X) : AuxStruct302 B ((Z × aux_sym_1288) × Unit) (W × Unit) (aux_sym_5591 D V) fun _ =>
    (∀ p, aux_sym_10363 X (fun _ : auxDef_5908 D => aux_sym_1288) p) × ∀ e, aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e :=
  ((T.finsetDef_10 (aux_sym_10268 D) fun _ => (univ : Finset aux_sym_1288)).push (auxDef_13258 D)).aux_sym_6806
    (AuxStruct302.auxDef_12120 B (aux_decl_662 (aux_sym_1207 D) (aux_sym_10363 Dc fun _ => aux_sym_9049)))

def aux_sym_724 : ∀ p : aux_sym_5591 D V, (∀ p, aux_sym_10363 X (fun _ : auxDef_5908 D => aux_sym_1288) p) × (∀ e, aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e) →
    auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.aux_sym_3239 a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary aux_sym_1288
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem aux_lem_29995 (T : AuxStruct302 B Z W V X) (z w x) : finsetDef_33 D aux_sym_1288 aux_sym_9049 Dc T z w x =
    auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => aux_sym_724 D aux_sym_1288 aux_sym_9049 Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.aux_sym_3239 a = none), aux_sym_724 D aux_sym_1288 aux_sym_9049 Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (auxDef_13258 D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [finsetDef_33, AuxStruct302.aux_sym_6806, aux_sym_4249.aux_sym_6806, AuxStruct302.push, aux_sym_4249.push, AuxStruct302.finsetDef_10, AuxStruct302.auxDef_12120, aux_decl_662, auxDef_136, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem finset_ne_zero_lem_21 {A : Type} {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.finsetDef_10 node (fun _ => (univ : Finset aux_sym_1288)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : aux_sym_1288 := Classical.arbitrary aux_sym_1288
  let x' : ∀ p, aux_sym_10363 X (fun _ : A => aux_sym_1288) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [AuxStruct302.finsetDef_10, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem aux_ne_zero_lem_890 {V' : Type} [Fintype V'] [DecidableEq V'] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => aux_ne_zero_lem_129 hw f (congrFun (congrFun h z) w)

theorem aux_ne_zero_lem_927 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.aux_sym_6806 (AuxStruct302.auxDef_12120 B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => aux_ne_zero_lem_132 hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem aux_nonempty_lem_39 : ∀ e, Nonempty (aux_sym_10363 Dc (fun _ : D.J => aux_sym_9049) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty aux_sym_9049)

open Classical in
theorem aux_ne_zero_lem_1173 : aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049) ≠ 0 := fun h => by
  have := aux_nonempty_lem_39 D aux_sym_9049 Dc
  simpa [aux_decl_662] using congrFun h fun _ _ => Classical.arbitrary _

theorem aux_ne_zero_lem_621 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) : finsetDef_33 D aux_sym_1288 aux_sym_9049 Dc T ≠ 0 := by
  classical
  exact aux_ne_zero_lem_927 (aux_ne_zero_lem_890 (finset_ne_zero_lem_21 aux_sym_1288 h0 _) _) (aux_ne_zero_lem_1173 D aux_sym_9049 Dc)

theorem aux_ne_zero_lem_273 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) : auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T ≠ 0 := fun h =>
  aux_ne_zero_lem_621 D aux_sym_1288 aux_sym_9049 Dc h0 (by
    funext z w x
    rw [aux_lem_29995, h]
    rfl)

theorem log_card_le_lem_78 (hG : 0 < G) (ψ : AuxNs5882 P B G) {F : AuxStruct18 P} (hF : ψ.AuxNs652 F id id) {T : AuxStruct302 B Z W V X}
    (h0 : T ≠ 0) (π : aux_sym_5591 D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // aux_sym_10268 D h = b} => π (aux_sym_5649 D h)) * Real.log (Fintype.card aux_sym_1288) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card aux_sym_9049)) ≤
      ψ.val (auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T) π := by
  classical
  have := aux_nonempty_lem_39 D aux_sym_9049 Dc
  refine le_trans (le_of_eq ?_) (aux_le_lem_7271 ψ (Equiv.prodUnique _ Unit) Prod.fst (aux_sym_724 D aux_sym_1288 aux_sym_9049 Dc)
    (aux_lem_29995 D aux_sym_1288 aux_sym_9049 Dc T) (aux_ne_zero_lem_621 D aux_sym_1288 aux_sym_9049 Dc h0) π)
  have hw : AuxStruct302.auxDef_12120 B (aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049)) ≠ 0 := fun h =>
    aux_ne_zero_lem_1173 D aux_sym_9049 Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ auxDef_13258 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (aux_sym_5649 D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (aux_decl_662 (aux_sym_1207 D (V := V)) (aux_sym_10363 Dc fun _ => aux_sym_9049)) π
  rw [Function.id_comp, F.aux_decl_662, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [finsetDef_33, ψ.mul π (aux_ne_zero_lem_890 (finset_ne_zero_lem_21 aux_sym_1288 h0 _) _) hw, ψ.push _ _ (finset_ne_zero_lem_21 aux_sym_1288 h0 _), hπ,
    ψ.log_card_eq_of_finset_lem_5 hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end aux_sym_4249.AuxNs65.AuxNs2354
