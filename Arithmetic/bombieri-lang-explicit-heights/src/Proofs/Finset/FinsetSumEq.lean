module

public import Proofs.Finset.LogFinsetCardEq3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : AuxNs6751 B}

def auxDef_11377 (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1 v)
  | .inr q, h, x => aux_sym_294 (q.isLeft → x.2 = h.2.2 (aux_sym_115 D q)) * aux_sym_294 (hz q → x.1 = h.2.1 (aux_sym_115 D q))

def aux_decl_2 (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  aux_decl_381 (fun h => T₀ h.2.1 h.2.2 h.1) (auxDef_11377 hz)

variable (T₀ : AuxStruct302 B Z₀ W₀ V X₀)

theorem sum_eq_lem_130 (x : ∀ p, aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p) : aux_decl_2 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, aux_sym_294 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [aux_decl_2, aux_decl_381, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), auxDef_11377, ← aux_eq_lem_15625, prod_eq_lem_128, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact aux_eq_lem_4920 ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (aux_sym_7818 aux_sym_6589.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem aux_eq_lem_16490 (x : ∀ p, aux_sym_10363 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.sumDef_5 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, aux_sym_294 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [AuxStruct302.sumDef_5, aux_sym_294, ite_mul, one_mul, zero_mul]

def aux_sym_10485 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, aux_sym_10363 Y (fun _ => M) p') → aux_sym_10363 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.aux_sym_4640 D.aux_sym_4640) q))

theorem aux_lem_1304 : AuxNs451 (push (Sum.map id Sum.inl) (T₀.sumDef_5 D.node)) (aux_decl_2 (D := D) T₀ fun _ => True) := by
  refine AuxNs451.trans (T := aux_decl_2 T₀ fun q => q.isLeft)
    (AuxNs451.sub' aux_sym_10485 fun z => by rw [sum_eq_lem_130, push, aux_eq_lem_16490]; rfl) ?_
  refine aux_lem_17056 (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.aux_lem_26584 id fun _ _ _ => rfl
  · exact Loc.aux_lem_26584 id fun _ _ _ => by simp [auxDef_11377]
  · exact Loc.aux_sym_39 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [auxDef_11377] using (sum_eq_lem_500 (h.2.1 (aux_sym_115 D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem aux_ne_zero_lem_1162 (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.sumDef_5 D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [aux_eq_lem_16490, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (aux_sym_7818 fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (aux_sym_7818 fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X)

def aux_sym_5466 : ∀ p, (∀ v, X v) × aux_sym_10343 t → aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1 v)
  | .inr q, h, x => aux_sym_2944 t (finsetDef_273 univ q) q (aux_sym_6007 t q h.2) x.1 x.2

def aux_sym_47 : (∀ p, aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p) → ℚ := aux_decl_381 (fun h => auxDef_926 t T h.2.1 h.1) (aux_sym_5466 t)

def auxDef_13217 : ∀ p, aux_sym_10363 X t.auxDef_6352 p → aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (AuxStruct21 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_lem_7070 (a : D.A) (l l' : t.aux_sym_1288) (m : t.aux_sym_9049) (o : AuxStruct21 t) :
    aux_sym_2944 t (finsetDef_273 univ (.inl a)) (.inl a) (l, m) (l', m) o = aux_sym_294 (D.aux_sym_3239 a = none → l' = l) := by
  cases h : D.aux_sym_3239 a with
  | none => rw [aux_eq_lem_16528 t (by simp [finsetDef_273, optionDef_62, h])]; simp
  | some i => rw [aux_eq_lem_9310 t ⟨i, mem_univ i, h⟩]; simp [post]

theorem aux_eq_lem_14139 (x : ∀ p, aux_sym_10363 X t.auxDef_6352 p) : t.aux_sym_1333 T x = aux_sym_47 t T fun p => auxDef_13217 t p (x p) := by
  rw [aux_sym_47, aux_decl_381, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, AuxNs5457.aux_sym_1333]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, aux_sym_5466, auxDef_13217, aux_eq_lem_7070, aux_eq_lem_9310 t (iff_of_finset_lem_11.2 (mem_univ _)),
        aux_eq_lem_16528 t of_finset_lem_382, prod_eq_lem_128, post, aux_sym_6007, Function.update_self, prod_const_one, aux_eq_lem_14101, auxDef_926]
      split_ifs with hx
      · rw [aux_eq_lem_2840 hx]
        ring
      · rw [aux_sym_7818 hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (aux_eq_lem_16528 t of_finset_lem_382 ..).trans (aux_sym_7818 fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, aux_sym_6589⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (aux_sym_7818 aux_sym_6589.symm))

theorem aux_lem_26625 : AuxNs451 (t.aux_sym_1333 T) (aux_sym_47 t T) := AuxNs451.sub' (auxDef_13217 t) (aux_eq_lem_14139 t T)

end aux_sym_4249.AuxNs65.aux_sym_9906
