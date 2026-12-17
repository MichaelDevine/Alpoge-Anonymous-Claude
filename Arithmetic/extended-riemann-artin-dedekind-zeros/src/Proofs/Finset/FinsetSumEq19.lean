module

public import Proofs.Finset.LogFinsetCardEq9

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : AuxNs6751 B}

def auxDef_11377 (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1 v)
  | .inr q, h, x => aux_sym_294 (q.isLeft → x.2 = h.2.2 (aux_sym_115 D q)) * aux_sym_294 (hz q → x.1 = h.2.1 (aux_sym_115 D q))

def aux_decl_2 (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  aux_decl_381 (fun h => T₀ h.2.1 h.2.2 h.1) (auxDef_11377 hz)

variable (T₀ : AuxStruct302 B Z₀ W₀ V X₀)

theorem sum_eq_lem_130 (x : ∀ p, aux_sym_10363 X₀ (fun _ : Q D => Z₀ × W₀) p) : aux_decl_2 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, aux_sym_294 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [aux_decl_2, aux_decl_381, Fintype.sum_prod_type, Fintype.prod_sum_type, auxDef_11377, aux_sym_115, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, aux_eq_lem_14101, mul_one, prod_const_one, Prod.ext_iff, forall_and, aux_eq_lem_15625]
  simp only [prod_mul_distrib, prod_eq_lem_128]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, aux_eq_lem_14101, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [aux_sym_7818 (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem aux_eq_lem_16490 (x : ∀ p, aux_sym_10363 X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.sumDef_5 D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, aux_sym_294 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [aux_eq_lem_2840 h, one_mul]
  · rw [aux_sym_7818 h, zero_mul]

def aux_sym_10485 {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, aux_sym_10363 Y (fun _ => M) p') → aux_sym_10363 Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.aux_sym_4640 D.aux_sym_4640) q))

theorem aux_lem_1304 :
    AuxNs451 (push (Sum.map id Sum.inl) (T₀.sumDef_5 D.node)) (aux_decl_2 (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, aux_sym_294 (ι = z) = 1 := by simpa using sum_eq_lem_500 z fun _ => (1 : ℚ)
  refine (AuxNs451.sub' (T := aux_decl_2 T₀ fun q => q.isLeft) aux_sym_10485 fun z => ?_).trans ?_
  · rw [sum_eq_lem_130, aux_sym_4249.push, aux_eq_lem_16490] <;> rfl
  unfold aux_decl_2
  refine aux_lem_17056 (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.aux_lem_26584 id fun _ _ _ => by simp [auxDef_11377]
  all_goals
    refine Loc.aux_sym_39 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [auxDef_11377, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem aux_ne_zero_lem_1162 (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.sumDef_5 D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : aux_sym_294 (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = aux_sym_294 (w = w' ∧ z = z') :=
    aux_eq_lem_4920 ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [aux_eq_lem_16490, key, aux_eq_lem_15625, mul_assoc, sum_eq_lem_633, Pi.zero_apply] at e
  exact h e

variable (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X)

def aux_sym_5466 : ∀ p, (∀ v, X v) × aux_sym_10343 t → aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1 v)
  | .inr q, h, x => aux_sym_2944 t (finsetDef_273 univ q) q (aux_sym_6007 t q h.2) x.1 x.2

def aux_sym_47 : (∀ p, aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p) → ℚ :=
  aux_decl_381 (fun h => auxDef_926 t T h.2.1 h.1) (aux_sym_5466 t)

def auxDef_13217 : ∀ p, aux_sym_10363 X t.auxDef_6352 p → aux_sym_10363 X (fun _ : Q D => aux_sym_7172 t × AuxStruct21 t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (AuxStruct21 t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_lem_7070 (a : D.A) (l l' : t.aux_sym_1288) (m : t.aux_sym_9049) (o : AuxStruct21 t) :
    aux_sym_2944 t (finsetDef_273 univ (.inl a)) (.inl a) (l, m) (l', m) o = aux_sym_294 (D.aux_sym_3239 a = none → l' = l) := by
  cases h : D.aux_sym_3239 a <;> simp [aux_sym_2944, finsetDef_273, optionDef_62, h, post]

theorem aux_eq_lem_14139 (x : ∀ p, aux_sym_10363 X t.auxDef_6352 p) :
    t.aux_sym_1333 T x = aux_sym_47 t T fun p => auxDef_13217 t p (x p) := by
  unfold AuxNs5457.aux_sym_1333
  simp only [aux_sym_47, aux_decl_381, Fintype.sum_prod_type, Fintype.prod_sum_type, aux_sym_5466, auxDef_13217, aux_sym_6007,
    aux_eq_lem_7070, iff_of_finset_lem_11, of_finset_lem_382, mem_univ, aux_eq_lem_9310, aux_eq_lem_16528, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prod_eq_lem_128]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, aux_eq_lem_14101, one_mul, mul_one, auxDef_926]
      split_ifs with hc
      · rw [aux_eq_lem_2840 hc]; ring
      · rw [aux_sym_7818 hc]; ring
    · exact fun m hm => by simp [aux_sym_7818 (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [aux_sym_7818 (mt funext hξ.symm)]

theorem aux_lem_26625 : AuxNs451 (t.aux_sym_1333 T) (aux_sym_47 t T) := AuxNs451.sub' (auxDef_13217 t) (aux_eq_lem_14139 t T)

end aux_sym_4249.AuxNs65.aux_sym_9906
