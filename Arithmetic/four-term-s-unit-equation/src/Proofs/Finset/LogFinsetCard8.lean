module

public import Proofs.Finset.FinsetCardSum5
public import Proofs.Topology.FilterFinsetSum

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs71

variable {Q X A B : Type}

def aux_sym_1882 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def aux_sym_244 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => aux_sym_1882 0 1 2 3
  | false => aux_sym_1882 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem aux_lem_19018 (a b c d : Fin 4) : Integral (aux_sym_1882 (Q := Q) a b c d) := fun x => by
  unfold aux_sym_1882
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem log_card_eq_lem_19 [Nonempty Q] (F : AuxStruct18 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (aux_sym_2072 (aux_sym_1882 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : AuxNs2333 (aux_sym_1882 (Q := Q) a b c d) (aux_sym_6806 (finset_aux (A := Q) {a, b}) (finset_aux (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), finset_aux {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [finset_aux, h]
    refine ⟨AuxNs2818.sub' (fun _ x => (x, x)) fun x => ?_, AuxNs2818.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [aux_sym_1882, aux_sym_6806, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (ne_zero_of_finset_lem_31 _) (ne_zero_of_finset_lem_31 _), F.aux_eq_lem_4838, F.aux_eq_lem_4838, add_mul]
  rfl

theorem aux_lem_11070 [Nonempty Q] {O : AuxNs5159} (h : ¬ HasStrictFourCycleDiagonalCost O) :
    AuxNs3436 O (aux_sym_1882 (Q := Q) 0 2 1 3) (aux_sym_3244 (aux_sym_244 (Q := Q))) := by
  have aux_sym_8036 : aux_sym_244 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [aux_sym_244, aux_sym_1882]⟩
  refine AuxNs3436.aux_lem_24432 (Integral.aux_sym_3244 fun i => by cases i <;> exact aux_lem_19018 _ _ _ _)
    ((AuxNs2818.aux_lem_6773 _ true).aux_sym_81.aux_sym_356 aux_sym_8036) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have aux_sym_5417 := Real.log_natCast_nonneg (Fintype.card Q)
  rw [log_card_eq_lem_19 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.aux_le_lem_919 _ id true)
    rw [aux_sym_244, log_card_eq_lem_19 F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.aux_le_lem_919 _ id false)
    rw [aux_sym_244, log_card_eq_lem_19 F ![true, false, false, true] (by decide)]
    gcongr

end

theorem sum_lem_112 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    aux_decl_727 A (aux_sym_9569 l (aux_sym_3244 T)) =
      ∑ ω : Fin l → ι, aux_decl_727 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (aux_decl_529 fun k => T (ω k)) := by
  have h : aux_sym_9569 l (aux_sym_3244 T) = ∑ ω : Fin l → ι, aux_decl_529 fun k => auxDef_2204 T (ω k) := funext fun z => by
    simp only [aux_sym_9569, aux_decl_529, sum_eq_lem_596, Finset.sum_apply, Fintype.prod_sum]
  rw [h, sum_eq_of_finset_lem_136]
  refine sum_congr rfl fun ω _ => ?_
  rw [aux_eq_lem_2927 (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [aux_decl_529, aux_eq_lem_5440]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => aux_mem_lem_1434 (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  aux_sym_1882 0 1 2 3 (fun v => (z v).1) * aux_sym_1882 0 3 1 2 fun v => (z v).2

theorem aux_eq_lem_8804 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : aux_decl_897 (X := fun _ => X) T ring x = aux_decl_276 (fun v x i k => T v x (i, k)) x := by
  rw [aux_decl_897, sum_prod_eq_lem_9 _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [aux_decl_276, Fintype.sum_prod_type, Fin.prod_univ_four, ring, aux_sym_1882]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, aux_sym_1882, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem aux_eq_lem_3494 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    aux_decl_529 (X := fun _ _ => Q) (fun k => aux_sym_244 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      aux_sym_1882 a b c d y = ∏ k, aux_sym_1882 a b c d fun v => y v k := fun a b c d y => by
    simp only [aux_sym_1882, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [aux_decl_529, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem eq_of_card_lem (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, AuxNs5473 (L * l) f ∧ ∀ x,
      aux_decl_897 (X := fun _ => X) T (aux_decl_529 (X := fun _ _ => Q) fun k => aux_sym_244 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨aux_decl_276 fun v x i k => T v x (e.symm (i, k)), of_card_lem_57 _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← aux_eq_lem_8804 fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [aux_eq_lem_3494, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem of_card_lem_85 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : AuxNs1756 θ acc J (aux_sym_9569 l (aux_sym_1882 (Q := Q) 0 2 1 3)) (aux_sym_9569 l (aux_sym_3244 (aux_sym_244 (Q := Q))))) :
    AuxNs700 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf aux_sym_1515 using fun (j : Fin J) (ω : Fin l → Bool) =>
    eq_of_card_lem hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : aux_sym_9569 l (aux_sym_1882 (Q := Q) 0 2 1 3) x = aux_sym_243 x := by
    simp only [aux_sym_9569, aux_sym_1882, aux_sym_243, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, aux_decl_897 (T j) (aux_sym_9569 l (aux_sym_3244 (aux_sym_244 (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [aux_decl_897, sum_lem_112, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => aux_sym_1515 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end aux_sym_4249.AuxNs389.AuxNs71
