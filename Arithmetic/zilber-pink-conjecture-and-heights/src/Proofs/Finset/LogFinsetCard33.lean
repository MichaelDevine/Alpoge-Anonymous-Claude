module

public import Proofs.Finset.FinsetCardSum59
public import Proofs.Topology.FilterFinsetSum4

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs71

variable {Q X A B : Type}

def aux_sym_1882 [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def aux_sym_244 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => aux_sym_1882 0 1 2 3
  | false => aux_sym_1882 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem aux_lem_19018 (a b c d : Fin 4) : Integral (aux_sym_1882 (Q := Q) a b c d) := fun x => by
  unfold aux_sym_1882; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem log_card_eq_lem_19 [Nonempty Q] (F : AuxStruct18 (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (aux_sym_2072 (aux_sym_1882 (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : AuxNs2333 (aux_sym_1882 (Q := Q) a b c d)
      (aux_sym_6806 (finset_aux (A := Q) {a, b}) (finset_aux (A := Q) {c, d})) :=
    ⟨AuxNs2818.sub' (fun _ x => (x, x)) fun x => by grind [aux_sym_1882, aux_sym_6806, finset_aux],
      AuxNs2818.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [aux_sym_1882, aux_sym_6806, finset_aux]⟩
  rw [F.congr hE, F.mul _ _ _ (ne_zero_of_finset_lem_31 _) (ne_zero_of_finset_lem_31 _), F.aux_eq_lem_4838, F.aux_eq_lem_4838,
    add_mul]
  rfl

theorem aux_lem_11070 [Nonempty Q] {O : AuxNs5159} (h : ¬ HasStrictFourCycleDiagonalCost O) :
    AuxNs3436 O (aux_sym_1882 (Q := Q) 0 2 1 3) (aux_sym_3244 (aux_sym_244 (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : aux_sym_244 (Q := Q) true ≠ 0 := fun h => by simpa [aux_sym_244, aux_sym_1882] using congrFun h fun _ => q
  refine AuxNs3436.aux_lem_24432 (Integral.aux_sym_3244 fun i => by cases i <;> exact aux_lem_19018 (Q := Q) _ _ _ _)
    ((AuxNs2818.aux_lem_6773 (aux_sym_244 (Q := Q)) true).aux_sym_81.aux_sym_356 hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have aux_sym_5417 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [log_card_eq_lem_19 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 aux_sym_5417).trans
      ((log_card_eq_lem_19 F ![true, true, false, false] (by decide)).symm.trans_le
        (F.aux_le_lem_919 aux_sym_244 id true))
  · exact (mul_le_mul_of_nonneg_right h1 aux_sym_5417).trans
      ((log_card_eq_lem_19 F ![true, false, false, true] (by decide)).symm.trans_le
        (F.aux_le_lem_919 aux_sym_244 id false))

end

theorem sum_lem_112 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    aux_decl_727 A (aux_sym_9569 l (aux_sym_3244 T)) =
      ∑ ω : Fin l → ι, aux_decl_727 (fun v x y => A v x fun k => ⟨ω k, y k⟩) (aux_decl_529 fun k => T (ω k)) := by
  have h_step_38512 : aux_sym_9569 l (aux_sym_3244 T) =
      ∑ ω : Fin l → ι, aux_decl_529 (X := fun _ v => Σ i, W i v) fun k => auxDef_2204 T (ω k) := by
    funext z
    simp only [aux_sym_9569, aux_decl_529, sum_eq_lem_596, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [h_step_38512, sum_eq_of_finset_lem_136]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [aux_eq_lem_2927 A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [aux_decl_529, aux_eq_lem_5440]; rfl
  · rw [aux_decl_529, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => aux_mem_lem_1434 (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  aux_sym_1882 0 1 2 3 (fun v => (z v).1) * aux_sym_1882 0 3 1 2 fun v => (z v).2

theorem aux_eq_lem_8804 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    aux_decl_897 (X := fun _ => X) T ring x = aux_decl_276 (fun v x i k => T v x (i, k)) x := by
  rw [aux_decl_897, sum_prod_eq_lem_9 _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, aux_sym_1882, aux_decl_276, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, aux_sym_1882, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_lem_25 {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, aux_sym_1882 a b c d (fun v => z v k) = aux_sym_1882 (Q := K → Q) a b c d z := by
  simp [aux_sym_1882, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem aux_eq_lem_3494 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    aux_decl_529 (X := fun _ _ => Q) (fun k => aux_sym_244 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [aux_decl_529, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_lem_25]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, aux_sym_244]
  · simp only [Bool.eq_false_iff.2 k.2, aux_sym_244]

theorem eq_of_card_lem (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, AuxNs5473 (L * l) f ∧ ∀ x,
      aux_decl_897 (X := fun _ => X) T (aux_decl_529 (X := fun _ _ => Q) fun k => aux_sym_244 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨aux_decl_276 fun v x i k => T v x (e.symm (i, k)),
    of_card_lem_57 _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← aux_eq_lem_8804 (fun v x w => T v x (e.symm w)) x]
    simp only [aux_decl_897, aux_decl_727]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, aux_eq_lem_3494] <;> rfl

theorem of_card_lem_85 (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : AuxNs1756 θ acc J (aux_sym_9569 l (aux_sym_1882 (Q := Q) 0 2 1 3)) (aux_sym_9569 l (aux_sym_3244 (aux_sym_244 (Q := Q))))) :
    AuxNs700 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    eq_of_card_lem (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((aux_sym_9569 l (aux_sym_1882 (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (aux_sym_243 x : ℝ) := by
    rw [aux_sym_9569, prod_lem_25]
    simp only [aux_sym_1882, aux_sym_243]; split_ifs <;> simp_all
  have hT : ∀ j, aux_decl_897 (A j) (aux_sym_9569 l (aux_sym_3244 (aux_sym_244 (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [aux_decl_897, sum_lem_112, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end aux_sym_4249.AuxNs389.AuxNs71
