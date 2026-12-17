module

public import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs214.FinsetCardNs10

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem finset_card_ne_lem (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset aux_sym_247),
    ∃ J : Fin n → Finset aux_sym_247, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (finsetDef_426 (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := finset_card_eq_lem_30 I hq
    obtain ⟨J, aux_sym_5952, hd, hc⟩ := finset_card_ne_lem q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset aux_sym_247) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (aux_sym_5952 i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (aux_sym_5952 j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (aux_sym_5952 i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem card_prod_eq_of_finset_lem (J : Finset aux_sym_247) : Fintype.card (finsetDef_426 J) = ∏ n ∈ J, AuxClass.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def finsetCardDef_84 {Γ : Type} [Fintype Γ] (J : Finset aux_sym_247) (h : Fintype.card (finsetDef_426 J) = Fintype.card Γ) :
    aux_sym_1797 → Γ :=
  fun ω => Fintype.equivOfCardEq h (aux_sym_9859 J ω)

theorem iff_of_finset_card_lem_2 {Γ : Type} [Fintype Γ] (J : Finset aux_sym_247)
    (h : Fintype.card (finsetDef_426 J) = Fintype.card Γ) (ω ω' : aux_sym_1797) :
    finsetCardDef_84 J h ω = finsetCardDef_84 J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold finsetCardDef_84
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem iff_of_finset_lem_53 {Γ Δ : Type} {E : aux_sym_1797 → Γ} {F : aux_sym_1797 → Δ} {J K : Finset aux_sym_247}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : aux_sym_1797) : aux_sym_352 E F ω = aux_sym_352 E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [aux_sym_352, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem finset_i_union_iff_lem_2 {κ Γ : Type} [Fintype κ] {E : κ → aux_sym_1797 → Γ} {J : κ → Finset aux_sym_247}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : aux_sym_1797) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem of_finset_lem_88 {Γ : Type} {E : aux_sym_1797 → Γ} {J : Finset aux_sym_247}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (aux_sym_788.aux_decl_51 J).Is E := by
  rw [iff_of_finset_lem_31]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : aux_sym_1797) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem of_finset_lem_171 {Γ : Type} {E : aux_sym_1797 → Γ} {J : Finset aux_sym_247}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set aux_sym_247) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end aux_sym_10207.AuxNs214.FinsetCardNs10

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10207.AuxNs214.FinsetCardNs10

theorem finset_le_lem_32 {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset aux_sym_247) :
    ∃ (X : Fin (r + 1) × ν → aux_sym_1797 → Γ) (T : aux_sym_1797 → Θ) (B : Fin (r + 1) → aux_sym_788) (J : Finset aux_sym_247),
      Disjoint I J ∧ DependsOn (aux_sym_352 (fun o x => X x o) T) (J : Set aux_sym_247) ∧
      AuxNs2909 (aux_sym_352 (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (aux_sym_352 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).auxDef_7216 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨aux_sym_8091, h_step_8570, h_step_14040⟩ := finset_card_eq_lem_30 I (Fintype.card_pos (α := Θ))
  obtain ⟨aux_sym_9936, h_step_40867, h_step_23571, hcF⟩ := finset_card_ne_lem (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ aux_sym_8091)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set aux_sym_6957 : Fin (r + 1) × ν → Finset aux_sym_247 := fun x => aux_sym_9936 (e x) with hJx
  have hcx : ∀ x, Fintype.card (finsetDef_426 (aux_sym_6957 x)) = Fintype.card Γ := fun x => hcF (e x)
  have h_step_14262 : ∀ x, Disjoint aux_sym_8091 (aux_sym_6957 x) := fun x => (Finset.disjoint_union_left.1 (h_step_40867 (e x))).2
  have hxI : ∀ x, Disjoint I (aux_sym_6957 x) := fun x => (Finset.disjoint_union_left.1 (h_step_40867 (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (aux_sym_6957 x) (aux_sym_6957 y) := fun x y h => h_step_23571 _ _ (e.injective.ne h)
  let T : aux_sym_1797 → Θ := finsetCardDef_84 aux_sym_8091 h_step_14040
  let X : Fin (r + 1) × ν → aux_sym_1797 → Γ := fun x => finsetCardDef_84 (aux_sym_6957 x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ aux_sym_8091, ω n = ω' n := iff_of_finset_card_lem_2 aux_sym_8091 h_step_14040
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ aux_sym_6957 x, ω n = ω' n := fun x => iff_of_finset_card_lem_2 _ _
  have hP := iff_of_finset_lem_53 (finset_i_union_iff_lem_2 hX) hT
  have h_step_38512 : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint aux_sym_6957 :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion aux_sym_6957) aux_sym_8091 :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (h_step_14262 x).symm
  refine ⟨X, T, fun l => aux_sym_788.aux_decl_51 (aux_sym_8091 ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => aux_sym_6957 x.1), Finset.univ.biUnion aux_sym_6957 ∪ aux_sym_8091, ?_, of_finset_lem_171 hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, h_step_8570⟩
  · refine of_finset_card_lem_16 (of_finset_lem_88 hP) ?_
    calc Fintype.card (finsetDef_426 (Finset.univ.biUnion aux_sym_6957 ∪ aux_sym_8091))
        = (∏ x, ∏ n ∈ aux_sym_6957 x, AuxClass.size n) * ∏ n ∈ aux_sym_8091, AuxClass.size n := by
          rw [card_prod_eq_of_finset_lem, Finset.prod_union hdU, Finset.prod_biUnion h_step_38512]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← card_prod_eq_of_finset_lem, hcx, h_step_14040]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem aux_sym_6957 (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact of_finset_lem_88 (iff_of_finset_lem_53 hT (finset_i_union_iff_lem_2 fun x => hX x.1))
  · intro l
    refine of_finset_lem_126 (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => aux_sym_6957 x.1) ?_ (of_finset_lem_171 (finset_i_union_iff_lem_2 fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => h_step_14262 y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end aux_sym_10207.AuxNs214
