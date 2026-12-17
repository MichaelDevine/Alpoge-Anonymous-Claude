module

public import Proofs.Topology.FilterExpLog16
public import Proofs.Polynomial.PolyPrimeEventuallyExists2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4752
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section h_step_7757
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem aux_lem_7170 (h : AuxNs2333 S T) : AuxNs2333 T S :=
  ⟨h.2, h.1⟩

theorem aux_lem_20509 {U : (∀ v, Z v) → ℚ} (h : AuxNs2333 S T) (h' : AuxNs2333 T U) : AuxNs2333 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem aux_lem_4201 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2333 S T)
    (h' : AuxNs2333 S' T') :
    AuxNs2333 (aux_sym_6806 S S') (aux_sym_6806 T T') :=
  ⟨h.1.aux_sym_6806 h'.1, h.2.aux_sym_6806 h'.2⟩

theorem aux_ne_zero_lem_50 (h : AuxNs2333 S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.aux_sym_81.aux_sym_356 hT

theorem aux_lem_20628 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → AuxNs119} {c : ℝ}
    (hT : AuxNs3422 G T y c) : AuxNs3422 G S y c :=
  (AuxNs3422.aux_sym_383 (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end h_step_7757

def logCardSumDef (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def AuxNs469 (T : (∀ v, X v) → ℚ) (y : V → AuxNs119) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (aux_sym_10136 Wo : V → Type) (_ : ∀ v, Fintype (aux_sym_10136 v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, aux_sym_10136 v × Wo v) → ℚ),
    AuxNs2333 O T ∧ AuxNs3219 O ord h ∧ ∀ G ∈ 𝒢, AuxNs3422 G O y (logCardSumDef Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem AuxNs469.congr (hS : AuxNs469 S y ord h j 𝒢) (e : AuxNs2333 S T) : AuxNs469 T y ord h j 𝒢 := by
  obtain ⟨aux_sym_10136, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨aux_sym_10136, Wo, _, _, O, aux_lem_20509 hO e, ht⟩

omit [DecidableEq V] in
private theorem aux_eq_lem_13634 {Wo h_step_9348 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_9348 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h_step_9348 v) :
    logCardSumDef (fun v => Wo v × h_step_9348 v) = logCardSumDef Wo + logCardSumDef h_step_9348 := by
  simp only [logCardSumDef, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem AuxNs469.aux_sym_6806 (hS : AuxNs469 S y ord h j 𝒢) (hT : AuxNs469 T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (aux_sym_4786 : T ≠ 0) :
    AuxNs469 (aux_sym_6806 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨aux_sym_10136, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨h_step_8244, h_step_9348, _, _, O', h_step_27837, hc', ht'⟩ := hT
  have h0 := aux_ne_zero_lem_50 hO hS0
  have h_step_51736 := aux_ne_zero_lem_50 h_step_27837 aux_sym_4786
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h_step_51736
  let e v := Equiv.prodProdProdComm (aux_sym_10136 v) (h_step_8244 v) (Wo v) (h_step_9348 v)
  refine ⟨fun v => aux_sym_10136 v × h_step_8244 v, fun v => Wo v × h_step_9348 v, inferInstance, inferInstance, aux_decl_757 O O',
    aux_lem_20509 (AuxNs2333.aux_lem_132 e fun _ => rfl) (aux_lem_4201 hO h_step_27837),
    hc.aux_decl_757 hc', fun G hG => ?_⟩
  convert aux_lem_20628 (S := aux_decl_757 O O') e (fun _ => rfl) ((ht G hG).aux_sym_6806 h0 h_step_51736 (ht' G hG)) using 1
  rw [aux_eq_lem_13634 (fun v => (x v).2) fun v => (x' v).2]
  ring

def aux_sym_244 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem aux_eq_lem_14085 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    aux_sym_244 p M x = x.1 h :=
  dif_neg h

instance h_step_35876 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem aux_subsingleton_lem {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem card_eq_lem_70 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem log_card_eq_lem_12 (out : V → Prop) [DecidablePred out] :
    logCardSumDef (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [logCardSumDef, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with aux_sym_6589
  · haveI := uniqueProp aux_sym_6589
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [card_eq_lem_70 aux_sym_6589, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem eq_of_finset_lem_151 {U : Finset V} {s : V} (hs : s ∈ U)
    (h_step_26621 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    AuxNs3219 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      finset_aux U fun v => aux_sym_244 _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if aux_sym_244 _ M (x v) = aux_sym_244 _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases aux_sym_6589 : v = s ∨ v ∉ U
    · simp [aux_sym_6589]
    · simp only [if_neg aux_sym_6589, aux_eq_lem_14085 aux_sym_6589, h1, h2 s (h_step_26621 v (by tauto) (by tauto))]
  · by_cases aux_sym_6589 : v = s ∨ v ∉ U
    · simp only [aux_sym_6589, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [aux_sym_6589, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 aux_sym_6589).1), aux_eq_lem_14085 aux_sym_6589, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold finset_aux
    split_ifs with aux_sym_3246
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with aux_sym_6589 h2 <;> first | rfl | exact absurd (aux_sym_3246 v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem of_finset_lem_281 [Nonempty V] [Nonempty M] (h_step_26621 : Function.Injective ord) (U : Finset V) :
    AuxNs469 (finset_aux (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, finset_aux]
  obtain ⟨s, hs, aux_sym_2099⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => finset_aux U fun v => aux_sym_244 _ M (x v),
    AuxNs2333.aux_lem_132 (fun v => aux_sym_244 _ M) fun _ => rfl,
    eq_of_finset_lem_151 hs fun v aux_sym_6589 hvs => (aux_sym_2099 v aux_sym_6589).lt_of_ne fun h => hvs (h_step_26621 h).symm, fun G _ => ?_⟩
  convert aux_lem_20628 (fun v => aux_sym_244 (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (log_card_of_finset_lem G hU y) using 1
  rw [log_card_eq_lem_12 (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem aux_lem_8322 [Nonempty V] (h_step_26621 : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, AuxNs469 (T i) y ord 0 0 𝒢) : AuxNs469 (aux_decl_529 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine AuxNs469.congr (of_finset_lem_281 (M := Unit) h_step_26621 ∅)
      (AuxNs2333.aux_lem_132 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [finset_aux, aux_decl_529]
  | succ m ih =>
    have := (hT 0).aux_sym_6806 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (aux_ne_zero_lem_475 fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (aux_lem_7170 (AuxNs2333.aux_lem_132 (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem aux_lem_21753 [Nonempty V] (h_step_26621 : Function.Injective ord) (z : AuxNs453 V) :
    AuxNs469 z.aux_sym_4751 y ord 0 0 𝒢 :=
  aux_lem_8322 h_step_26621 (fun _ => ne_zero_of_finset_lem_31 _) fun _ => of_finset_lem_281 h_step_26621 _

theorem aux_lem_1438 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v aux_sym_6589 => by simp [aux_sym_6589]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem of_exp_log_lem (h_step_26621 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_step_7003 : ∀ G ∈ 𝒢, AuxNs3422 G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    AuxNs469 S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (aux_sym_244 (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (aux_sym_244 _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | aux_sym_6589 <;> simp [F, *]
    exact ⟨(aux_sym_244 _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨AuxNs2818.sub' e fun _ => rfl, AuxNs2818.aux_sym_383 e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := aux_subsingleton_lem (not_not.2 (rfl : t = t)) (F t)
    refine of_exp_sum_lem h_step_26621 t ht (fun v aux_sym_6589 => aux_subsingleton_lem aux_sym_6589 _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [log_card_eq_lem_12 fun v => v = t, filter_eq', F]
      using (AuxNs3422.aux_sym_383 e he (fun _ => rfl) h0).1 (h_step_7003 G hG)

end aux_sym_4249.AuxNs65.AuxNs4752
