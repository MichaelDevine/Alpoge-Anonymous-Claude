module

public import Proofs.Topology.FilterExpLog5
public import Proofs.Polynomial.PolyPrimeEventuallyExists

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4752
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_step_7757
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem aux_lem_7170 (h : AuxNs2333 S T) : AuxNs2333 T S := ⟨h.2, h.1⟩

theorem aux_lem_20509 {U : (∀ v, Z v) → ℚ} (h : AuxNs2333 S T) (h' : AuxNs2333 T U) : AuxNs2333 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem aux_lem_4201 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : AuxNs2333 S T) (h' : AuxNs2333 S' T') :
    AuxNs2333 (aux_sym_6806 S S') (aux_sym_6806 T T') := ⟨h.1.aux_sym_6806 h'.1, h.2.aux_sym_6806 h'.2⟩

theorem aux_ne_zero_lem_50 (h : AuxNs2333 S T) (hT : T ≠ 0) : S ≠ 0 := h.2.aux_sym_81.aux_sym_356 hT

theorem aux_lem_20628 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → AuxNs119} {c : ℝ}
    (hT : AuxNs3422 G T y c) : AuxNs3422 G S y c :=
  (AuxNs3422.aux_sym_383 (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end h_step_7757

def logCardSumDef (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def AuxNs469 (T : (∀ v, X v) → ℚ) (y : V → AuxNs119) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (aux_sym_10136 Wo : V → Type) (_ : ∀ v, Fintype (aux_sym_10136 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, aux_sym_10136 v × Wo v) → ℚ),
    AuxNs2333 O T ∧ AuxNs3219 O ord h ∧ ∀ G ∈ 𝒢, AuxNs3422 G O y (logCardSumDef Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem AuxNs469.congr (hS : AuxNs469 S y ord h j 𝒢) (e : AuxNs2333 S T) : AuxNs469 T y ord h j 𝒢 :=
  let ⟨aux_sym_10136, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨aux_sym_10136, Wo, i₁, i₂, O, aux_lem_20509 hO e, hc⟩

omit [DecidableEq V] in
private theorem aux_eq_lem_13634 {Wo h_step_9348 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_9348 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h_step_9348 v) : logCardSumDef (fun v => Wo v × h_step_9348 v) = logCardSumDef Wo + logCardSumDef h_step_9348 := by
  rw [logCardSumDef, logCardSumDef, logCardSumDef, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem AuxNs469.aux_sym_6806 (hS : AuxNs469 S y ord h j 𝒢) (hT : AuxNs469 T y ord h' j' 𝒢) (hS0 : S ≠ 0) (aux_sym_4786 : T ≠ 0) :
    AuxNs469 (aux_sym_6806 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨aux_sym_10136, Wo, _, _, O, hO, hc, h_step_7003⟩ := hS
  obtain ⟨h_step_8244, h_step_9348, _, _, O', h_step_27837, hc', h_step_14893⟩ := hT
  have h0 := aux_ne_zero_lem_50 hO hS0
  have h_step_51736 := aux_ne_zero_lem_50 h_step_27837 aux_sym_4786
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h_step_51736
  have he : ∀ z, aux_decl_757 O O' z = aux_sym_4249.aux_sym_6806 O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, aux_decl_757 O O', aux_lem_20509 (AuxNs2333.aux_lem_132 _ he) (aux_lem_4201 hO h_step_27837),
    hc.aux_decl_757 hc', fun G hG => aux_lem_20628 _ he ?_⟩
  rw [aux_eq_lem_13634 (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (h_step_7003 G hG).aux_sym_6806 h0 h_step_51736 (h_step_14893 G hG)

def aux_sym_244 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem aux_eq_lem_14085 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    aux_sym_244 p M x = x.1 h := dite_eq_right h

instance h_step_35876 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_eq_lem_151 {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem aux_subsingleton_lem {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_eq_lem_70 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := aux_subsingleton_lem h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem log_card_eq_lem_12 (out : V → Prop) [DecidablePred out] :
    logCardSumDef (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [logCardSumDef, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with aux_sym_6589
  · rw [card_eq_lem_151 aux_sym_6589]
  · simp [card_eq_lem_70 aux_sym_6589]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem eq_of_finset_lem_151 {U : Finset V} {s : V} (hs : s ∈ U) (h_step_26621 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    AuxNs3219 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => finset_aux U fun v => aux_sym_244 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if aux_sym_244 _ M (x v) = aux_sym_244 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases aux_sym_6589 : v = s ∨ v ∉ U
    · simp only [aux_sym_6589, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 aux_sym_6589
      simp only [aux_eq_lem_14085 aux_sym_6589, h1, h2 s (h_step_26621 v (not_not.1 hvU) hvs)]
  · by_cases aux_sym_6589 : v = s ∨ v ∉ U
    · simp only [ite_eq_left aux_sym_6589, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_eq_lem_70 (not_not.2 aux_sym_6589), Nat.cast_one]
    · simp only [ite_eq_right aux_sym_6589, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 aux_sym_6589).1),
        aux_eq_lem_14085 aux_sym_6589, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, finset_aux]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases aux_sym_6589 : v = s ∨ v ∉ U
      · exact ite_eq_left aux_sym_6589
      · rw [ite_eq_right aux_sym_6589, ite_eq_left (hx v (not_not.1 (not_or.1 aux_sym_6589).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem of_finset_lem_281 [Nonempty V] [Nonempty M] (h_step_26621 : Function.Injective ord) (U : Finset V) :
    AuxNs469 (finset_aux (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : finset_aux (A := M) U = finset_aux {t} := funext fun z => by simp [finset_aux, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this h_step_26621 {t} (singleton_nonempty t)
  obtain ⟨s, hs, aux_sym_2099⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, AuxNs2333.aux_lem_132 (fun v => aux_sym_244 _ M) fun _ => rfl,
    eq_of_finset_lem_151 hs fun v aux_sym_6589 hvs => (aux_sym_2099 v aux_sym_6589).lt_of_ne fun h => hvs (h_step_26621 h).symm,
    fun G _ => aux_lem_20628 (fun v => aux_sym_244 _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, log_card_eq_lem_12 (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact log_card_of_finset_lem G hU y

end unit

private theorem aux_lem_8322 [Nonempty V] (h_step_26621 : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, AuxNs469 (T i) y ord 0 0 𝒢) : AuxNs469 (aux_decl_529 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (of_finset_lem_281 (M := Unit) h_step_26621 ∅).congr (AuxNs2333.aux_lem_132 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [finset_aux, aux_decl_529]
  | succ m ih =>
    have h := (hT 0).aux_sym_6806 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (aux_ne_zero_lem_475 fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (aux_lem_7170 (AuxNs2333.aux_lem_132 (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem aux_lem_21753 [Nonempty V] (h_step_26621 : Function.Injective ord) (z : AuxNs453 V) : AuxNs469 z.aux_sym_4751 y ord 0 0 𝒢 :=
  aux_lem_8322 h_step_26621 (fun _ => ne_zero_of_finset_lem_31 _) fun _ => of_finset_lem_281 h_step_26621 _

theorem aux_lem_1438 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v aux_sym_6589 => by simp [aux_sym_6589]⟩
  by_cases hu : u = t <;> by_cases aux_sym_6589 : v = t <;> simp_all [Fin.ext_iff.symm]

theorem of_exp_log_lem (h_step_26621 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_step_7003 : ∀ G ∈ 𝒢, AuxNs3422 G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : AuxNs469 S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (aux_sym_244 (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (aux_sym_244 _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases aux_sym_6589 : v = t
      · subst aux_sym_6589
        simpa [B] using hA x hx
      · simp [B, aux_sym_6589]
    exact ⟨(aux_sym_244 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := aux_subsingleton_lem (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨AuxNs2818.sub' e fun _ => rfl, AuxNs2818.aux_sym_383 e he (fun _ => rfl) hrange⟩,
    of_exp_sum_lem h_step_26621 t ht (fun v aux_sym_6589 => aux_subsingleton_lem aux_sym_6589 _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (AuxNs3422.aux_sym_383 e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [log_card_eq_lem_12 (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using h_step_7003 G hG

end aux_sym_4249.AuxNs65.AuxNs4752
