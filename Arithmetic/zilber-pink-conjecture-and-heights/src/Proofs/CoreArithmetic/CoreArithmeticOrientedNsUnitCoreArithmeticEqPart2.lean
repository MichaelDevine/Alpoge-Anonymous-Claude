module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680Part2
public import Proofs.WittSubspace.LiouvilleMeasureExtractiClProdNeZeroPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section h_step_hyp_8822
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem core_arithmetic_eq_lem_5548 (h : CoreArithmeticNs1324 S T) : CoreArithmeticNs1324 T S :=
  ⟨h.2, h.1⟩

theorem core_arithmetic_eq_lem_15878 {U : (∀ v, Z v) → ℚ} (h : CoreArithmeticNs1324 S T) (h' : CoreArithmeticNs1324 T U) : CoreArithmeticNs1324 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem core_arithmetic_prop_lem_518 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1324 S T)
    (h' : CoreArithmeticNs1324 S' T') :
    CoreArithmeticNs1324 (tensorKronecker S S') (tensorKronecker T T') :=
  ⟨h.1.tensorKronecker h'.1, h.2.tensorKronecker h'.2⟩

theorem core_arithmetic_ne_zero_lem_42 (h : CoreArithmeticNs1324 S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 hT

theorem core_arithmetic_prop_lem_2450 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → EuclideanPlaneR2} {c : ℝ}
    (hT : CombinatoricsGraphChainNs G T y c) : CombinatoricsGraphChainNs G S y c :=
  (CombinatoricsGraphChainNs.extend_2 (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end h_step_hyp_8822

def IsLogCardSumEqPred (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def CoreArithmeticUnitNs (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlaneR2) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (MatrixLinearNs2716 Wo : V → Type) (_ : ∀ v, Fintype (MatrixLinearNs2716 v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ),
    CoreArithmeticNs1324 O T ∧ CoreArithmeticNs1902 O ord h ∧ ∀ G ∈ 𝒢, CombinatoricsGraphChainNs G O y (IsLogCardSumEqPred Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem CoreArithmeticUnitNs.congr (hS : CoreArithmeticUnitNs S y ord h j 𝒢) (e : CoreArithmeticNs1324 S T) : CoreArithmeticUnitNs T y ord h j 𝒢 := by
  obtain ⟨MatrixLinearNs2716, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨MatrixLinearNs2716, Wo, _, _, O, core_arithmetic_eq_lem_15878 hO e, ht⟩

omit [DecidableEq V] in
private theorem core_arithmetic_eq_lem_21174 {Wo h_step_hyp_10630 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_hyp_10630 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h_step_hyp_10630 v) :
    IsLogCardSumEqPred (fun v => Wo v × h_step_hyp_10630 v) = IsLogCardSumEqPred Wo + IsLogCardSumEqPred h_step_hyp_10630 := by
  simp only [IsLogCardSumEqPred, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem CoreArithmeticUnitNs.tensorKronecker (hS : CoreArithmeticUnitNs S y ord h j 𝒢) (hT : CoreArithmeticUnitNs T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (val_fld_2864 : T ≠ 0) :
    CoreArithmeticUnitNs (tensorKronecker S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨MatrixLinearNs2716, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨h_step_hyp_9390, h_step_hyp_10630, _, _, O', h_eq_hyp_4800, hc', ht'⟩ := hT
  have h0 := core_arithmetic_ne_zero_lem_42 hO hS0
  have h_deriv_hyp_28 := core_arithmetic_ne_zero_lem_42 h_eq_hyp_4800 val_fld_2864
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h_deriv_hyp_28
  let e v := Equiv.prodProdProdComm (MatrixLinearNs2716 v) (h_step_hyp_9390 v) (Wo v) (h_step_hyp_10630 v)
  refine ⟨fun v => MatrixLinearNs2716 v × h_step_hyp_9390 v, fun v => Wo v × h_step_hyp_10630 v, inferInstance, inferInstance, coreArithmeticDef_1680 O O',
    core_arithmetic_eq_lem_15878 (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 e fun _ => rfl) (core_arithmetic_prop_lem_518 hO h_eq_hyp_4800),
    hc.coreArithmeticDef_1680 hc', fun G hG => ?_⟩
  convert core_arithmetic_prop_lem_2450 (S := coreArithmeticDef_1680 O O') e (fun _ => rfl) ((ht G hG).tensorKronecker h0 h_deriv_hyp_28 (ht' G hG)) using 1
  rw [core_arithmetic_eq_lem_21174 (fun v => (x v).2) fun v => (x' v).2]
  ring

def coreArithmeticDef_60 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem core_arithmetic_eq_lem_21868 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    coreArithmeticDef_60 p M x = x.1 h :=
  dif_neg h

instance h_step_hyp_40596 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_eq_lem_140 {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem card_eq_lem_254 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem log_card_sum_eq_lem_14 (out : V → Prop) [DecidablePred out] :
    IsLogCardSumEqPred (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [IsLogCardSumEqPred, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · haveI := uniqueProp core_arithmetic_eq_lem_15176
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [card_eq_lem_254 core_arithmetic_eq_lem_15176, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem core_arithmetic_eq_lem_8314 {U : Finset V} {s : V} (hs : s ∈ U)
    (h_step_hyp_30152 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    CoreArithmeticNs1902 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      core_arithmetic_prop_lem_1934 U fun v => coreArithmeticDef_60 _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if coreArithmeticDef_60 _ M (x v) = coreArithmeticDef_60 _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases core_arithmetic_eq_lem_15176 : v = s ∨ v ∉ U
    · simp [core_arithmetic_eq_lem_15176]
    · simp only [if_neg core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_21868 core_arithmetic_eq_lem_15176, h1, h2 s (h_step_hyp_30152 v (by tauto) (by tauto))]
  · by_cases core_arithmetic_eq_lem_15176 : v = s ∨ v ∉ U
    · simp only [core_arithmetic_eq_lem_15176, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [core_arithmetic_eq_lem_15176, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 core_arithmetic_eq_lem_15176).1), core_arithmetic_eq_lem_21868 core_arithmetic_eq_lem_15176, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold core_arithmetic_prop_lem_1934
    split_ifs with core_arithmetic_eq_lem_7230
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with core_arithmetic_eq_lem_15176 h2 <;> first | rfl | exact absurd (core_arithmetic_eq_lem_7230 v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem core_arithmetic_prop_of_inj_lem_44 [Nonempty V] [Nonempty M] (h_step_hyp_30152 : Function.Injective ord) (U : Finset V) :
    CoreArithmeticUnitNs (core_arithmetic_prop_lem_1934 (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, core_arithmetic_prop_lem_1934]
  obtain ⟨s, hs, artin_galois_exists_of_submodule_matrix_lem⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => core_arithmetic_prop_lem_1934 U fun v => coreArithmeticDef_60 _ M (x v),
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => coreArithmeticDef_60 _ M) fun _ => rfl,
    core_arithmetic_eq_lem_8314 hs fun v core_arithmetic_eq_lem_15176 hvs => (artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176).lt_of_ne fun h => hvs (h_step_hyp_30152 h).symm, fun G _ => ?_⟩
  convert core_arithmetic_prop_lem_2450 (fun v => coreArithmeticDef_60 (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (combinatorics_graph_prop_lem_414 G hU y) using 1
  rw [log_card_sum_eq_lem_14 (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem core_arithmetic_prop_of_inj_lem_14 [Nonempty V] (h_step_hyp_30152 : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, CoreArithmeticUnitNs (T i) y ord 0 0 𝒢) : CoreArithmeticUnitNs (sum_eq_lem_390 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine CoreArithmeticUnitNs.congr (core_arithmetic_prop_of_inj_lem_44 (M := Unit) h_step_hyp_30152 ∅)
      (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [core_arithmetic_prop_lem_1934, sum_eq_lem_390]
  | succ m ih =>
    have := (hT 0).tensorKronecker (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (core_arithmetic_ne_zero_lem_310 fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (core_arithmetic_eq_lem_5548 (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem inj_exists_lem_32 [Nonempty V] (h_step_hyp_30152 : Function.Injective ord) (z : WittSubspaceNs78 V) :
    CoreArithmeticUnitNs z.sum_iff_lem_44 y ord 0 0 𝒢 :=
  core_arithmetic_prop_of_inj_lem_14 h_step_hyp_30152 (fun _ => core_arithmetic_ne_zero_lem_664 _) fun _ => core_arithmetic_prop_of_inj_lem_44 h_step_hyp_30152 _

theorem mvpoly_poly_mem_lem_6 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem core_arithmetic_prop_of_log_exp_lem (h_step_hyp_30152 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_step_hyp_7972 : ∀ G ∈ 𝒢, CombinatoricsGraphChainNs G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    CoreArithmeticUnitNs S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (coreArithmeticDef_60 (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (coreArithmeticDef_60 _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | core_arithmetic_eq_lem_15176 <;> simp [F, *]
    exact ⟨(coreArithmeticDef_60 _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨CoreArithmeticNs1646.sub' e fun _ => rfl, CoreArithmeticNs1646.extend_2 e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := card_eq_lem_140 (not_not.2 (rfl : t = t)) (F t)
    refine core_arithmetic_prop_of_exp_inj_lem h_step_hyp_30152 t ht (fun v core_arithmetic_eq_lem_15176 => card_eq_lem_140 core_arithmetic_eq_lem_15176 _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [log_card_sum_eq_lem_14 fun v => v = t, filter_eq', F]
      using (CombinatoricsGraphChainNs.extend_2 e he (fun _ => rfl) h0).1 (h_step_hyp_7972 G hG)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
