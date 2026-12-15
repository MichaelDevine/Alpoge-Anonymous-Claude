module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680
public import Proofs.WittSubspace.LiouvilleMeasureExtractiClProdNeZero

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_step_hyp_8822
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem core_arithmetic_eq_lem_5548 (h : CoreArithmeticNs1324 S T) : CoreArithmeticNs1324 T S := ⟨h.2, h.1⟩

theorem core_arithmetic_eq_lem_15878 {U : (∀ v, Z v) → ℚ} (h : CoreArithmeticNs1324 S T) (h' : CoreArithmeticNs1324 T U) : CoreArithmeticNs1324 S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem core_arithmetic_prop_lem_518 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : CoreArithmeticNs1324 S T) (h' : CoreArithmeticNs1324 S' T') :
    CoreArithmeticNs1324 (tensorKronecker S S') (tensorKronecker T T') := ⟨h.1.tensorKronecker h'.1, h.2.tensorKronecker h'.2⟩

theorem core_arithmetic_ne_zero_lem_42 (h : CoreArithmeticNs1324 S T) (hT : T ≠ 0) : S ≠ 0 := h.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 hT

theorem core_arithmetic_prop_lem_2450 (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → EuclideanPlaneR2} {c : ℝ}
    (hT : CombinatoricsGraphChainNs G T y c) : CombinatoricsGraphChainNs G S y c :=
  (CombinatoricsGraphChainNs.extend_2 (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end h_step_hyp_8822

def IsLogCardSumEqPred (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def CoreArithmeticUnitNs (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlaneR2) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (MatrixLinearNs2716 Wo : V → Type) (_ : ∀ v, Fintype (MatrixLinearNs2716 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ),
    CoreArithmeticNs1324 O T ∧ CoreArithmeticNs1902 O ord h ∧ ∀ G ∈ 𝒢, CombinatoricsGraphChainNs G O y (IsLogCardSumEqPred Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem CoreArithmeticUnitNs.congr (hS : CoreArithmeticUnitNs S y ord h j 𝒢) (e : CoreArithmeticNs1324 S T) : CoreArithmeticUnitNs T y ord h j 𝒢 :=
  let ⟨MatrixLinearNs2716, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨MatrixLinearNs2716, Wo, i₁, i₂, O, core_arithmetic_eq_lem_15878 hO e, hc⟩

omit [DecidableEq V] in
private theorem core_arithmetic_eq_lem_21174 {Wo h_step_hyp_10630 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_hyp_10630 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, h_step_hyp_10630 v) : IsLogCardSumEqPred (fun v => Wo v × h_step_hyp_10630 v) = IsLogCardSumEqPred Wo + IsLogCardSumEqPred h_step_hyp_10630 := by
  rw [IsLogCardSumEqPred, IsLogCardSumEqPred, IsLogCardSumEqPred, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem CoreArithmeticUnitNs.tensorKronecker (hS : CoreArithmeticUnitNs S y ord h j 𝒢) (hT : CoreArithmeticUnitNs T y ord h' j' 𝒢) (hS0 : S ≠ 0) (val_fld_2864 : T ≠ 0) :
    CoreArithmeticUnitNs (tensorKronecker S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨MatrixLinearNs2716, Wo, _, _, O, hO, hc, h_step_hyp_7972⟩ := hS
  obtain ⟨h_step_hyp_9390, h_step_hyp_10630, _, _, O', h_eq_hyp_4800, hc', h_step_hyp_16906⟩ := hT
  have h0 := core_arithmetic_ne_zero_lem_42 hO hS0
  have h_deriv_hyp_28 := core_arithmetic_ne_zero_lem_42 h_eq_hyp_4800 val_fld_2864
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h_deriv_hyp_28
  have he : ∀ z, coreArithmeticDef_1680 O O' z = PlacedTensorLiouville.tensorKronecker O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, coreArithmeticDef_1680 O O', core_arithmetic_eq_lem_15878 (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 _ he) (core_arithmetic_prop_lem_518 hO h_eq_hyp_4800),
    hc.coreArithmeticDef_1680 hc', fun G hG => core_arithmetic_prop_lem_2450 _ he ?_⟩
  rw [core_arithmetic_eq_lem_21174 (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (h_step_hyp_7972 G hG).tensorKronecker h0 h_deriv_hyp_28 (h_step_hyp_16906 G hG)

def coreArithmeticDef_60 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem core_arithmetic_eq_lem_21868 {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    coreArithmeticDef_60 p M x = x.1 h := dite_eq_right h

instance h_step_hyp_40596 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_eq_lem_516 {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem card_eq_lem_140 {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_eq_lem_254 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := card_eq_lem_140 h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem log_card_sum_eq_lem_14 (out : V → Prop) [DecidablePred out] :
    IsLogCardSumEqPred (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [IsLogCardSumEqPred, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · rw [card_eq_lem_516 core_arithmetic_eq_lem_15176]
  · simp [card_eq_lem_254 core_arithmetic_eq_lem_15176]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem core_arithmetic_eq_lem_8314 {U : Finset V} {s : V} (hs : s ∈ U) (h_step_hyp_30152 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    CoreArithmeticNs1902 (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => core_arithmetic_prop_lem_1934 U fun v => coreArithmeticDef_60 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if coreArithmeticDef_60 _ M (x v) = coreArithmeticDef_60 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases core_arithmetic_eq_lem_15176 : v = s ∨ v ∉ U
    · simp only [core_arithmetic_eq_lem_15176, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 core_arithmetic_eq_lem_15176
      simp only [core_arithmetic_eq_lem_21868 core_arithmetic_eq_lem_15176, h1, h2 s (h_step_hyp_30152 v (not_not.1 hvU) hvs)]
  · by_cases core_arithmetic_eq_lem_15176 : v = s ∨ v ∉ U
    · simp only [ite_eq_left core_arithmetic_eq_lem_15176, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_eq_lem_254 (not_not.2 core_arithmetic_eq_lem_15176), Nat.cast_one]
    · simp only [ite_eq_right core_arithmetic_eq_lem_15176, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 core_arithmetic_eq_lem_15176).1),
        core_arithmetic_eq_lem_21868 core_arithmetic_eq_lem_15176, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, core_arithmetic_prop_lem_1934]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases core_arithmetic_eq_lem_15176 : v = s ∨ v ∉ U
      · exact ite_eq_left core_arithmetic_eq_lem_15176
      · rw [ite_eq_right core_arithmetic_eq_lem_15176, ite_eq_left (hx v (not_not.1 (not_or.1 core_arithmetic_eq_lem_15176).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem core_arithmetic_prop_of_inj_lem_44 [Nonempty V] [Nonempty M] (h_step_hyp_30152 : Function.Injective ord) (U : Finset V) :
    CoreArithmeticUnitNs (core_arithmetic_prop_lem_1934 (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : core_arithmetic_prop_lem_1934 (A := M) U = core_arithmetic_prop_lem_1934 {t} := funext fun z => by simp [core_arithmetic_prop_lem_1934, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this h_step_hyp_30152 {t} (singleton_nonempty t)
  obtain ⟨s, hs, artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => coreArithmeticDef_60 _ M) fun _ => rfl,
    core_arithmetic_eq_lem_8314 hs fun v core_arithmetic_eq_lem_15176 hvs => (artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176).lt_of_ne fun h => hvs (h_step_hyp_30152 h).symm,
    fun G _ => core_arithmetic_prop_lem_2450 (fun v => coreArithmeticDef_60 _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, log_card_sum_eq_lem_14 (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact combinatorics_graph_prop_lem_414 G hU y

end unit

private theorem core_arithmetic_prop_of_inj_lem_14 [Nonempty V] (h_step_hyp_30152 : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, CoreArithmeticUnitNs (T i) y ord 0 0 𝒢) : CoreArithmeticUnitNs (sum_eq_lem_390 T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (core_arithmetic_prop_of_inj_lem_44 (M := Unit) h_step_hyp_30152 ∅).congr (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [core_arithmetic_prop_lem_1934, sum_eq_lem_390]
  | succ m ih =>
    have h := (hT 0).tensorKronecker (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (core_arithmetic_ne_zero_lem_310 fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (core_arithmetic_eq_lem_5548 (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem inj_exists_lem_32 [Nonempty V] (h_step_hyp_30152 : Function.Injective ord) (z : WittSubspaceNs78 V) : CoreArithmeticUnitNs z.sum_iff_lem_44 y ord 0 0 𝒢 :=
  core_arithmetic_prop_of_inj_lem_14 h_step_hyp_30152 (fun _ => core_arithmetic_ne_zero_lem_664 _) fun _ => core_arithmetic_prop_of_inj_lem_44 h_step_hyp_30152 _

theorem mvpoly_poly_mem_lem_6 (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]⟩
  by_cases hu : u = t <;> by_cases core_arithmetic_eq_lem_15176 : v = t <;> simp_all [Fin.ext_iff.symm]

theorem core_arithmetic_prop_of_log_exp_lem (h_step_hyp_30152 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_step_hyp_7972 : ∀ G ∈ 𝒢, CombinatoricsGraphChainNs G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : CoreArithmeticUnitNs S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (coreArithmeticDef_60 (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (coreArithmeticDef_60 _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases core_arithmetic_eq_lem_15176 : v = t
      · subst core_arithmetic_eq_lem_15176
        simpa [B] using hA x hx
      · simp [B, core_arithmetic_eq_lem_15176]
    exact ⟨(coreArithmeticDef_60 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := card_eq_lem_140 (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨CoreArithmeticNs1646.sub' e fun _ => rfl, CoreArithmeticNs1646.extend_2 e he (fun _ => rfl) hrange⟩,
    core_arithmetic_prop_of_exp_inj_lem h_step_hyp_30152 t ht (fun v core_arithmetic_eq_lem_15176 => card_eq_lem_140 core_arithmetic_eq_lem_15176 _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (CombinatoricsGraphChainNs.extend_2 e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [log_card_sum_eq_lem_14 (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using h_step_hyp_7972 G hG

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
