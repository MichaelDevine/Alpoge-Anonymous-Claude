module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticExists
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainCombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs698CombinatoricsGraphEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
set_option linter.unusedSectionVars false
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)]

def coreArithmeticDef_986 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev WittSubspaceNs64 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, coreArithmeticDef_986 q s.2 = s.1}

def IsSumEqPred34 (y : V → EuclideanPlaneR2) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlaneR2 := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def IsCoreArithmeticEqPred1196 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (m R : ℕ) :
    ConvexMeasureNs1988 (V → Fin m) ((∀ v, MatrixLinearNs2716 v) × Fin R) (∀ v, Wo v) (WittSubspaceNs64 V m) fun s => MatrixLinearNs2716 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem core_arithmetic_eq_of_inj_lem_98 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => coreArithmeticDef_986 q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [coreArithmeticDef_986, huv] using hu

private theorem core_arithmetic_eq_lem_20172 {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (WittSubspaceNs64 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [coreArithmeticDef_986, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_le_lem_232 (m : ℕ) :
    Fintype.card (WittSubspaceNs64 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : WittSubspaceNs64 V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (core_arithmetic_eq_lem_20172 (not_exists.1 h))
  choose u hu using hu
  let f : WittSubspaceNs64 V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨core_arithmetic_eq_lem_15176, h_step_hyp_24928⟩, ht⟩ := h
    rw [← h_step_hyp_24928] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) core_arithmetic_eq_lem_15176)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, core_arithmetic_eq_lem_15176, h_step_hyp_24928, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem norm_sum_le_lem_144 (y : V → EuclideanPlaneR2) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖IsSumEqPred34 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section h_step_hyp_2878
open CoreArithmeticNs698
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def IsCoreArithmeticExistsPred370 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × SurjStruct node) : WittSubspaceNs64 V m ⊕ A :=
  if h : ∃ q : V → Fin m, coreArithmeticDef_986 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem core_arithmetic_eq_lem_18796 (q : V → Fin m) (v : V) (a : SurjStruct node) :
    IsCoreArithmeticExistsPred370 node (coreArithmeticDef_986 q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, coreArithmeticDef_986 q' v = coreArithmeticDef_986 q v := ⟨q, rfl⟩
  rw [IsCoreArithmeticExistsPred370, dite_eq_left h, core_arithmetic_eq_of_inj_lem_98 v h.choose_spec]

private theorem core_arithmetic_eq_lem_3908 (s : WittSubspaceNs64 V m) (a : SurjStruct node) : IsCoreArithmeticExistsPred370 node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem core_arithmetic_eq_of_sum_lem_84 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : ConvexMeasureNs1988 B Z W P X) {node : A → B} (a₀ : SurjStruct node) (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => Z × W) p) :
    S.coreArithmeticDef_24 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [ConvexMeasureNs1988.coreArithmeticDef_24, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro coreArithmeticDef_610 hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (coreArithmeticDef_610.1 b, coreArithmeticDef_610.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem core_arithmetic_prop_of_surj_lem_12 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    TensorRestricts (tensorKronecker (sum_eq_lem_390 (X := fun _ _ => ∀ v, MatrixLinearNs2716 v × Wo v) fun t => IsCoreArithmeticNeZeroPred34 (IsCoreArithmeticExistsPred370 node t) T)
      (sum_eq_lem_390 (X := fun _ _ => Fin R) fun q => core_arithmetic_prop_lem_1934 (({a | node a = q} : Finset A).map .inr)))
      ((IsCoreArithmeticEqPred1196 T m R).coreArithmeticDef_24 node) := by
  classical
  obtain ⟨a₀⟩ := surj_sum_eq_lem hn
  refine TensorRestricts.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (coreArithmeticDef_986 (node a) v) v).1, x.2 (node a)), fun v => (x.1 (coreArithmeticDef_986 (node a) v) v).2))
    fun z => ?_
  simp only [core_arithmetic_eq_of_sum_lem_84 _ a₀, tensorKronecker, sum_eq_lem_390, IsCoreArithmeticNeZeroPred34, combinatorics_graph_eq_lem_62 T a₀, core_arithmetic_prop_lem_1934, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have h_step_hyp_4362 : ∀ v, (z (.inr a)).1 (coreArithmeticDef_986 q v) v = (z (.inr (a₀ q))).1 (coreArithmeticDef_986 q v) v := fun v => by
      simpa only [core_arithmetic_eq_lem_18796, Function.update_self] using h.1 (coreArithmeticDef_986 q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, h_step_hyp_4362, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [core_arithmetic_eq_lem_18796, core_arithmetic_eq_lem_18796]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [core_arithmetic_eq_lem_3908 ⟨(t, v), ht⟩, core_arithmetic_eq_lem_3908 ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t
    · simp only [IsCoreArithmeticExistsPred370, dite_eq_left ht, ht.choose_spec]
    · simp only [IsCoreArithmeticExistsPred370, dite_eq_right ht]

private theorem log_sum_le_of_surj_lem (G : Flat) {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : WittSubspaceNs64 V m → EuclideanPlaneR2) (pos : A → EuclideanPlaneR2) :
    ∑ t, G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T (SurjStruct node)) (Sum.elim y pos ∘ IsCoreArithmeticExistsPred370 node t)) +
      (∑ q, integralDef_36 (IsAbsLePred4 node pos q)) * Real.log R ≤ G.val (core_arithmetic_eq_lem_4396 ((IsCoreArithmeticEqPred1196 T m R).coreArithmeticDef_24 node) (Sum.elim y pos)) := by
  have := surj_sum_eq_lem hn
  refine le_trans ?_ (G.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_surj_lem_12 T R hn) _)
  rw [G.mul _ _ _ (core_arithmetic_ne_zero_lem_310 fun t => core_arithmetic_ne_zero_lem_774 _ h0) (core_arithmetic_ne_zero_lem_310 fun q => core_arithmetic_ne_zero_lem_664 _),
    G.sum_eq_lem_390 _ fun t => core_arithmetic_ne_zero_lem_774 _ h0, G.sum_eq_lem_390 _ fun q => core_arithmetic_ne_zero_lem_664 _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => core_arithmetic_le_lem_3434 _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [core_arithmetic_prop_of_surj_lem_6 G hn, Fintype.card_fin]

private theorem sum_eq_lem_1238 (y : V → EuclideanPlaneR2) (q : V → Fin m) (v : V) :
    IsSumEqPred34 y (coreArithmeticDef_986 q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [IsSumEqPred34, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [coreArithmeticDef_986, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem sum_prop_lem_8 (y : V → EuclideanPlaneR2) (pos : A → EuclideanPlaneR2) (p : V × SurjStruct node) :
    ∑ t, (Sum.elim (fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) pos (IsCoreArithmeticExistsPred370 node t p) - IsSumEqPred34 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (core_arithmetic_eq_of_inj_lem_98 p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [core_arithmetic_eq_lem_3908 ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [core_arithmetic_eq_lem_18796, sum_eq_lem_1238, Sum.elim_inr]

private theorem card_sum_le_of_surj_lem (G : Flat) {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (y : V → EuclideanPlaneR2) {c : ℝ} (h_step_hyp_7972 : CombinatoricsGraphChainNs G T y c)
    (hn : Function.Surjective node) (pos : A → EuclideanPlaneR2) :
    (m + 1) ^ Fintype.card V * G.val (core_arithmetic_eq_lem_4396 T y) + (∑ q, integralDef_36 (IsAbsLePred4 node pos q)) * c ≤ ∑ t,
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T (SurjStruct node)) (Sum.elim (fun s => IsSumEqPred34 y s.1) pos ∘ IsCoreArithmeticExistsPred370 node t)) := by
  have := surj_sum_eq_lem hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have val_fld_4070 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : SurjStruct node → EuclideanPlaneR2 := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.PolynomialRingsNs1990 k = ∑ q, integralDef_36 (IsAbsLePred4 node pos q) := by
    rw [convex_measure_eq_lem_1714 _ (inv_pos.2 val_fld_4070).le, integrable_abs_eq_zero_lem, sum_eq_of_surj_lem hn, mul_inv_cancel_left₀ val_fld_4070.ne']
  refine le_trans ?_ (card_sum_le_lem_164 G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (h_step_hyp_7972 _ k) val_fld_4070.le]
  · rw [hN, smul_add, smul_inv_smul₀ val_fld_4070.ne', ← sub_eq_add_neg, ← sum_prop_lem_8, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [IsSumEqPred34, Function.comp_apply]; abel

end h_step_hyp_2878

theorem card_exists_of_log_lem (G : Flat) [Nonempty V] {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) {c : ℝ}
    (h_step_hyp_7972 : CombinatoricsGraphChainNs G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (core_arithmetic_eq_lem_4396 T y) - ε) ≤
        G.val (core_arithmetic_eq_lem_4396 (((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ) fun s => IsSumEqPred34 y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have coeff_ne_zero_of_val_lem : IsCoreArithmeticEqPred1196 T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [IsCoreArithmeticEqPred1196] using hx
  refine core_arithmetic_exists_of_log_surj_lem G coeff_ne_zero_of_val_lem _ _ (fun A _ _ node pos hn => ?_) hε
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have h_step_hyp_52066 : 0 ≤ ∑ q, integralDef_36 (IsAbsLePred4 node pos q) :=
    sum_nonneg fun q _ => abs_le_lem_2134 ((Set.toFinite _).image _).isBounded
  have h_tendsto_hyp_12 := mul_le_mul_of_nonneg_left hc h_step_hyp_52066
  have mvpoly_poly_tot_deg_le_lem_206 := log_sum_le_of_surj_lem G h0 R hn (fun s => IsSumEqPred34 y s.1) pos
  have h_eq_hyp_9116 := card_sum_le_of_surj_lem G y h_step_hyp_7972 hn pos
  rw [diff_on_diff_exists_lem_8]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
