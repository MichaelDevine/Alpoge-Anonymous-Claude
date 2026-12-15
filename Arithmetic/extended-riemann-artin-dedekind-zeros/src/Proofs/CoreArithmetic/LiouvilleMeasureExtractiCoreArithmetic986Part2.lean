module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticExistsPart4
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainCombinatoricsGraphNe
import Proofs.CoreArithmetic.CoreArithmeticNs698CombinatoricsGraphEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
set_option linter.unusedSectionVars false
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)]
  [∀ v, Fintype (Wo v)]

def coreArithmeticDef_986 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev WittSubspaceNs64 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, coreArithmeticDef_986 q s.2 = s.1}

def IsSumEqPred34 (y : V → EuclideanPlaneR2) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlaneR2 :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def IsCoreArithmeticEqPred1196 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (m R : ℕ) :
    ConvexMeasureNs1988 (V → Fin m) ((∀ v, MatrixLinearNs2716 v) × Fin R) (∀ v, Wo v) (WittSubspaceNs64 V m)
      fun s => MatrixLinearNs2716 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, coreArithmeticDef_986 q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem core_arithmetic_eq_of_inj_lem_98 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => coreArithmeticDef_986 q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [coreArithmeticDef_986, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (WittSubspaceNs64 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [coreArithmeticDef_986, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_le_lem_232 (m : ℕ) :
    Fintype.card (WittSubspaceNs64 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : WittSubspaceNs64 V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : WittSubspaceNs64 V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨core_arithmetic_eq_lem_15176, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) core_arithmetic_eq_lem_15176))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, core_arithmetic_eq_lem_15176] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem norm_sum_le_lem_144 (y : V → EuclideanPlaneR2) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖IsSumEqPred34 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [IsSumEqPred34, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section h_step_hyp_2878
open CoreArithmeticNs698
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def IsCoreArithmeticExistsPred370 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × SurjStruct node) :
    WittSubspaceNs64 V m ⊕ A :=
  if h : ∃ q : V → Fin m, coreArithmeticDef_986 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem core_arithmetic_eq_lem_18796 (q : V → Fin m) (v : V) (a : SurjStruct node) :
    IsCoreArithmeticExistsPred370 node (coreArithmeticDef_986 q v) (v, a) = .inr (a q) := by
  have h : ∃ q', coreArithmeticDef_986 q' v = coreArithmeticDef_986 q v := ⟨q, rfl⟩
  simp only [IsCoreArithmeticExistsPred370, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (core_arithmetic_eq_of_inj_lem_98 v h.choose_spec)

open Classical in
private theorem core_arithmetic_eq_of_sum_lem_84 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : ConvexMeasureNs1988 B Z W P X) {node : A → B} (a₀ : SurjStruct node)
    (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => Z × W) p) :
    S.coreArithmeticDef_24 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [ConvexMeasureNs1988.coreArithmeticDef_24, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ coeff_ne_zero_of_val_lem
    refine if_neg fun h => coeff_ne_zero_of_val_lem ?_
    simp only [h, (a₀ _).2]

private theorem core_arithmetic_prop_of_surj_lem_12 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    TensorRestricts (tensorKronecker (sum_eq_lem_390 (X := fun _ _ => ∀ v, MatrixLinearNs2716 v × Wo v) fun t => IsCoreArithmeticNeZeroPred34 (IsCoreArithmeticExistsPred370 node t) T)
      (sum_eq_lem_390 (X := fun _ _ => Fin R) fun q => core_arithmetic_prop_lem_1934 (({a | node a = q} : Finset A).map .inr)))
      ((IsCoreArithmeticEqPred1196 T m R).coreArithmeticDef_24 node) := by
  obtain ⟨a₀⟩ := surj_sum_eq_lem hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine TensorRestricts.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (coreArithmeticDef_986 (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (coreArithmeticDef_986 (node a) v) v).2)) fun x => ?_
  rw [core_arithmetic_eq_of_sum_lem_84 _ a₀]
  simp only [tensorKronecker, sum_eq_lem_390]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [IsCoreArithmeticEqPred1196]
      refine prod_congr rfl fun t _ => ?_
      rw [IsCoreArithmeticNeZeroPred34, combinatorics_graph_eq_lem_62 T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, coreArithmeticDef_986 q v = t
        · rw [IsCoreArithmeticExistsPred370, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [IsCoreArithmeticExistsPred370, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, coreArithmeticDef_986 q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, core_arithmetic_eq_lem_18796, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [IsCoreArithmeticExistsPred370, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [core_arithmetic_prop_lem_1934, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, coeff_ne_zero_of_val_lem⟩ := hP
    by_cases core_arithmetic_eq_lem_15176 : ∀ v, (x (.inr a)).1 (coreArithmeticDef_986 (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (coreArithmeticDef_986 (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [core_arithmetic_prop_lem_1934, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact coeff_ne_zero_of_val_lem (by simp [ha₀, core_arithmetic_eq_lem_15176, hl])
    · push_neg at core_arithmetic_eq_lem_15176
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15176
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (coreArithmeticDef_986 (node a) v)) ?_) _
      rw [IsCoreArithmeticNeZeroPred34, combinatorics_graph_eq_lem_62 T a₀, if_neg]
      intro h
      exact core_arithmetic_eq_lem_15176 (by simpa [core_arithmetic_eq_lem_18796] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem log_sum_le_of_surj_lem (G : Flat) {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : WittSubspaceNs64 V m → EuclideanPlaneR2) (pos : A → EuclideanPlaneR2) :
    ∑ t, G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T (SurjStruct node)) (Sum.elim y pos ∘ IsCoreArithmeticExistsPred370 node t)) +
      (∑ q, integralDef_36 (IsAbsLePred4 node pos q)) * Real.log R ≤
        G.val (core_arithmetic_eq_lem_4396 ((IsCoreArithmeticEqPred1196 T m R).coreArithmeticDef_24 node) (Sum.elim y pos)) := by
  haveI := surj_sum_eq_lem hn
  have h1 t : IsCoreArithmeticNeZeroPred34 (IsCoreArithmeticExistsPred370 node t) T ≠ 0 := core_arithmetic_ne_zero_lem_774 _ h0
  have h2 q :
      core_arithmetic_prop_lem_1934 (V := WittSubspaceNs64 V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    core_arithmetic_ne_zero_lem_664 _
  refine le_trans ?_
    (G.mono _ _ _ (core_arithmetic_prop_of_surj_lem_12 T R hn) (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_310 h1) (core_arithmetic_ne_zero_lem_310 h2)))
  rw [G.mul _ _ _ (core_arithmetic_ne_zero_lem_310 h1) (core_arithmetic_ne_zero_lem_310 h2), G.sum_eq_lem_390 _ h1, G.sum_eq_lem_390 _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => core_arithmetic_le_lem_3434 G.toLogPlacedTensorCost _ T _)
    (sum_congr rfl fun q _ => by rw [core_arithmetic_prop_of_surj_lem_6 G hn, Fintype.card_fin]).le

private theorem sum_prop_lem_8 (y : V → EuclideanPlaneR2) (pos : A → EuclideanPlaneR2) (p : V × SurjStruct node) :
    ∑ t, (Sum.elim (fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) pos (IsCoreArithmeticExistsPred370 node t p) -
      IsSumEqPred34 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (core_arithmetic_eq_of_inj_lem_98 v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [IsCoreArithmeticExistsPred370, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((coreArithmeticDef_986 q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [coreArithmeticDef_986, hu, add_smul]
  simp [core_arithmetic_eq_lem_18796, IsSumEqPred34, e, sum_sub_distrib]

private theorem card_sum_le_of_surj_lem (G : Flat) {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (y : V → EuclideanPlaneR2) {c : ℝ}
    (h_step_hyp_7972 : CombinatoricsGraphChainNs G T y c) (hn : Function.Surjective node) (pos : A → EuclideanPlaneR2) :
    (m + 1) ^ Fintype.card V * G.val (core_arithmetic_eq_lem_4396 T y) + (∑ q, integralDef_36 (IsAbsLePred4 node pos q)) * c ≤ ∑ t,
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T (SurjStruct node))
        (Sum.elim (fun s => IsSumEqPred34 y s.1) pos ∘ IsCoreArithmeticExistsPred370 node t)) := by
  haveI := surj_sum_eq_lem hn
  set N : ℝ := (m + 1) ^ Fintype.card V with h_tot_deg_le_hyp_6
  have hN : 0 < N := by positivity
  set P : EuclideanPlaneR2 := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := h_step_hyp_7972 (SurjStruct node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.PolynomialRingsNs1990 (fun a : SurjStruct node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, integralDef_36 (IsAbsLePred4 node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [integrable_abs_eq_zero_lem, convex_measure_eq_lem_1714 _ (inv_nonneg.2 hN.le), sum_eq_of_surj_lem hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [h_tot_deg_le_hyp_6]
  have h2 := card_sum_le_lem_164 G (IsSumEqPred36 T (SurjStruct node))
    (fun t => Sum.elim (fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) pos ∘ IsCoreArithmeticExistsPred370 node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := sum_prop_lem_8 y pos p
      simp only [Function.comp, IsSumEqPred34, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end h_step_hyp_2878

theorem card_exists_of_log_lem (G : Flat) [Nonempty V] {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlaneR2)
    {c : ℝ} (h_step_hyp_7972 : CombinatoricsGraphChainNs G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (core_arithmetic_eq_lem_4396 T y) - ε) ≤
        G.val (core_arithmetic_eq_lem_4396 (((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ) fun s => IsSumEqPred34 y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have h_deriv_hyp_28 : IsCoreArithmeticEqPred1196 T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine core_arithmetic_exists_of_log_surj_lem G h_deriv_hyp_28 _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have h_le_hyp_5670 : 0 ≤ ∑ b, integralDef_36 (IsAbsLePred4 node pos b) :=
    sum_nonneg fun b _ => abs_le_lem_2134 ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [card_sum_le_of_surj_lem G y h_step_hyp_7972 hn pos, log_sum_le_of_surj_lem G h0 R hn (fun s => IsSumEqPred34 y s.1) pos,
    mul_le_mul_of_nonneg_left hc h_le_hyp_5670]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
