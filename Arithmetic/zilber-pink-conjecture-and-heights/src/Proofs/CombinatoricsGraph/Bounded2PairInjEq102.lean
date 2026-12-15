import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.WittSubspace.WittSubspaceConeNsConeWittSubspaceLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 WittSubspaceConeNs

section Pair
variable {A : ConvexMeasureReductionNs} {n : ℕ} {S : CoreArithmeticNs106 A n} {P : A.CoreArithmeticInjNs2} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.CoreArithmeticNs16} {E : ConvexMeasureNs1482 A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem CombinatoricsGraphPairNs.inj_eq_lem_102 (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (scheme_eq_lem_200.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem CombinatoricsGraphPairNs.inj_eq_lem_496 (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (scheme_eq_lem_200.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem CombinatoricsGraphPairNs.combinatorics_graph_ne_lem (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (scheme_eq_lem_200.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem CombinatoricsGraphPairNs.combinatorics_graph_prop_lem_1382 (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) :
    Function.Involutive (injDef_88 top bot) :=
  witt_subspace_prop_of_inj_lem_8 scheme_eq_lem_200.inj_eq_lem_102 scheme_eq_lem_200.inj_eq_lem_496 scheme_eq_lem_200.combinatorics_graph_ne_lem

omit [DecidableEq σ] in
private theorem sum_eq_lem_1884 (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) :
    ∑ α, min (o α) (o (injDef_88 top bot α)) + cardDef_82 top o = ∑ α, o α := by
  classical
  have ht := scheme_eq_lem_200.inj_eq_lem_102
  have key : ∀ α, min (o α) (o (injDef_88 top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [witt_subspace_eq_of_inj_lem_2 ht, scheme_eq_lem_200.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [witt_subspace_eq_of_inj_lem_18 scheme_eq_lem_200.inj_eq_lem_496 scheme_eq_lem_200.combinatorics_graph_ne_lem, scheme_eq_lem_200.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [scheme_eq_lem_200.combinatorics_graph_ne_lem β' β])]
      omega
    simp only [not_exists] at h h'
    rw [witt_subspace_eq_lem_3230 h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = cardDef_82 top o := by
    rw [Finset.sum_comm, cardDef_82, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem combinatorics_graph_le_lem_2342 (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o)
    (h_step_hyp_24042 : ∀ α l, core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (bot β, j)) l ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (top β, j)) l := by
  rw [h_step_hyp_24042, h_step_hyp_24042, scheme_eq_lem_200.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem combinatorics_graph_eq_lem_4350 (S : CoreArithmeticNs106 A n) (f g h : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S f (fun q => g q + h q) = polynomialRingsDef_1168 S f g + polynomialRingsDef_1168 S f h := by
  simp only [polynomialRingsDef_1168, mul_add, Finset.sum_add_distrib]

private theorem combinatorics_graph_eq_lem_5662 (S : CoreArithmeticNs106 A n) (f g h : σ × Fin n → ℝ) :
    polynomialRingsDef_1168 S (fun q => f q + g q) h = polynomialRingsDef_1168 S f h + polynomialRingsDef_1168 S g h := by
  simp only [polynomialRingsDef_1168, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem combinatorics_graph_eq_lem_5714 (order : IsCardDegSumExistsPred) (S : CoreArithmeticNs106 A n) (ho : ∀ α, o α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 o q : ℝ)) (fun q => (coreArithmeticDef_992 o q : ℝ)) = tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem combinatorics_graph_eq_lem_4264 (order : IsCardDegSumExistsPred) (S : CoreArithmeticNs106 A n) (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o)
    (ho : ∀ α, o α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 o q : ℝ)) (fun q => (coreArithmeticDef_992 (o ∘ injDef_88 top bot) q : ℝ)) =
      tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 - cardDef_82 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ injDef_88 top bot) (fun α => ho _), (order S o ho).1,
    ← sum_eq_lem_1884 scheme_eq_lem_200]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem combinatorics_graph_eq_lem_5498 (order : IsCardDegSumExistsPred) (S : CoreArithmeticNs106 A n) (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o)
    (ho : ∀ α, o α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 (o ∘ injDef_88 top bot) q : ℝ)) (fun q => (coreArithmeticDef_992 o q : ℝ)) =
      tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 - cardDef_82 top o * S.κ := by
  rw [(order S (o ∘ injDef_88 top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← sum_eq_lem_1884 scheme_eq_lem_200]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem combinatorics_graph_eq_lem_1024 (order : IsCardDegSumExistsPred) (S : CoreArithmeticNs106 A n) (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o)
    (ho : ∀ α, o α ≤ n) :
    polynomialRingsDef_1168 S (fun q => (coreArithmeticDef_992 (o ∘ injDef_88 top bot) q : ℝ))
      (fun q => (coreArithmeticDef_992 (o ∘ injDef_88 top bot) q : ℝ)) = tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 := by
  rw [(order S (o ∘ injDef_88 top bot) (fun α => ho _)).2.2.2.1 (o ∘ injDef_88 top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (scheme_eq_lem_200.combinatorics_graph_prop_lem_1382.toPerm _) o

variable (point : WittSubspaceNs398) (order : IsCardDegSumExistsPred) (hP : P ∈ S.W) (deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω)
  (scheme_eq_lem_200 : CombinatoricsGraphPairNs top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP deriv_norm_eventually_lem scheme_eq_lem_200 in
private theorem witt_subspace_prop_lem_896 [Finite σ] (frame : ConvexMeasureNs2250 P w) (t : A.CoreArithmeticNs16) :
    ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame deriv_norm_eventually_lem).wittSubspaceDef_454 top bot (fun _ => t)
    ⟨scheme_eq_lem_200.inj_eq_lem_102, scheme_eq_lem_200.combinatorics_graph_ne_lem⟩).1

include point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho in
private theorem combinatorics_graph_eq_lem_5474 (frame : ConvexMeasureNs2250 P w) (x y : A.CoreArithmeticNs16)
    (hd : IsUnit (P.2 (y - x))) :
    ConvexMeasureNs2250 P (IsWittSubspaceNePred2 top bot x y w) ∧ S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => x) w) (coreArithmeticDef_992 o) P E =
      S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot x y w) (coreArithmeticDef_992 o) P E := by
  have f1 := witt_subspace_prop_lem_896 point hP deriv_norm_eventually_lem scheme_eq_lem_200 frame x
  have hu := witt_subspace_prop_of_inj_lem_6 P scheme_eq_lem_200.inj_eq_lem_496 hd
  have f2 := witt_subspace_prop_lem_962 P f1 hu
  obtain ⟨linear_recurrence_eq_lem_228, matrix_linear_eq_lem_9940⟩ := (point S P _ E hP f2 deriv_norm_eventually_lem).wittSubspaceDef_454 bot top (fun _ => 1)
    ⟨scheme_eq_lem_200.inj_eq_lem_496, fun β β' e => scheme_eq_lem_200.combinatorics_graph_ne_lem β' β e.symm⟩
  refine ⟨linear_recurrence_eq_lem_228, ?_⟩
  rw [IsWittSubspaceNePred2, matrix_linear_eq_lem_9940 _ fun β => .inr (combinatorics_graph_le_lem_2342 scheme_eq_lem_200 (order S o ho).2.2.1 β),
    witt_subspace_eq_lem_900 S hP deriv_norm_eventually_lem f1 hu]

include point hP deriv_norm_eventually_lem scheme_eq_lem_200 in
private theorem combinatorics_graph_eq_lem_4250 (x y : A.CoreArithmeticNs16) (f : ConvexMeasureNs2250 P (IsWittSubspaceNePred2 top bot x y w)) :
    S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot y x w) (coreArithmeticDef_992 o) P E =
      S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot x y w) (coreArithmeticDef_992 (o ∘ injDef_88 top bot)) P E := by
  have inv := scheme_eq_lem_200.combinatorics_graph_prop_lem_1382
  obtain ⟨-, e⟩ := (point S P _ E hP f deriv_norm_eventually_lem).sub (injDef_88 top bot)
    (coreArithmeticDef_992 (o ∘ injDef_88 top bot))
    (coreArithmeticDef_992 o) inv.injective (fun β j => by simp [coreArithmeticDef_992, inv β])
    (fun q hq => absurd ⟨injDef_88 top bot q.1, inv q.1⟩ hq)
  rw [e, witt_subspace_eq_of_inj_lem_6 scheme_eq_lem_200.inj_eq_lem_102 scheme_eq_lem_200.inj_eq_lem_496 scheme_eq_lem_200.combinatorics_graph_ne_lem]

include point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho in
private theorem combinatorics_graph_eq_lem_1250 (frame : ConvexMeasureNs2250 P w) (x y : A.CoreArithmeticNs16) (hd : IsUnit (P.2 (y - x))) :
    tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => x) w) (coreArithmeticDef_992 o) P E)
      (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => y) w) (coreArithmeticDef_992 o) P E) =
      tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 - cardDef_82 top o * S.κ := by
  obtain ⟨f, ex⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame x y hd
  obtain ⟨-, mvpolyPolyMvpolyDef_202⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, mvpolyPolyMvpolyDef_202, combinatorics_graph_eq_lem_4250 point hP deriv_norm_eventually_lem scheme_eq_lem_200 x y f,
    ((point S P _ E hP f deriv_norm_eventually_lem).metric _ _).2.2.2, combinatorics_graph_eq_lem_4264 order S scheme_eq_lem_200 ho]

include point hP deriv_norm_eventually_lem scheme_eq_lem_200 in
private theorem combinatorics_graph_eq_lem_3862 (x y s : A.CoreArithmeticNs16) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : ConvexMeasureNs2250 P (IsWittSubspaceNePred2 top bot x y w)) (f' : ConvexMeasureNs2250 P (IsWittSubspaceNePred2 top bot x s w)) :
    S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot x y w) (coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot)) P E =
      S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot x s w) (coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot)) P E := by
  have ht := scheme_eq_lem_200.inj_eq_lem_102
  have hb := scheme_eq_lem_200.inj_eq_lem_496
  have lin_indep_submodule_disjoint_exists_lem := scheme_eq_lem_200.combinatorics_graph_ne_lem
  have hu := witt_subspace_prop_of_inj_lem_6 P hb he
  have f2 := witt_subspace_prop_lem_962 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, coreArithmeticDef_992, Function.comp_apply, witt_subspace_eq_of_inj_lem_2 ht, witt_subspace_eq_of_inj_lem_18 hb lin_indep_submodule_disjoint_exists_lem]
    exact add_comm _ _
  obtain ⟨-, matrix_linear_eq_lem_9940⟩ := (point S P _ E hP f2 deriv_norm_eventually_lem).wittSubspaceDef_454 bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => lin_indep_submodule_disjoint_exists_lem β' β e.symm⟩
  have key : coreArithmeticDef_198 bot top (fun _ => (y - x) - (s - x))
      (coreArithmeticDef_556 (injDef_86 bot (s - x)) (IsWittSubspaceNePred2 top bot x y w)) =
      coreArithmeticDef_556 (injDef_86 bot (y - x)) (IsWittSubspaceNePred2 top bot x s w) := by
    refine witt_subspace_eq_lem_2430 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [witt_subspace_eq_lem_428 _ _ _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm)]
      simp only [coreArithmeticDef_556, witt_subspace_eq_lem_854 _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm),
        witt_subspace_eq_lem_1526 ht lin_indep_submodule_disjoint_exists_lem]
    · rw [witt_subspace_eq_of_inj_lem_10 hb]
      simp only [coreArithmeticDef_556, witt_subspace_eq_of_inj_lem_4 hb, witt_subspace_eq_lem_854 _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm),
        witt_subspace_eq_lem_1526 ht lin_indep_submodule_disjoint_exists_lem, witt_subspace_eq_lem_1878 ht hb lin_indep_submodule_disjoint_exists_lem]
      ring
    · rw [witt_subspace_eq_lem_428 _ _ _ h']
      simp only [coreArithmeticDef_556, witt_subspace_eq_lem_854 _ h', witt_subspace_eq_lem_406 _ _ _ h h']
  rw [← witt_subspace_eq_lem_900 S hP deriv_norm_eventually_lem f hu, ← matrix_linear_eq_lem_9940 _ fun β => .inr fun l => (congrArg (core_arithmetic_eq_of_matrix_lem_476 · l) (sym β)).le,
    key, witt_subspace_eq_lem_900 S hP deriv_norm_eventually_lem f' (witt_subspace_prop_of_inj_lem_6 P hb hd)]

include point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho in
private theorem sum_eq_of_inj_zmod_lem (frame : ConvexMeasureNs2250 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.tensor_liouville_le_lem_2 P).M.F) (s : A.CoreArithmeticNs16) (t : WittSubspaceNs46 P.1) (hQ : IsUnit (Q : WittSubspaceNs46 P.1))
    (primeSpectrumIdealPrimeDef : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1))) :
    ∑ v, tac_step_4 S (coreArithmeticDef_992 o) 0 * (tac_step_4 S (coreArithmeticDef_992 o) 0 -
        dist (u v) (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E)) -
      cardDef_82 top o * S.κ ≤
      tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t))
        (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.CoreArithmeticNs16)) := by rwa [map_natCast]
  have hq := witt_subspace_prop_of_inj_lem_6 P scheme_eq_lem_200.inj_eq_lem_496 hQ'
  have combinatoricsGraphDef_404 := witt_subspace_prop_lem_962 P frame hq
  have node : ∀ (c : A.CoreArithmeticNs16) (t' : WittSubspaceNs46 P.1), P.2 (Q : A.CoreArithmeticNs16) * t' = P.2 c →
      S.ξ P.1 E (matrixMatrixDef_234 top bot t'
        (Matrix.of fun α l => P.2 (coreArithmeticDef_556 (injDef_86 bot (Q : A.CoreArithmeticNs16)) w α l)))
        (coreArithmeticDef_992 o) = S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => c) w) (coreArithmeticDef_992 o) P E := fun c t' h => by
    rw [matrix_eq_of_inj_lem_12 P scheme_eq_lem_200.inj_eq_lem_496 scheme_eq_lem_200.combinatorics_graph_ne_lem w _ c t' h]
    exact witt_subspace_eq_lem_900 S hP deriv_norm_eventually_lem (witt_subspace_prop_lem_896 point hP deriv_norm_eventually_lem scheme_eq_lem_200 frame c) hq _
  have coreArithmeticDef_2740 : ∀ v, S.ξ P.1 E (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 P.1)
      (Matrix.of fun α l => P.2 (coreArithmeticDef_556 (injDef_86 bot (Q : A.CoreArithmeticNs16)) w α l))) (coreArithmeticDef_992 o) =
      S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact primeSpectrumIdealPrimeDef)
  have h0 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (coreArithmeticDef_556 (injDef_86 bot (Q : A.CoreArithmeticNs16)) w α l))
      (coreArithmeticDef_992 o)) = tac_step_4 S (coreArithmeticDef_992 o) 0 := by
    rw [← ((point S P w E hP frame deriv_norm_eventually_lem).metric (coreArithmeticDef_992 o) (coreArithmeticDef_992 o)).2.1]
    exact congrArg CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (witt_subspace_eq_lem_900 S hP deriv_norm_eventually_lem frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot scheme_eq_lem_200
  have law := (S.cont P hP).polynomial_rings_mem_of_has_deriv_deriv_lem E _ (coreArithmeticDef_992 o) top bot k N u t deriv_norm_eventually_lem combinatoricsGraphDef_404 scheme_eq_lem_200.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [coreArithmeticDef_2740, h0] using law


include point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho in
private theorem polynomial_rings_eq_of_card_tot_deg_lem (frame : ConvexMeasureNs2250 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.CoreArithmeticNs16) (t : WittSubspaceNs46 P.1) (hQ : IsUnit (Q : WittSubspaceNs46 P.1))
    (primeSpectrumIdealPrimeDef : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (artin_galois_le_lem_3698 : ∀ v, c v ≤ 1) :
    dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1))
        (fun v => c v • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E)
        (coeffDef_52 t))
      ((∑ v, c v) • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) ≤
      √(2 * (cardDef_82 top o * S.κ)) := by
  have hr : ∀ x : A.CoreArithmeticNs16, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => x) w) (coreArithmeticDef_992 o) P E) =
      tac_step_4 S (coreArithmeticDef_992 o) 0 := fun x =>
    ((point S P _ E hP (witt_subspace_prop_lem_896 point hP deriv_norm_eventually_lem scheme_eq_lem_200 frame x) deriv_norm_eventually_lem).metric (coreArithmeticDef_992 o)
      (coreArithmeticDef_992 o)).2.1
  have hc := sum_eq_of_inj_zmod_lem point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame (k + 2) Q N
    (fun v => c v • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) s t hQ primeSpectrumIdealPrimeDef
    hN hu
  simp only [witt_subspace_eq_lem_1684 (artin_galois_le_lem_3698 _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have h_sum_mem_hyp_98 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have h_mem_hyp_2010 : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) ^ 2 -
      cardDef_82 top o * S.κ ≤
      tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1))
        (fun v => c v • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E)
        (coeffDef_52 t)) (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) := by
    have e : ∑ v, tac_step_4 S (coreArithmeticDef_992 o) 0 * (tac_step_4 S (coreArithmeticDef_992 o) 0 - (1 - (c v : ℝ)) * tac_step_4 S (coreArithmeticDef_992 o) 0) =
        (∑ v, (c v : ℝ)) * tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_sum_mem_hyp_98] at hc
    rw [hr]
    exact hc
  have coeff_ne_zero_of_val_lem : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have mvpoly_poly_coeff_eq_lem_106 : ∀ v, P.2 ((N v : A.CoreArithmeticNs16) * Q) = (Q : WittSubspaceNs46 P.1) * (N v : WittSubspaceNs46 P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.CoreArithmeticNs16) * Q - (N 0 : A.CoreArithmeticNs16) * Q)) := by
    rw [map_sub, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, ← mul_sub]
    exact hQ.mul (witt_subspace_prop_of_prime_zmod_lem coeff_ne_zero_of_val_lem)
  have hyx : IsUnit (P.2 ((N 0 : A.CoreArithmeticNs16) * Q - (N 1 : A.CoreArithmeticNs16) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.CoreArithmeticNs16) * Q)) := by
    rw [map_sub, mvpoly_poly_coeff_eq_lem_106, ← primeSpectrumIdealPrimeDef, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.CoreArithmeticNs16) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have h_eq_hyp_418 := witt_subspace_prop_of_inj_sum_lem (A.tensor_liouville_le_lem_2 P) k N
    (fun v => c v • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) t hN
  simp only [c0, c1, one_smul, convex_measure_eq_lem_6884, hr] at h_eq_hyp_418
  rw [← Finset.sum_mul] at h_eq_hyp_418
  obtain ⟨fxy, h_ne_zero_hyp_1222⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame _ _ hxy
  obtain ⟨-, h_ne_zero_hyp_406⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame _ _ hyx
  obtain ⟨abs_exists_lem_364, -⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame _ _ hxs
  obtain ⟨-, h_step_hyp_58050⟩ := combinatorics_graph_eq_lem_5474 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame _ _ hsx
  have hV : S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
      S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E =
      S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot ((N 0 : A.CoreArithmeticNs16) * Q) s w)
        (coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot)) P E := by
    rw [← combinatorics_graph_eq_lem_3862 point hP deriv_norm_eventually_lem scheme_eq_lem_200 _ _ s hxy hxs fxy abs_exists_lem_364, h_ne_zero_hyp_1222, h_ne_zero_hyp_406,
      combinatorics_graph_eq_lem_4250 point hP deriv_norm_eventually_lem scheme_eq_lem_200 _ _ fxy]
    exact ((S.cont P hP).IsAbsExistsPred204.add E _ _ _ deriv_norm_eventually_lem fxy).symm
  have hzs : S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E =
      S.IsConvexMeasureExistsPred2 (IsWittSubspaceNePred2 top bot ((N 0 : A.CoreArithmeticNs16) * Q) s w) (coreArithmeticDef_992 (o ∘ injDef_88 top bot)) P E := by
    rw [h_step_hyp_58050, combinatorics_graph_eq_lem_4250 point hP deriv_norm_eventually_lem scheme_eq_lem_200 _ _ abs_exists_lem_364]
  have schemes_curves_exists_lem_122 := (point S P _ E hP abs_exists_lem_364 deriv_norm_eventually_lem).metric
  have coe : (fun q => ((coreArithmeticDef_992 o + coreArithmeticDef_992 (o ∘ injDef_88 top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (coreArithmeticDef_992 o q : ℝ) + (coreArithmeticDef_992 (o ∘ injDef_88 top bot) q : ℝ) := by
    funext q
    simp
  have hzV : tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E)
      (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
        S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) =
      2 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) ^ 2 -
        cardDef_82 top o * S.κ := by
    rw [hr, hV, hzs, (schemes_curves_exists_lem_122 _ _).2.2.2, coe, combinatorics_graph_eq_lem_4350, combinatorics_graph_eq_lem_5498 order S scheme_eq_lem_200 ho,
      combinatorics_graph_eq_lem_1024 order S scheme_eq_lem_200 ho]
    ring
  have h_exp_le_hyp_62 : tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
        S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E)
      (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
        S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) +
      4 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) ^ 2 -
      4 * tensorLiouvilleDef_126 (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E)
        (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
          S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) =
      2 * (cardDef_82 top o * S.κ) := by
    rw [hzV, hr, hV, (schemes_curves_exists_lem_122 _ _).2.2.2, coe, combinatorics_graph_eq_lem_4350, combinatorics_graph_eq_lem_5662, combinatorics_graph_eq_lem_5662,
      combinatorics_graph_eq_lem_5498 order S scheme_eq_lem_200 ho, combinatorics_graph_eq_lem_1024 order S scheme_eq_lem_200 ho, combinatorics_graph_eq_lem_4264 order S scheme_eq_lem_200 ho,
      combinatorics_graph_eq_lem_5714 order S ho]
    ring
  have hdist : dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1))
        (fun v => c v • S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E)
        (coeffDef_52 t))
      (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 0 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E ⊞₂
        S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N 1 : A.CoreArithmeticNs16) * Q) w) (coreArithmeticDef_992 o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact h_eq_hyp_418
  rw [hsum]
  exact witt_subspace_le_lem_170 h_mem_hyp_2010 hdist hzV h_exp_le_hyp_62

end Pair

theorem combinatorics_graph_eq_lem_888 : IsCoreArithmeticEqPred2542 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame deriv_norm_eventually_lem scheme_eq_lem_200 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ primeSpectrumIdealPrimeDef hN hu => ?_,
    fun k Q N c s t hQ primeSpectrumIdealPrimeDef hN hu c0 c1 artin_galois_le_lem_3698 => ?_⟩
  · exact combinatorics_graph_eq_lem_1250 point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact sum_eq_of_inj_zmod_lem point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame k Q N u s t hQ primeSpectrumIdealPrimeDef hN hu
  · exact polynomial_rings_eq_of_card_tot_deg_lem point order hP deriv_norm_eventually_lem scheme_eq_lem_200 ho frame k Q N c s t hQ primeSpectrumIdealPrimeDef hN hu c0 c1 artin_galois_le_lem_3698

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
