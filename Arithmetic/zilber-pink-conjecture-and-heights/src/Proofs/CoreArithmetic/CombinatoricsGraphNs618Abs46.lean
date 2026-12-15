module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart8
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeZmodZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart21

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

def absDef_46 (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def coreArithmeticDef_1562 {g : CoreArithmeticNs2422} {Lp : ℕ} (t : TowerConstants g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.absDef_46 k α)).convex_measure_eq_lem_2594

def coreArithmeticDef_1708 (k : ℕ) (v : towerBound → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → towerBound → ℤ :=
  fun α => α.elim v fun β => L.IsCoreArithmeticLtPred26 k (L.absDef_46 k (some β))

def IsCoreArithmeticLtPred38 (c : ℤ) (k : ℕ) (v : towerBound → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → towerBound → ℤ :=
  fun α => α.elim v fun β => L.IsCoreArithmeticLtPred8 c k (L.absDef_46 k (some β))


private theorem core_arithmetic_eq_lem_10672 (k : ℕ) (hk : k < L.n) (v : towerBound → ℤ) :
    L.coreArithmeticDef_1708 k v = fun α => α.elim v fun β => core_arithmetic_iff_lem_206 (ArtinGaloisNs2200.absZmodDef_2 L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 L k hk (.inl a)).symm
  · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 L k hk (.inr b)).symm

private theorem core_arithmetic_eq_lem_19976 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : towerBound → ℤ) :
    L.IsCoreArithmeticLtPred38 c k v = fun α => α.elim v fun β => core_arithmetic_iff_lem_206 (ArtinGaloisNs2200.absZmodDef_38 L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 L hc k hk (.inl a)).symm
  · exact (ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 L hc k hk (.inr b)).symm

theorem core_arithmetic_prop_lem_3194 (hR : IsPrimeCardExistsPred2) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (Lp : ℕ) (t : TowerConstants g Lp)
    (L : CoreArithmeticNs884) (G₀ e₀ ε₀ : ℝ), L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.coreArithmeticDef_1708 k (core_arithmetic_iff_lem_206 (L.X k))) x →
      w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.coreArithmeticDef_1708 k (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) x' →
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLtPred38 c' k (core_arithmetic_iff_lem_206 (L.X k))) x →
      w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t k) (L.IsCoreArithmeticLtPred38 c' k (L.small (L.coreArithmeticDef_1846 c') k)) x' →
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := ArtinGaloisNs2200.zmod_eq_lem_860 L
  have hτ := sc.core_arithmetic_lt_lem_244
  have hT := sc.artin_galois_le_lem_1846
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := t.core_arithmetic_le_lem_320 (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.absDef_46 k (some (.inr ideal_zmod_eventually_lem)) = L.n - k - 1 := by simp only [absDef_46, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.absDef_46 k none)).f i =
      (t.trunc (L.n - L.absDef_46 k (some (.inr ideal_zmod_eventually_lem)))).f i + 1 := by
    rw [e1]
    exact val_fld_1682
  have core_arithmetic_exists_lem_718 : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.absDef_46 k none)).f i =
      (t.trunc (L.n - L.absDef_46 k (some (.inr ideal_zmod_eventually_lem)))).f i := by
    rw [e1]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_170
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.absDef_46 k α)).f i ≤ sc.n :=
    fun α i => (t.core_arithmetic_eq_zero_lem_486 _ i).trans ((Nat.sub_le _ _).trans hF.inj_le_lem_42)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (Fintype.card ((ArtinGaloisNs2200.ZmodStruct30 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ArtinGaloisNs2200.card_le_lem_76 L k)).trans (ArtinGaloisNs2200.exp_le_lem_394 L hF (by nlinarith))
  have h_step_hyp_34514 : (Fintype.card ((ArtinGaloisNs2200.ZmodStruct56 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (ArtinGaloisNs2200.card_le_lem_754 L k)).trans (ArtinGaloisNs2200.exp_le_lem_394 L hF (by nlinarith))
  have hN : ((L.CoreArithmeticNs3984 k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (ArtinGaloisNs2200.exp_le_lem_10 L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.prop_fld_2184; omega)
      (by omega)).2
  have h_lt_hyp_562 : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.card_le_fld_20
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have norm_le_lem_540 : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have h_log_le_hyp_998 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have h_step_hyp_61424 : ∀ Y : towerBound → ℤ, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (L.X k) ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => h (by simp)]
    linarith
  have h_step_hyp_58468 : ∀ a : Fin k, IsConvexMeasureEqPred184 (L.X a) ((ArtinGaloisNs2200.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have h_step_hyp_61370 : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.CoreArithmeticNs3984 a : ℕ) : ℝ) ∧
      ((L.CoreArithmeticNs3984 a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact ArtinGaloisNs2200.exp_le_lem_10 L hF (by have := L.prop_fld_2184; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := ArtinGaloisNs2200.abs_lt_lem_520 L k
    rw [dist_comm]
    refine H w sc g hF.exp_eventually_lem_18 L.q₀ hF.prop_fld_2394 (Fin k) (Fin (L.n - k)) ideal_zmod_eventually_lem hcard
      (fun α => t.trunc (L.n - L.absDef_46 k α)) (fun _ _ => rfl) hf l Lp hw1 core_arithmetic_exists_lem_718 hF.contNormDef
      (L.CoreArithmeticNs3984 k) ((ArtinGaloisNs2200.ZmodStruct30 L k)) ((ArtinGaloisNs2200.ZmodStruct56 L k)) (L.X k) ((ArtinGaloisNs2200.low L k)) ((ArtinGaloisNs2200.high L k)) polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514 ((ArtinGaloisNs2200.artin_galois_eq_lem_598 L k hk))
      ((ArtinGaloisNs2200.absZmodDef_18 L k)) ((ArtinGaloisNs2200.absZmodDef_2 L k)) ?_ h_step_hyp_58468 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ h_log_le_hyp_998 ?_ (core_arithmetic_iff_lem_206 (L.X k)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)
      (ArtinGaloisNs2200.convex_measure_eq_of_zmod_lem_636 (ArtinGaloisNs2200.core_arithmetic_lt_lem_724 L hk)) ?_ (h_step_hyp_61424 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ArtinGaloisNs2200.core_arithmetic_lt_lem_724 L (by have := a.2; omega)
      · exact L.core_arithmetic_le_lem_5482 (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine ArtinGaloisNs2200.convex_measure_eq_lem_5464 (L.core_arithmetic_le_lem_1174 (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [ArtinGaloisNs2200.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact h_step_hyp_61370 a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact ArtinGaloisNs2200.exp_le_lem_10 L hF (by have := L.prop_fld_2184; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.card_exists_lem_28 hk.le ((P : ℕ) ^ sc.n)
      refine ArtinGaloisNs2200.zmod_prop_lem_42 L k hk ((ArtinGaloisNs2200.absZmodDef_2 L k)) (L.IsCoreArithmeticLtPred26 k) ((ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 L k hk)) _ E hE (hpr.trans ?_)
      have := ArtinGaloisNs2200.convex_measure_le_of_prime_lem_34 L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine ArtinGaloisNs2200.convex_measure_le_lem_3324 L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.artin_galois_le_lem_2964; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.prop_fld_350
        have := L.artin_galois_le_lem_2964
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (ArtinGaloisNs2200.exp_le_lem_394 L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.core_arithmetic_le_lem_558 hk.le]
      exact ArtinGaloisNs2200.convex_measure_eq_of_zmod_lem_636 (L.core_arithmetic_le_lem_5482 hk.le)
    · have e : core_arithmetic_iff_lem_206 ((ArtinGaloisNs2200.absZmodDef_2 L k) (.inr ideal_zmod_eventually_lem)) = L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) := by
        rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5984 L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.card_ne_lem_30 hk).trans h_lt_hyp_562
    · rw [L.core_arithmetic_eq_lem_10672 k hk] at hx
      exact hx
    · rw [L.core_arithmetic_eq_lem_10672 k hk] at hx'
      exact hx'
  · have := ArtinGaloisNs2200.abs_eq_lem_384 L k
    rw [dist_comm]
    refine H w sc g hF.exp_eventually_lem_18 L.q₀ hF.prop_fld_2394 (Fin k) (Fin (L.n - k)) ideal_zmod_eventually_lem hcard
      (fun α => t.trunc (L.n - L.absDef_46 k α)) (fun _ _ => rfl) hf l Lp hw1 core_arithmetic_exists_lem_718 hF.contNormDef
      (L.CoreArithmeticNs3984 k) ((ArtinGaloisNs2200.ZmodStruct30 L k)) ((ArtinGaloisNs2200.ZmodStruct56 L k)) (L.X k) ((ArtinGaloisNs2200.low L k)) ((ArtinGaloisNs2200.high L k)) polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514 ((ArtinGaloisNs2200.artin_galois_eq_lem_598 L k hk))
      ((ArtinGaloisNs2200.IsAbsZmodLtPred L k)) ((ArtinGaloisNs2200.absZmodDef_38 L c' k)) ?_ h_step_hyp_58468 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ h_log_le_hyp_998 ?_ (core_arithmetic_iff_lem_206 (L.X k))
      (L.small (L.coreArithmeticDef_1846 c') k) (ArtinGaloisNs2200.convex_measure_eq_of_zmod_lem_636 (ArtinGaloisNs2200.core_arithmetic_lt_lem_724 L hk)) ?_ (h_step_hyp_61424 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact ArtinGaloisNs2200.core_arithmetic_lt_lem_724 L (by have := a.2; omega)
      · have := b.2
        show MatrixLinearNs1134 (matrixLinearDef_666 _ (L.IsCoreArithmeticLtPred8 c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine ArtinGaloisNs2200.convex_measure_prop_lem_572 (m := L.CoreArithmeticNs3984 (k + 1 + b)) (by simp [ArtinGaloisNs2200.IsAbsZmodLtPred, h]) ?_
          rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5954 L c' (by omega) h]
          exact L.core_arithmetic_eq_lem_3608 hc' h
        · refine ArtinGaloisNs2200.convex_measure_prop_lem_572 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [ArtinGaloisNs2200.IsAbsZmodLtPred, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, ArtinGaloisNs2200.combinatorics_graph_eq_lem_2982 L c' hk, ArtinGaloisNs2200.convex_measure_eq_zero_lem_646 L]
          exact ArtinGaloisNs2200.core_arithmetic_eq_lem_18450 L
    · intro b ω ω' e
      have := b.2
      show matrixLinearDef_666 _ (L.IsCoreArithmeticLtPred8 c' k (k + 1 + b)) ω = matrixLinearDef_666 _ (L.IsCoreArithmeticLtPred8 c' k (k + 1 + b)) ω'
      simp only [ArtinGaloisNs2200.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5954 L c' (by omega) h]
        refine ArtinGaloisNs2200.convex_measure_eq_lem_5464 (L.core_arithmetic_le_lem_1280 c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, ArtinGaloisNs2200.combinatorics_graph_eq_lem_2982 L c' hk]
        simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, e.2.2]
    · rintro (a | b)
      · exact h_step_hyp_61370 a
      · have := b.2
        simp only [ArtinGaloisNs2200.IsAbsZmodLtPred, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact ArtinGaloisNs2200.exp_le_lem_10 L hF (by have := L.prop_fld_2184; omega) (by omega)
        · exact ArtinGaloisNs2200.exp_le_lem_10 L hF le_rfl (by have := L.prop_fld_2184; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.card_exists_lem_40 hc' hk.le ((P : ℕ) ^ sc.n)
      exact ArtinGaloisNs2200.zmod_prop_lem_42 L k hk ((ArtinGaloisNs2200.absZmodDef_38 L c' k)) (L.IsCoreArithmeticLtPred8 c' k) ((ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 L hc' k hk)) _ E hE
        (hpr.trans (ArtinGaloisNs2200.convex_measure_le_of_prime_lem_34 L hF hP))
    · simp only [ArtinGaloisNs2200.IsAbsZmodLtPred, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine ArtinGaloisNs2200.convex_measure_le_lem_3324 L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine ArtinGaloisNs2200.convex_measure_le_lem_3324 L hF ?_
        have := L.prop_fld_2184
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (ArtinGaloisNs2200.exp_le_lem_394 L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.artin_galois_le_lem_2964; omega))
    · rw [← L.core_arithmetic_eq_lem_14672 hc' hk]
      exact ArtinGaloisNs2200.convex_measure_eq_of_zmod_lem_636 (L.core_arithmetic_eq_lem_3608 hc' hk)
    · have e : core_arithmetic_iff_lem_206 ((ArtinGaloisNs2200.absZmodDef_38 L c' k) (.inr ideal_zmod_eventually_lem)) = L.IsCoreArithmeticLtPred8 c' k (k + 1) := by
        rw [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5888 L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (ArtinGaloisNs2200.convex_measure_le_lem_1328 fun ω h => ?_) ((L.core_arithmetic_ne_lem_140 hc' hk).trans h_lt_hyp_562)
      split_ifs at h with h1
      · rwa [ArtinGaloisNs2200.combinatorics_graph_eq_lem_5954 L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.coreArithmeticDef_1846 c') L.n = L.coreArithmeticDef_1846 c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, ArtinGaloisNs2200.combinatorics_graph_eq_lem_2982      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [coreArithmeticDef_1846]
        ring
    · rw [L.core_arithmetic_eq_lem_19976 hc' k hk] at hx
      exact hx
    · rw [L.core_arithmetic_eq_lem_19976 hc' k hk] at hx'
      exact hx'

end CoreArithmeticNs884
end AnalyticZeroFree
