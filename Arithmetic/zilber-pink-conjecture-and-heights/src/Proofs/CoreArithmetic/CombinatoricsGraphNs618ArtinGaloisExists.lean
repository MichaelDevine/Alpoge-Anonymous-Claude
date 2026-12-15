module
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumExists272
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem artin_galois_exists_of_prime_zmod_lem {P n : ℕ} (hP : P.Prime) (h_eq_hyp_7688 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst h_eq_hyp_7688
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have h_eq_hyp_4996 : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := h_eq_hyp_4996
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem sum_zmod_eq_lem_6 {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : convexMeasureDef_696 D q) :
    ρ (core_arithmetic_iff_lem_206 b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace CoreArithmeticNs2738

theorem zmod_ne_of_sum_lem {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : convexMeasureDef_696 D q) :
    ρ (core_arithmetic_iff_lem_206 b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [sum_zmod_eq_lem_6, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end CoreArithmeticNs2738

theorem zmod_ne_lem_74 {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) {Δ : Type}
    {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ ρ (core_arithmetic_iff_lem_206 b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have h_step_hyp_18884 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, h_step_hyp_57680⟩ := convex_measure_iff_lem_102.1 h_step_hyp_18884
  have h_step_hyp_2746 : Indep (mvpoly_poly_eq_lem_28 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : convexMeasureDef_696 D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  have h_eq_hyp_6170 := (Indep.convex_measure_eq_lem_18 h_step_hyp_2746.symm h_step_hyp_57680).2
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_32990, h_sum_hyp_8⟩ := ConvexMeasureNs72.abs_le_lem_580 hm hY h_eq_hyp_6170
  have hs := Indep.wittSubspaceDef_454 h_exp_le_hyp_114 h_step_hyp_32990 fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _), ?_⟩
  refine (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_).trans h_sum_hyp_8
  intro heq
  apply hω
  rw [CoreArithmeticNs2738.zmod_ne_of_sum_lem b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem core_arithmetic_exists_lem_980 {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → convexMeasureDef_696 D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o)
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → towerBound → convexMeasureDef_696 D m) (Q : (α : σ) → towerBound → (D → Fin (q α / m))),
      MatrixLinearNs1134 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (b α) (X α o) ≠
          core_arithmetic_iff_lem_206 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  CombinatoricsGraphNs996.combinatorics_graph_exists_lem_190 b hX IsConvexMeasureExistsPred82 hXZ hm

end AnalyticZeroFree.Field
