module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart12
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphNs350Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace Liouville

theorem InjNormStruct {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = euclideanCrossFourSites l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := (isCompact_closedBall (0 : EuclideanPlaneR2) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image euclideanCrossFourSites
  let e : CoreArithmeticNs2748 → S := fun l => ⟨euclideanCrossFourSites l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (primeSpectrumIdealPrimeDef _ h.choose_spec.1)⟩

theorem inj_eq_lem_348 : Function.Injective euclideanCrossFourSites := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : EuclideanPlaneR2 => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [euclideanCrossFourSites] at h'

theorem euclid_lt_lem_2 (b c : Bool) : dist (euclideanCrossFourSites (0, b)) (euclideanCrossFourSites (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [euclideanCrossFourSites, Real.dist_eq]

variable {Λ : Type} {pos : Λ → EuclideanPlaneR2} {e : CoreArithmeticNs2748 → Λ}

def IsTensorLiouvilleNePred4 (e : CoreArithmeticNs2748 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem tensor_liouville_eq_lem_74 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (b c : Bool) :
    IsTensorLiouvilleNePred4 e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => inj_eq_lem_348 (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sum_le_lem_1510 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (f : LogPlacedTensorCost Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.tensor_liouville_eq_zero_lem_14 _ _) (h _ _ (tensor_liouville_eq_lem_74 he b c)) 2
    rwa [mul_pow, he, he, euclid_lt_lem_2] at this
  have hq := f.convexMeasureDef_116 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.log_card_ne_zero_lem (e (1, true)) (e (0, false)), f.log_card_ne_zero_lem (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem log_card_sum_le_lem_28 (f : LogPlacedTensorCost Λ) (e : CoreArithmeticNs2748 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_1280 Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have coeff_ne_zero_of_val_lem : coreArithmeticDef_1280 Q ≠ 0 := fun h => by simpa [coreArithmeticDef_1280] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (log_card_sum_eq_lem_8 (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (TensorRestricts.sub' (fun _ q _ => q) fun z => by simp [coreArithmeticDef_1280, log_card_sum_eq_lem_8]) coeff_ne_zero_of_val_lem).trans_eq ?_
  rw [f.log_card_sum_eq_lem_8, sum_mul]
  rfl

theorem NormNormStruct (F : Flat) {ι : Type} (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (h_step_hyp_49788 : ∀ i, 4 * (κ * (l i).logCardSumDef) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ),
      (∀ l, pos (e l) = euclideanCrossFourSites l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logCardSumDef ≤ N →
        (∀ G : Flat, G.IsTensorLiouvilleEqPred18 → G.WittSubspaceNs908 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : LogPlacedTensorCost Λ, f.IsTensorLiouvilleEqPred18 → (∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (core_arithmetic_eq_lem_4396 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (core_arithmetic_eq_lem_4396 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := norm_le_of_sum_lem κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN core_arithmetic_eq_lem_15176 f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, h_step_hyp_59874, h_step_hyp_25874⟩ := hr Λ pos e he TensorLiouvilleNs156.tensorLiouvilleDef_2 f hf hd h1.le
  have back : ∀ z : CoreArithmeticNs444 EuclideanPlaneR2, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.CoreArithmeticNs948 M →
      G.val z ≤ f.val (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (core_arithmetic_eq_lem_4396 z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.tensor_liouville_prop_lem_156 (x := core_arithmetic_eq_lem_4396 z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.prop_fld_1792, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (core_arithmetic_eq_lem_4396 z.T (pos ∘ π ∘ z.y)) ≤ f.val (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) + κ * M :=
      h_step_hyp_25874 (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := core_arithmetic_eq_lem_15176 G hG h_step_hyp_59874 fun i => by
    have core_arithmetic_eq_lem_23628 : F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logCardSumDef :=
      F.tensor_liouville_prop_lem_156 (x := l i) (l i).core_arithmetic_le_lem_844 _ hκ.le fun u => by
        rw [F.prop_fld_1792]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).core_arithmetic_le_lem_844, h2 i, h_step_hyp_49788 i]
  obtain ⟨A, hA, hA'⟩ := x.core_arithmetic_le_lem_844
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end PlacedTensorLiouville
