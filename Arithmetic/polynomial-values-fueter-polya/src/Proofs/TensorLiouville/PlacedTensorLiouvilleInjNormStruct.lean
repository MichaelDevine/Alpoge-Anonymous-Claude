module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphNs350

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
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanPlaneR2) 1) hκ
  set S : Finset EuclideanPlaneR2 := ht.toFinset ∪ univ.image euclideanCrossFourSites
  let e : CoreArithmeticNs2748 → S := fun l => ⟨euclideanCrossFourSites l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have h_step_hyp_47996 : ∀ p : EuclideanPlaneR2, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : EuclideanPlaneR2)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (primeSpectrumIdealPrimeDef hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using h_step_hyp_47996
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem inj_eq_lem_348 : Function.Injective euclideanCrossFourSites := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : EuclideanPlaneR2 => p 0) h
  have h1 := congrArg (fun p : EuclideanPlaneR2 => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanCrossFourSites]

theorem euclid_lt_lem_2 (b c : Bool) : dist (euclideanCrossFourSites (0, b)) (euclideanCrossFourSites (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [euclideanCrossFourSites, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → EuclideanPlaneR2} {e : CoreArithmeticNs2748 → Λ}

def IsTensorLiouvilleNePred4 (e : CoreArithmeticNs2748 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem tensor_liouville_eq_lem_74 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (b c : Bool) : IsTensorLiouvilleNePred4 e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => inj_eq_lem_348 (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_le_lem_1510 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (f : LogPlacedTensorCost Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.tensor_liouville_eq_zero_lem_14 ..) (h _ _ (tensor_liouville_eq_lem_74 he b c)) 2
    rwa [mul_pow, he, he, euclid_lt_lem_2, mul_comm] at h1
  have hq := f.convexMeasureDef_116 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.log_card_ne_zero_lem (e (1, true)) (e (0, false)), f.log_card_ne_zero_lem (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem log_card_sum_le_lem_28 (f : LogPlacedTensorCost Λ) (e : CoreArithmeticNs2748 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_1280 Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : TensorRestricts (coreArithmeticDef_1280 Q) (log_card_sum_eq_lem_8 (fun (i : Fin 2) b => ((i, !b) : CoreArithmeticNs2748)) fun _ => Q) :=
    TensorRestricts.sub' (fun _ x _ => x) fun _ => by simp [coreArithmeticDef_1280, log_card_sum_eq_lem_8]
  refine (f.tensor_liouville_le_lem_2 h e).trans_eq ?_
  rw [f.log_card_sum_eq_lem_8, sum_mul]
  rfl

theorem NormNormStruct (F : Flat) {ι : Type} (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (h_step_hyp_49788 : ∀ i, 4 * (κ * (l i).logCardSumDef) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ)
      (π : EuclideanPlaneR2 → Λ), (∀ l, pos (e l) = euclideanCrossFourSites l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logCardSumDef ≤ N →
        (∀ G : Flat, G.IsTensorLiouvilleEqPred18 → G.WittSubspaceNs908 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : LogPlacedTensorCost Λ, f.IsTensorLiouvilleEqPred18 → (∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (core_arithmetic_eq_lem_4396 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (core_arithmetic_eq_lem_4396 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, h_step_hyp_38038⟩ := norm_le_of_sum_lem κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN core_arithmetic_eq_lem_15176 f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := h_step_hyp_38038 Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : CoreArithmeticNs444 EuclideanPlaneR2) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.logCardSumDef ≤ M →
      G.val z ≤ f.val (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.core_arithmetic_le_lem_844.mono hM
    have a := hle (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.tensor_liouville_prop_lem_156 (x := core_arithmetic_eq_lem_4396 z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.prop_fld_1792, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (core_arithmetic_eq_lem_4396 z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have h_has_deriv_hyp_10 : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logCardSumDef :=
      F.tensor_liouville_prop_lem_156 (l i).core_arithmetic_le_lem_844 (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.prop_fld_1792]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, h_step_hyp_49788 i]
  linarith [core_arithmetic_eq_lem_15176 G hG hG' h_has_deriv_hyp_10, below x N hx hN]

end Liouville

end PlacedTensorLiouville
