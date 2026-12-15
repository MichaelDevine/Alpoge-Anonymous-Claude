module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2188
import Proofs.CoreArithmetic.PlaneCoreArithmeticNs890
import Proofs.TensorLiouville.PlaneAbsLe596

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

theorem HasStrictFourCycleDiagonalCost.CombinatoricsGraphNs350 {O : TensorLiouvilleNs156} (h : HasStrictFourCycleDiagonalCost O) : AdmitsFlatTensorRealization O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.CoreArithmeticStruct366 hF
  refine Plane.core_arithmetic_eq_lem_25714 (fun hno => hlt.not_ge ?_) hG
  simpa only [LogPlacedTensorCost.tensor_liouville_eq_lem_166, G.log_card_ne_zero_lem (i 2) (i 3)] using hno.convex_measure_le_lem_1256 (i 0) (i 1) (i 2) (i 3)

noncomputable def euclideanCrossFourSites (l : Fin 2 × Bool) : EuclideanPlaneR2 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem tensor_liouville_lt_lem_46 (b : Bool) : euclideanCrossFourSites (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [euclideanCrossFourSites]

private theorem inj_lt_lem_32 (b : Bool) : euclideanCrossFourSites (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [euclideanCrossFourSites]

private theorem inj_eq_lem_348 : Function.Injective euclideanCrossFourSites := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [euclideanCrossFourSites])

private theorem norm_lt_lem_102 (l : Fin 2 × Bool) : 1 < ‖euclideanCrossFourSites l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (euclideanCrossFourSites l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [euclideanCrossFourSites]

private theorem euclid_lt_lem (b c : Bool) : dist (euclideanCrossFourSites (1, b)) (euclideanCrossFourSites (0, c)) ^ 2 = 128 := by
  rw [tensor_liouville_lt_lem_46, inj_lt_lem_32, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem tensor_liouville_eq_lem_734 (i : Fin 3) : euclideanCrossFourSites (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlaneR2) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [euclideanCrossFourSites]

private theorem norm_le_lem_746 (l : Fin 2 × Bool) : ‖euclideanCrossFourSites l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := Plane.euclid_sqrt_abs_le_lem 0 (-3) 0 0
  rw [show (!₂[0, 0] : EuclideanPlaneR2) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem norm_prop_of_sum_lem_12 {Λ Q : Type} (pos : Λ → EuclideanPlaneR2) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = euclideanCrossFourSites l)
    (G : ConvexMeasureNs1390 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_le_hyp_7184 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.TensorLiouvilleNs16 O → F'.TensorLiouvilleNs16 O) ∧ F'.WittSubspaceNs908 ∧ ∀ (x : CoreArithmeticNs444 Λ) (N : ℝ), x.CoreArithmeticNs948 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => inj_eq_lem_348 (by rw [← he, ← he, h])
  have h_step_hyp_57970 : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← euclid_lt_lem b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.log_card_ne_zero_lem] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, diff_deriv_eq_lem_12, h_step_hyp_47996⟩ := Plane.has_deriv_exists_lem_2 G _ _ _ _ hδ hδ1 (h_step_hyp_57970 true false) (h_step_hyp_57970 true true)
    (h_step_hyp_57970 false false) (h_step_hyp_57970 false true) hs
  obtain ⟨F', val_fld_1424, val_fld_2760, val_fld_6084⟩ := G.convex_measure_prop_of_has_deriv_lem _ _ _ r θ hr hθ hab hq diff_deriv_eq_lem_12 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', val_fld_2760, val_fld_1424, fun x N hN hx => ?_⟩
  choose l hl val_fld_1682 combinatorics_graph_ne_zero_lem_98 using fun v => Plane.sum_le_lem_562 _ (hx v)
  have h1 := val_fld_6084 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, val_fld_1682 v⟩) fun v => by
    refine (Plane.abelian_heights_le_lem_270 (R := 12) (hl v) (val_fld_1682 v) h_step_hyp_47996 (fun _ => G.tensor_liouville_eq_zero_lem_14 ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [combinatorics_graph_ne_zero_lem_98, ← tensor_liouville_eq_lem_734, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (norm_lt_lem_102 (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [combinatorics_graph_ne_zero_lem_98, ← tensor_liouville_eq_lem_734, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_le_lem_746 _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.tensor_liouville_prop_lem_156 (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.prop_fld_1792, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← combinatorics_graph_ne_zero_lem_98]
  exact Plane.sum_le_lem_1308 (hl v) (val_fld_1682 v) h_step_hyp_47996

theorem norm_le_of_sum_lem (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlaneR2) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanCrossFourSites l) → ∀ (O : TensorLiouvilleNs156) (G : LogPlacedTensorCost Λ), G.TensorLiouvilleNs16 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.TensorLiouvilleNs16 O ∧ F'.WittSubspaceNs908 ∧ ∀ (x : CoreArithmeticNs444 Λ) (N : ℝ), x.CoreArithmeticNs948 N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, h_abs_le_hyp_62⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.CoreArithmeticStruct366 hG
  simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := norm_prop_of_sum_lem_12 pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end PlacedTensorLiouville
