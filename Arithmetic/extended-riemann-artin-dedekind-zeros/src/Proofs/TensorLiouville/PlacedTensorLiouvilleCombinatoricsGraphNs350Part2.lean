module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2188Part2
import Proofs.CoreArithmetic.PlaneCoreArithmeticNs890Part2
import Proofs.TensorLiouville.PlaneAbsLe596Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

theorem HasStrictFourCycleDiagonalCost.CombinatoricsGraphNs350 {O : TensorLiouvilleNs156} (h : HasStrictFourCycleDiagonalCost O) : AdmitsFlatTensorRealization O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.CoreArithmeticStruct366 hF
  by_cases hn : Plane.CoreArithmeticNs890 G
  · simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166] at hlt
    exact absurd (hn.convex_measure_le_lem_1256 (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact Plane.core_arithmetic_eq_lem_25714 hn hG

noncomputable def euclideanCrossFourSites (l : Fin 2 × Bool) : EuclideanPlaneR2 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem inj_eq_lem_348 : Function.Injective euclideanCrossFourSites := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanCrossFourSites]

private theorem euclid_sqrt_norm_le_lem (l : Fin 2 × Bool) : 1 < ‖euclideanCrossFourSites l‖ ∧ ‖euclideanCrossFourSites l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [euclideanCrossFourSites, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem euclid_lt_lem (b c : Bool) :
    dist (euclideanCrossFourSites (1, b)) (euclideanCrossFourSites (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [euclideanCrossFourSites, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem tensor_liouville_eq_lem_734 (i : Fin 3) :
    euclideanCrossFourSites (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlaneR2) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [euclideanCrossFourSites]

private theorem norm_prop_of_sum_lem_12 {Λ Q : Type} (pos : Λ → EuclideanPlaneR2) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (G : ConvexMeasureNs1390 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_le_hyp_7184 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.TensorLiouvilleNs16 O → F'.TensorLiouvilleNs16 O) ∧ F'.WittSubspaceNs908 ∧ ∀ (x : CoreArithmeticNs444 Λ) (N : ℝ), x.CoreArithmeticNs948 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    inj_eq_lem_348 (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← euclid_lt_lem b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.log_card_ne_zero_lem (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, diff_deriv_eq_lem_12, h_eq_hyp_3334⟩ := Plane.has_deriv_exists_lem_2 G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', h_step_hyp_56702, h_step_hyp_6122, hF'⟩ :=
    G.convex_measure_prop_of_has_deriv_lem _ _ _ r θ hr hθ hab hq diff_deriv_eq_lem_12 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', h_step_hyp_6122, h_step_hyp_56702, fun x N hN hx => ?_⟩
  choose l h_ne_zero_hyp_608 val_fld_1682 combinatorics_graph_ne_zero_lem_98 using fun v => Plane.sum_le_lem_562 (pos (x.y v)) (hx v)
  have coeff_ne_zero_of_val_lem : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(euclid_sqrt_norm_le_lem (i, c)).1]
  refine (F'.tensor_liouville_prop_lem_156 (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨h_ne_zero_hyp_608 v, val_fld_1682 v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.prop_fld_1792, Function.comp_apply, eq_sub_of_add_eq (combinatorics_graph_ne_zero_lem_98 v).symm, dist_sub_right]
    exact Plane.sum_le_lem_1308 (h_ne_zero_hyp_608 v) (val_fld_1682 v) h_eq_hyp_3334
  · refine (Plane.abelian_heights_le_lem_270 (h_ne_zero_hyp_608 v) (val_fld_1682 v) h_eq_hyp_3334 (R := 1 + 11) (fun i => G.tensor_liouville_eq_zero_lem_14 _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [combinatorics_graph_ne_zero_lem_98 v, ← tensor_liouville_eq_lem_734 i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => coeff_ne_zero_of_val_lem v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (euclid_sqrt_norm_le_lem _).2)

theorem norm_le_of_sum_lem (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlaneR2)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanCrossFourSites l) → ∀ (O : TensorLiouvilleNs156) (G : LogPlacedTensorCost Λ), G.TensorLiouvilleNs16 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.TensorLiouvilleNs16 O ∧ F'.WittSubspaceNs908 ∧ ∀ (x : CoreArithmeticNs444 Λ) (N : ℝ), x.CoreArithmeticNs948 N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, prop_fld_1244, hδ1, h_step_hyp_25952, h_le_hyp_7184⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.CoreArithmeticStruct366 hG
  obtain ⟨F', h_step_hyp_6122, h_step_hyp_56702, hF'⟩ := norm_prop_of_sum_lem_12 pos e he G' ι prop_fld_1244 hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [LogPlacedTensorCost.tensor_liouville_eq_lem_166] using hd) (by simpa only [LogPlacedTensorCost.tensor_liouville_eq_lem_166] using hs)
  refine ⟨F', h_step_hyp_6122 O hG', h_step_hyp_56702, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have val_fld_4070 : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_25952 val_fld_4070]

end PlacedTensorLiouville
