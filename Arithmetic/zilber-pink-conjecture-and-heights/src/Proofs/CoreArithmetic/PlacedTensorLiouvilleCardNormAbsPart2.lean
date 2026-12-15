module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticNs1826
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsIffPred6Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

def IsCardNormAbsExistsPred2 : Set Flat := {G | G.IsTensorLiouvilleEqPred18 ∧ G.WittSubspaceNs908}

theorem core_arithmetic_eq_lem_21226 (F : Flat) (hF : F ∈ IsCardNormAbsExistsPred2) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanCrossFourSites l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.logCardSumDef ≤ N →
        (∀ G ∈ IsCardNormAbsExistsPred2, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 (Fin w))) (tensorKronecker (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (core_arithmetic_eq_lem_4396 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : CoreArithmeticNs444 EuclideanPlaneR2 := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.CardNormNormStruct F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN h_step_hyp_16150 core_arithmetic_eq_lem_15176 =>
    h5 x N v hx hx0 hy hN h_step_hyp_16150 fun G hG hG' h_has_deriv_hyp_10 => core_arithmetic_eq_lem_15176 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact h_has_deriv_hyp_10 i.succ

theorem norm_ne_zero_lem_8 (F : Flat) (hF : F ∈ IsCardNormAbsExistsPred2) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardSumDef ≤ N →
      (∀ G ∈ IsCardNormAbsExistsPred2, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.CoreArithmeticNs1826 x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_lt_hyp_82, hB, h⟩ :=
    core_arithmetic_eq_lem_21226 F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN h_step_hyp_16150 core_arithmetic_eq_lem_15176 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, h_le_hyp_3448, hwB, zmodDef_48⟩ := h x N v hx hx0 hy hN h_step_hyp_16150 core_arithmetic_eq_lem_15176
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have h_le_hyp_5792 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_lt_hyp_82
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have h_step_hyp_17530 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := h_step_hyp_16150
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_17530
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY h_le_hyp_3448 (by simpa using hwB) ?_
    (((ha.move h_step_hyp_16150 (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.prop_fld_1792 _ _).trans_le
      (hπ _ (hy u))).push _).tensorPower (hx.push _) h_lt_hyp_82 hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_le_hyp_5792 hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left h_le_hyp_5792
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem AdmitsFlatTensorRealization.core_arithmetic_eq_lem_14512 (h : IsTensorLiouvilleEqPred70) : Nonempty MinimalFlatLiouvilleBundle := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, h_measurable_hyp_90⟩ := F₀.convex_measure_eq_lem_128
  have hK : IsClosed IsCardNormAbsExistsPred2 := (closed_abs_le_lem TensorLiouvilleNs156.tensorLiouvilleDef_2).inter closed_abs_subset_lem
  obtain ⟨F, hF, artin_galois_exists_of_submodule_matrix_lem⟩ := convex_measure_exists_of_closed_lem hK ⟨G, h_measurable_hyp_90 _ hF₀, hG⟩
  refine ⟨⟨IsCardNormAbsExistsPred2, hK, fun G hG => hG.2, F, hF, artin_galois_exists_of_submodule_matrix_lem, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := norm_ne_zero_lem_8 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN h_step_hyp_16150 hS core_arithmetic_eq_lem_15176 ha => ?_⟩
  obtain ⟨A, hAN, hA, IsConvexMeasureExistsPred82⟩ := CoreArithmeticNs444.CoreArithmeticNs948.norm_le_lem_12 (T := x.T) (y := x.y) h_step_hyp_16150
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (core_arithmetic_eq_lem_4396 (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [CoreArithmeticNs444.logCardSumDef] using hAN)
    (fun G hG hl => (core_arithmetic_eq_lem_15176 G hG hl).trans_eq (G.toLogPlacedTensorCost.congr IsConvexMeasureExistsPred82 x.y))
    ((ha.core_arithmetic_prop_of_prime_lem_78 hx hS (half_pos hκ)).core_arithmetic_prop_of_inj_lem A)
  nlinarith

end PlacedTensorLiouville
