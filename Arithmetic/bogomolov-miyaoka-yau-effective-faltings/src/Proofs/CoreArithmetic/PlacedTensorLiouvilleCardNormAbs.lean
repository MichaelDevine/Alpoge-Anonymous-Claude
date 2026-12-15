module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs1826
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsIffPred6

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

def IsCardNormAbsExistsPred2 : Set Flat := {G | G.IsTensorLiouvilleEqPred18 ∧ G.WittSubspaceNs908}

theorem core_arithmetic_eq_lem_21226 (F : Flat) (hF : F ∈ IsCardNormAbsExistsPred2) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanCrossFourSites l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardSumDef ≤ N →
        (∀ G ∈ IsCardNormAbsExistsPred2, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 (Fin w))) (tensorKronecker (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (core_arithmetic_eq_lem_4396 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : CoreArithmeticNs444 EuclideanPlaneR2 := core_arithmetic_eq_lem_4396 (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have matrix_linear_le_lem_796 : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_lt_hyp_82, hB, h⟩ := Liouville.CardNormNormStruct F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) matrix_linear_le_lem_796 hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, h_lt_hyp_82, hB, fun x N v hx h0 hy hN hn core_arithmetic_eq_lem_15176 =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => core_arithmetic_eq_lem_15176 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem norm_ne_zero_lem_8 (F : Flat) (hF : F ∈ IsCardNormAbsExistsPred2) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardSumDef ≤ N →
      (∀ G ∈ IsCardNormAbsExistsPred2, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.CoreArithmeticNs1826 x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_lt_hyp_82, hB, H1⟩ := core_arithmetic_eq_lem_21226 F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn core_arithmetic_eq_lem_15176 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', zmodDef_48⟩ := H1 x N v hx h0 hy hN hn core_arithmetic_eq_lem_15176
  have h_le_hyp_3258 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_lt_hyp_82
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.prop_fld_1792]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (LogPlacedTensorCost.CoreArithmeticNs1826.push (π ∘ x.y) (y := pos) a1).tensorPower (hx.push _) h_lt_hyp_82 hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have coeff_ne_zero_of_val_lem : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.logCardSumDef := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => coeff_ne_zero_of_val_lem u, CoreArithmeticNs444.logCardSumDef]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.core_arithmetic_le_lem_844.tensor_liouville_le_lem_6 hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le h_le_hyp_3258)
  linarith

theorem AdmitsFlatTensorRealization.core_arithmetic_eq_lem_14512 (h : IsTensorLiouvilleEqPred70) : Nonempty MinimalFlatLiouvilleBundle := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.convex_measure_eq_lem_128
  have hK : IsClosed IsCardNormAbsExistsPred2 := (closed_abs_le_lem _).inter closed_abs_subset_lem
  obtain ⟨F, hF, artin_galois_exists_of_submodule_matrix_lem⟩ := convex_measure_exists_of_closed_lem hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨IsCardNormAbsExistsPred2, hK, fun _ hG => hG.2, F, hF, artin_galois_exists_of_submodule_matrix_lem, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := norm_ne_zero_lem_8 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS core_arithmetic_eq_lem_15176 ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := CoreArithmeticNs444.CoreArithmeticNs948.norm_le_lem_12 (T := x.T) (y := x.y) hn
  have := hC (core_arithmetic_eq_lem_4396 (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 h0) hy hN
    (by simpa [CoreArithmeticNs444.logCardSumDef] using hA) (fun G hG hl => (core_arithmetic_eq_lem_15176 G hG hl).trans_eq (G.congr hE x.y))
    ((ha.core_arithmetic_prop_of_prime_lem_78 hx hS (half_pos hκ)).core_arithmetic_prop_of_inj_lem A)
  nlinarith

end PlacedTensorLiouville
