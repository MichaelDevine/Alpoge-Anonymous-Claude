module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs1004
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleAbsIff
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphNs350
import Proofs.CoreArithmetic.CoreArithmeticNs1852LogAbsSum

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ExpanderPlaquetteDuality
open PlaquetteModels CoreArithmeticNs552

private theorem log_card_le_lem_20 {P : Type} (F : LogPlacedTensorCost P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (y : TensorLiouvilleTellNs κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (core_arithmetic_eq_lem_4396 (polynomial_rings_exists_of_prime_lem κ Q) y) := by
  have h : CoreArithmeticNs1646 (log_card_sum_eq_lem_8 (E := Fin 2 × Fin κ) (fun w b => ((w.1, !b, w.2) : TensorLiouvilleTellNs κ)) fun _ => Q) (polynomial_rings_exists_of_prime_lem κ Q) :=
    CoreArithmeticNs1646.sub' (fun e z => z (e.1, e.2.2)) fun z => by simp [log_card_sum_eq_lem_8, polynomial_rings_exists_of_prime_lem]
  refine le_trans (le_of_eq ?_) (F.tensor_liouville_le_lem_2 h.tensor_liouville_le_lem_2 y)
  simp [F.log_card_sum_eq_lem_8, hy]

theorem core_arithmetic_exists_lem_658 (h : ¬ FourPlaquetteInapproximable) : ¬ AdmitsFlatTensorRealization IsCoreArithmeticExistsPred340 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  have hκ' : (κ : ℝ) = 100 := by exact_mod_cast hκ
  have hβ' : (β : ℝ) = 12000 := by exact_mod_cast hβ
  obtain ⟨Λ, _, _, pos, hm, hpos, hlen, hdiam, matrix_linear_eq_lem_10524⟩ := sum_le_of_inj_lem_6 κ
  have hnt : Nontrivial Λ := by
    refine ⟨hm (0, true, ⟨0, by omega⟩), hm (0, false, ⟨0, by omega⟩), fun e => ?_⟩
    have := hlen 0 ⟨0, by omega⟩
    rw [e, dist_self, hκ'] at this
    norm_num at this
  let G := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 pos
  have hG : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792]
  set c : ℝ := 4 * κ + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag with hc
  obtain ⟨u, ⟨L, J, h_lt_hyp_1466, matrix_eq_zero_lem_168, h_step_hyp_61588, hL⟩, hu, huc⟩ := ((core_arithmetic_le_lem_6356 h (δ := 1 / 100) (by norm_num) 1100).and
    ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  replace huc : 10 * c ≤ u := Nat.ceil_le.1 huc
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨H, h_le_hyp_1782, hH⟩ := log_abs_sum_exists_lem h_lt_hyp_1466 L h_step_hyp_61588
  have sqrtNormIntegralDef := Real.log_two_gt_d9
  have h_eq_hyp_5744 := Real.log_two_lt_d9
  have hle := CoreArithmeticNs1852.core_arithmetic_prop_of_log_inj_lem_6 (β := β) hpos (by omega) matrix_linear_eq_lem_10524 hu h_lt_hyp_1466 matrix_eq_zero_lem_168 h_le_hyp_1782 hH hL (by rw [hκ', hβ']; linarith)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  have zmodDef_48 := LogPlacedTensorCost.TensorLiouvilleNs16.le' (F := G) (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hF pos) (core_arithmetic_ne_zero_lem_584.tensorPower β)
    (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_422 ⟨(p, q), by simp [hpq]⟩) β) hle id
  have hS := log_card_le_lem_20 G (Q := Fin (2 ^ u)) hm fun i j => (hG _ _).trans (hlen i j)
  have hT := G.log_le_lem_6 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2)) u.cast_nonneg
    (L := 4 * κ + 8) (by positivity)
    fun e he => ⟨dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hG _ _).le⟩
  rw [G.push', G.pow, Function.id_comp] at zmodDef_48
  rw [add_assoc, ← hc] at hT
  have hcard : Real.log (Fintype.card (Fin (2 ^ u))) = u * Real.log 2 := by simp
  rw [hcard, hκ'] at hS
  rw [hβ'] at zmodDef_48
  nlinarith

theorem core_arithmetic_eq_lem_17684 (h : ¬ FourPlaquetteInapproximable) : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340 := fun h' => core_arithmetic_exists_lem_658 h h'.CombinatoricsGraphNs350

theorem core_arithmetic_eq_lem_2712 (h : ¬ FourPlaquetteInapproximable) : SubexponentialPlaquetteApprox := log_lt_lem_54 (core_arithmetic_eq_lem_17684 h)

theorem core_arithmetic_eq_lem_19836 (h : ¬ FourPlaquetteInapproximable) : LinearCapacityExpanderRouting := matrix_linear_eq_lem_9210 (core_arithmetic_eq_lem_17684 h)

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
