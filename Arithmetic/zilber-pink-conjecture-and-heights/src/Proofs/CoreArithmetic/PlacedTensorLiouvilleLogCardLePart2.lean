module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs1004Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2Part2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleExpLe668
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCombinatoricsGraphNs350Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1852LogAbsSumPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ExpanderPlaquetteDuality
open PlaquetteModels CoreArithmeticNs552

private theorem log_card_le_lem_20 {P : Type} (F : LogPlacedTensorCost P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : TensorLiouvilleTellNs κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (core_arithmetic_eq_lem_4396 (polynomial_rings_exists_of_prime_lem κ Q) y) := by
  have h := F.tensor_liouville_le_lem_2 (CoreArithmeticNs1646.sub'
    (S := log_card_sum_eq_lem_8 (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : TensorLiouvilleTellNs κ)) fun _ => Q)
    (T := polynomial_rings_exists_of_prime_lem κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [log_card_sum_eq_lem_8, polynomial_rings_exists_of_prime_lem, Prod.forall]).tensor_liouville_le_lem_2 y
  rw [F.log_card_sum_eq_lem_8] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem core_arithmetic_exists_lem_658 (h : ¬ FourPlaquetteInapproximable) : ¬ AdmitsFlatTensorRealization IsCoreArithmeticExistsPred340 := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, matrix_linear_eq_lem_10524⟩ := sum_le_of_inj_lem_6 κ
  have coeff_ne_zero_of_val_lem : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, coeff_ne_zero_of_val_lem⟩⟩
  set G := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.prop_fld_1792]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, h_lt_hyp_1466, matrix_eq_zero_lem_168, hS, hL⟩, hu, hcu⟩ :=
    ((core_arithmetic_le_lem_6356 h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, h_le_hyp_1782, hH⟩ := log_abs_sum_exists_lem h_lt_hyp_1466 L hS
  have hT := CoreArithmeticNs1852.core_arithmetic_prop_of_log_inj_lem_6 (β := β) hinj (by omega) matrix_linear_eq_lem_10524 hu h_lt_hyp_1466 matrix_eq_zero_lem_168 h_le_hyp_1782 hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using coeff_ne_zero_of_val_lem⟩
  have key := LogPlacedTensorCost.TensorLiouvilleNs16.le' (hF.tensorLiouvilleDef_10 pos) (core_arithmetic_ne_zero_lem_584.tensorPower β) (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_422 hE) β)
    hT id
  rw [LogPlacedTensorCost.push', LogPlacedTensorCost.pow] at key
  have lo := log_card_le_lem_20 G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.log_le_lem_6 (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have h_finrank_le_hyp_86 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [h_finrank_le_hyp_86] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem core_arithmetic_eq_lem_17684 (h : ¬ FourPlaquetteInapproximable) : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340 := fun hn => core_arithmetic_exists_lem_658 h hn.CombinatoricsGraphNs350

theorem core_arithmetic_eq_lem_2712 (h : ¬ FourPlaquetteInapproximable) : SubexponentialPlaquetteApprox := log_lt_lem_54 (core_arithmetic_eq_lem_17684 h)

theorem core_arithmetic_eq_lem_19836 (h : ¬ FourPlaquetteInapproximable) : LinearCapacityExpanderRouting := matrix_linear_eq_lem_9210 (core_arithmetic_eq_lem_17684 h)

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
