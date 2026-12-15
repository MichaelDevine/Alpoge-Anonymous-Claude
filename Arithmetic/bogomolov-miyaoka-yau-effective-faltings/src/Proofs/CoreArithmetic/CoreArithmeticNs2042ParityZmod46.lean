import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties
import Proofs.CombinatoricsGraph.CombinatoricsGraphBasicNBasicCombinatoricsGraphEq

open Equiv Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.ConvexMeasureConeNs2.CombinatoricsGraphBasicNs

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042

section Parity
variable {d : ℕ}

private def zmodDef_46 (p : Fin d) : Order.CoreArithmeticNs212 d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem core_arithmetic_eq_lem_24422 (p i : Fin d) :
    zmodDef_46 p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem core_arithmetic_eq_lem_18866 {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.CoreArithmeticNs212 d}
    (hg : g ∈ core_arithmetic_prop_lem_12 S) : zmodDef_46 p g = 1 := by
  have hle : core_arithmetic_prop_lem_12 S ≤ (zmodDef_46 p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [core_arithmetic_eq_lem_24422, hip]
  exact hle hg

private theorem core_arithmetic_mem_lem_202 (l : List (Fin d)) : abs_sum_exists_of_deg_lem l ∈ core_arithmetic_prop_lem_12 l.toFinset := by
  unfold abs_sum_exists_of_deg_lem
  apply Subgroup.list_prod_mem (K := core_arithmetic_prop_lem_12 l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem core_arithmetic_eq_lem_10752 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : zmodDef_46 p (derivDef_8 ε y (abs_sum_exists_of_deg_lem l)) = 1 :=
  core_arithmetic_eq_lem_18866 (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (abs_sum_exists_of_deg_lem l)).2.2.2.2.2 _ (core_arithmetic_mem_lem_202 l)).1

private theorem core_arithmetic_prop_lem_2852 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : derivDef_8 ε w (coreArithmeticDef_36 Finset.univ ^ z) = 1) : Closed2 ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 Finset.univ ^ z) = w := by rw [← combinatorics_graph_eq_lem_5230 hW, h, combinatorics_graph_eq_lem_112 hW]
    have h1 := combinatorics_graph_eq_lem_3182 hW ε w (coreArithmeticDef_36 Finset.univ ^ z) (coreArithmeticDef_36 Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, combinatorics_graph_eq_lem_2404 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem core_arithmetic_eq_lem_16196 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.CoreArithmeticNs212 (d + 2))
    (h : ∀ x, ∃ m : ℤ, derivDef_8 ε x g = derivDef_8 ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, derivDef_8 ε x (g ^ n) = derivDef_8 ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (combinatoricsGraphDef_16 ε x (g ^ n))
    have hd : combinatoricsGraphDef_16 ε x (g ^ n) = combinatoricsGraphDef_16 ε x (δ ^ M) := by
      rw [← combinatorics_graph_eq_lem_5230 hW ε x (g ^ n), hM, combinatorics_graph_eq_lem_5230 hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, combinatorics_graph_eq_lem_3182 hW, hM, hm, hd, zpow_add, combinatorics_graph_eq_lem_3182 hW ε x (δ ^ M)]

end Paths

theorem core_arithmetic_eq_lem_20972 : IsCoreArithmeticEqPred3014 := by
  intro IsCombinatoricsGraphIffPred16 erase d D V _ _ j ε ε' schemes_curves_eq_lem_3492 col v hcyc hnc hcol H
  have hW := IsCombinatoricsGraphIffPred16.val_fld_4346
  obtain ⟨π, σ, -, -, polynomial_rings_eq_lem_148, core_arithmetic_eq_lem_15176⟩ := erase d D V j ε ε' schemes_curves_eq_lem_3492
  have h_step_hyp_27580 : π (coreArithmeticDef_36 (Finset.univ : Finset (Fin (D + 2)))) = coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + 2))) := by
    rw [polynomial_rings_eq_lem_148]; congr 1; ext; simp
  have h_step_hyp_33272 : ∀ x g, combinatoricsGraphDef_16 ε' x g = combinatoricsGraphDef_16 ε x (π g) := fun x g => ((core_arithmetic_eq_lem_15176 x).1 g).1.symm
  have h_step_hyp_28732 : ∀ x g, π (derivDef_8 ε' x g) = derivDef_8 ε x (π g) := fun x g => ((core_arithmetic_eq_lem_15176 x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, derivDef_8 ε' v (coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {q | col q ≤ t}) =
        derivDef_8 ε' v (coreArithmeticDef_36 Finset.univ ^ z) := by
      have h := H n t
      simp only [MatrixLinearNs2764, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {q | col q ≤ t}) =
        coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, h_step_hyp_27580, polynomial_rings_eq_lem_148]; congr 2; ext; simp
    rw [← hπ, ← h_step_hyp_28732, hz, h_step_hyp_28732, map_zpow, h_step_hyp_27580]
  · by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h_step_hyp_46018 : π (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2)))) = coreArithmeticDef_36 {i | col (j i) = col p} := by
      rw [polynomial_rings_eq_lem_148]; congr 1; ext; simp
    have h_step_hyp_57742 : ∀ n t : ℕ, ∃ z : ℤ, derivDef_8 ε' v (coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {q | col q < t}) =
        derivDef_8 ε' v (coreArithmeticDef_36 Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, mono_abs_le_lem_8, mul_one, zpow_natCast]
      | succ k =>
        have he : (coreArithmeticDef_36 {q | col q < k + 1} : Order.CoreArithmeticNs212 (D + 2)) = coreArithmeticDef_36 {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [MatrixLinearNs2764, not_forall, not_not] at h
        rw [he]
        exact h
    have h_step_hyp_9594 : ∀ x, ∃ m : ℤ, derivDef_8 ε' x (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2)))) =
        derivDef_8 ε' x (coreArithmeticDef_36 Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (combinatoricsGraphDef_16 ε' x (coreArithmeticDef_36 ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : combinatoricsGraphDef_16 ε' v (coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [combinatorics_graph_eq_lem_4512 hW, h_step_hyp_33272 v (coreArithmeticDef_36 Finset.univ ^ n), map_pow, h_step_hyp_27580, hn, ← combinatorics_graph_eq_lem_4512 hW, inv_mul_cancel,
          combinatorics_graph_eq_lem_112 hW]
      obtain ⟨matrix_linear_mem_lem_1776, h1⟩ := h_step_hyp_57742 n (col p)
      obtain ⟨matrix_linear_ne_zero_lem_38, h2⟩ := h_step_hyp_57742 n (col p + 1)
      rw [abs_lt_of_mono_lem hcol, ← mul_assoc, combinatorics_graph_eq_lem_3182 hW, hx, h1] at h2
      have core_arithmetic_eq_lem_3242 : combinatoricsGraphDef_16 ε' v (coreArithmeticDef_36 Finset.univ ^ matrix_linear_mem_lem_1776) = x := by
        rw [← combinatorics_graph_eq_lem_5230 hW, ← h1, combinatorics_graph_eq_lem_5230 hW, hx]
      refine ⟨matrix_linear_ne_zero_lem_38 - matrix_linear_mem_lem_1776, mul_left_cancel (h2.trans ?_)⟩
      rw [← core_arithmetic_eq_lem_3242, ← combinatorics_graph_eq_lem_3182 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (schemes_curves_eq_lem_3492.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2))) = abs_sum_exists_of_deg_lem s * gen p * abs_sum_exists_of_deg_lem t := by
      unfold coreArithmeticDef_36
      rw [hst]
      simp [abs_sum_exists_of_deg_lem, List.prod_append, mul_assoc]
    have coreArithmeticDef_1500 : ∀ y, zmodDef_46 p (derivDef_8 ε' y (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if combinatoricsGraphDef_16 ε' y (abs_sum_exists_of_deg_lem s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, combinatorics_graph_eq_lem_3182 hW, combinatorics_graph_eq_lem_3182 hW, map_mul, map_mul, core_arithmetic_eq_lem_10752 hW ε' hnd.1.1,
        core_arithmetic_eq_lem_10752 hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : combinatoricsGraphDef_16 ε' y (abs_sum_exists_of_deg_lem s) = u
      · simp [h, Sym2.diag, core_arithmetic_eq_lem_24422]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, combinatoricsGraphDef_16 ε' w₀ (abs_sum_exists_of_deg_lem s) = u :=
      ⟨combinatoricsGraphDef_16 ε' u (abs_sum_exists_of_deg_lem s)⁻¹, by rw [← combinatorics_graph_eq_lem_4512 hW, inv_mul_cancel, combinatorics_graph_eq_lem_112 hW]⟩
    obtain ⟨K, hK, h_step_hyp_11746⟩ := core_arithmetic_eq_lem_7230 w₀
    have h_step_hyp_15468 : combinatoricsGraphDef_16 ε w₀ (coreArithmeticDef_36 {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← combinatorics_graph_eq_lem_5230 hW, h_step_hyp_11746, combinatorics_graph_eq_lem_112 hW]
    classical
    have h_step_hyp_38038 : ∃ n, 0 < n ∧ combinatoricsGraphDef_16 ε' w₀ (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [h_step_hyp_33272, map_pow, h_step_hyp_46018, h_step_hyp_15468]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find h_step_hyp_38038 →
        zmodDef_46 p (derivDef_8 ε' w₀ (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, coreArithmeticDef_1500]
          simp [hw₀]
        · have coeff_ne_zero_of_val_lem : combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε' w₀ (coreArithmeticDef_36 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (abs_sum_exists_of_deg_lem s) ≠ u :=
            fun heq => Nat.find_min h_step_hyp_38038 (show n < Nat.find h_step_hyp_38038 by omega)
              ⟨hpos, (combinatoricsGraphDef_108 hW ε' (abs_sum_exists_of_deg_lem s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, combinatorics_graph_eq_lem_3182 hW, map_mul, ih hpos (by omega), coreArithmeticDef_1500]
          simp [coeff_ne_zero_of_val_lem]
    obtain ⟨hℓ, h_has_deriv_hyp_8⟩ := Nat.find_spec h_step_hyp_38038
    obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_16196 hW ε' _ _ h_step_hyp_9594 w₀ (Nat.find h_step_hyp_38038)
    have hE : derivDef_8 ε w₀ (coreArithmeticDef_36 {i | col (j i) = col p} ^ Nat.find h_step_hyp_38038) =
        derivDef_8 ε w₀ (coreArithmeticDef_36 Finset.univ ^ M) := by
      rw [← h_step_hyp_46018, ← map_pow, ← h_step_hyp_28732, hM, h_step_hyp_28732, map_zpow, h_step_hyp_27580]
    have h_finrank_lt_hyp_2 : combinatoricsGraphDef_16 ε w₀ (coreArithmeticDef_36 {i | col (j i) = col p} ^ Nat.find h_step_hyp_38038) = w₀ := by
      rw [← h_step_hyp_46018, ← map_pow, ← h_step_hyp_33272, h_has_deriv_hyp_8]
    have hdU : combinatoricsGraphDef_16 ε w₀ (coreArithmeticDef_36 Finset.univ ^ M) = w₀ := by
      rw [← combinatorics_graph_eq_lem_5230 hW, ← hE, combinatorics_graph_eq_lem_5230 hW, h_finrank_lt_hyp_2]
    have h_step_hyp_19976 : derivDef_8 ε w₀ (coreArithmeticDef_36 Finset.univ ^ (M * K)) = 1 := by
      calc derivDef_8 ε w₀ (coreArithmeticDef_36 Finset.univ ^ (M * K)) = derivDef_8 ε w₀ ((coreArithmeticDef_36 Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = derivDef_8 ε w₀ (coreArithmeticDef_36 {i | col (j i) = col p} ^ Nat.find h_step_hyp_38038) ^ K := by
            rw [combinatorics_graph_eq_lem_3408 hW ε _ w₀ hdU, hE]
        _ = derivDef_8 ε w₀ ((coreArithmeticDef_36 {i | col (j i) = col p} ^ K) ^ Nat.find h_step_hyp_38038) := by
            rw [← combinatorics_graph_eq_lem_3408 hW ε _ w₀ h_finrank_lt_hyp_2, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [combinatorics_graph_eq_lem_3408 hW ε _ w₀ h_step_hyp_15468, h_step_hyp_11746, one_pow]
    have prop_fld_1538 : M = 0 := by
      by_contra prop_fld_1538
      exact combinatorics_graph_not_lem_68 hW ⟨fun i => (schemes_curves_eq_lem_3492.1 i).2, hcyc⟩ hnc w₀
        (core_arithmetic_prop_lem_2852 hW ε w₀ (mul_ne_zero prop_fld_1538 (by exact_mod_cast hK.ne')) h_step_hyp_19976)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, prop_fld_1538, zpow_zero, combinatorics_graph_eq_lem_2404 hW, map_one] at h1
    exact absurd h1 (by decide)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
