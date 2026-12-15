import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs996

variable {p : ℕ} [Fact p.Prime]

theorem witt_coeff_abs_eq_lem_2 (j : ℕ) (s : AlgClosureLoc6 p) : (frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem witt_prop_lem_42 (k j : ℕ) (x : WittSubspaceNs46 p) :
    ((WittVector.frobenius : WittSubspaceNs46 p →+* WittSubspaceNs46 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem coeff_eq_of_witt_lem_4 {m D j : ℕ} (hj : j ≤ m) {x z : WittSubspaceNs46 p}
    (hx : (WittVector.frobenius : WittSubspaceNs46 p →+* WittSubspaceNs46 p)^[D + m] x = z) :
    wittSubspaceDef_1002 D ((frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [wittSubspaceDef_1002, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    witt_prop_lem_42, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, witt_coeff_abs_eq_lem_2]

theorem prime_zmod_eq_lem_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittSubspaceNs46 p) = (p : WittSubspaceNs46 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem witt_subspace_eq_lem_660 [NeZero p] (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixZmodDef_6] at h0

variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n} {V : Bool → towerBound → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M}

theorem witt_teichmuller_eventually_of_zmod_lem (hU : IsWittTeichmullerZmodEqPred ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × AlgClosureLoc6 p)) (y : WittSubspaceNs46 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (convexMeasureDef_274 (l.map fun q => wittZmodDef L D q.1 (wittSubspaceDef_1002 D q.2)).prod • ξ V (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_le_hyp_11480 h_le_hyp_440
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittSubspaceNs46 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_le_hyp_11480.smul _).trans h_le_hyp_440

end WittSubspaceNs996

open WittSubspaceNs996 in
theorem witt_subspace_eq_lem_940 : WittSubspaceNs996 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → AlgClosureLoc6 p := fun j => (frobeniusEquiv (AlgClosureLoc6 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := witt_teichmuller_eventually_of_zmod_lem hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittSubspaceNs46 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [prime_zmod_eq_lem_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have convex_measure_prop_lem_1094 : ξ V (matrixZmodDef_6 (y + z)) a = ξ V (matrixZmodDef_6 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittSubspaceNs46 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (witt_subspace_eq_lem_660 _) fun _ b => ?_
    cases b
    · simp [matrixZmodDef_6]
    · simpa [matrixZmodDef_6, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [convex_measure_prop_lem_1094, ← sum_eq]
  convert hD using 3
  rw [coeffZmodWittDef, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, coeff_eq_of_witt_lem_4 (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
