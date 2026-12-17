import Proofs.WittVector.WittZmodPrime2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs5653

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_11012 (j : ℕ) (s : aux_sym_7932 p) : (frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem witt_coeff_eq_lem_30 (k j : ℕ) (x : AuxNs265 p) :
    ((WittVector.frobenius : AuxNs265 p →+* AuxNs265 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem coeff_eq_of_witt_ring_hom_lem_2 {m D j : ℕ} (hj : j ≤ m) {x z : AuxNs265 p}
    (hx : (WittVector.frobenius : AuxNs265 p →+* AuxNs265 p)^[D + m] x = z) :
    auxDef_13542 D ((frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [auxDef_13542, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    witt_coeff_eq_lem_30, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, aux_eq_lem_11012]

theorem zmod_lem_99 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : AuxNs265 p) = (p : AuxNs265 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem aux_lem_6330 [NeZero p] (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixDef_132] at h0

variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n} {V : Bool → aux_sym_1797 → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → AuxNs5727 W.M}

theorem witt_eventually_exists_of_zmod_lem (hU : wittZmodNnrealDef ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × aux_sym_7932 p)) (y : AuxNs265 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (auxDef_4375 (l.map fun q => zmodDef_163 L D q.1 (auxDef_13542 D q.2)).prod • ξ V (matrixDef_132 y) a)
      (ξ V (matrixDef_132 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using aux_sym_7087.aux_sym_169 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_step_41229 h_step_1551
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : AuxNs265 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_step_41229.smul _).trans h_step_1551

end AuxNs5653

open AuxNs5653 in
theorem aux_lem_8816 : AuxNs5653 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → aux_sym_7932 p := fun j => (frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := witt_eventually_exists_of_zmod_lem hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_lem_99 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have aux_sym_6984 : ξ V (matrixDef_132 (y + z)) a = ξ V (matrixDef_132 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (aux_lem_6330 _) fun _ b => ?_
    cases b
    · simp [matrixDef_132]
    · simpa [matrixDef_132, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [aux_sym_6984, ← sum_eq]
  convert hD using 3
  rw [aux_decl_711, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, coeff_eq_of_witt_ring_hom_lem_2 (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end aux_sym_5167.aux_sym_10058.AuxNs4129
