module

public import Proofs.Prime.PrimeNnrealFinsetEq3
public import Proofs.Finset.FinsetSum34
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6626
open aux_sym_10033 aux_sym_3844 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs1007
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (G : AuxStruct56 M)

theorem sum_eq_of_finset_lem_15 {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.aux_sym_262 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.aux_sym_262 (c j) :=
  G.aux_eq_lem_1357 fun i => by
    simp only [G.aux_eq_lem_16435, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem aux_sym_10917 : G.aux_sym_262 (fun _ => 0) = 0 := G.aux_eq_lem_1357 fun i => by simp [G.aux_eq_lem_16435]
theorem aux_le_lem_9640 {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : aux_decl_375 (G.aux_sym_262 c) ≤ aux_decl_375 (G.aux_sym_297 s) := by
  rw [aux_iff_lem_514 (G.aux_sym_617 s), AuxStruct56.aux_sym_297, ← G.aux_sym_1490]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem aux_lem_3240 (f : M.toAuxStruct26.subalgebraDef_25) (v : M.W) : f.1 v ∈ aux_sym_241 (aux_decl_375 f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem aux_mem_lem_2428 {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.aux_sym_262 c).1 v ∈ aux_sym_241 (G.aux_decl_218 i) :=
  aux_lem_11169 (G.aux_eq_lem_6705 i ▸ aux_le_lem_9640 G fun H hH => h H (not_le.1 hH)) (aux_lem_3240 _ v)
theorem aux_mem_lem_1680 {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.aux_sym_262 c).1 v ∈ aux_sym_241 (G.aux_sym_117 i) :=
  aux_lem_11169 (G.aux_eq_lem_67 i ▸ aux_le_lem_9640 G fun H hH => h H (not_lt.1 hH)) (aux_lem_3240 _ v)
theorem aux_eq_lem_2459 {s : Set ℤ} {v : M.W} (aux_sym_6589 : (G.aux_sym_297 s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.aux_sym_262 c).1 v = (G.aux_sym_262 c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← aux_sym_6589]
  change (G.aux_sym_262 c * G.aux_sym_297 s).1 v = (G.aux_sym_262 c' * G.aux_sym_297 s).1 v
  rw [AuxStruct56.aux_sym_297, ← G.aux_sym_1490, ← G.aux_sym_1490, e]
theorem aux_eq_lem_5444 (b : ℤ) (n : ℕ) :
    auxDef_8940 K (-1) (b + 1) (n + 1) = auxDef_8940 K (-1) b n + auxDef_8940 K (-1) b (n + 1) := by
  funext i
  simp only [auxDef_8940, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem aux_lem_18944 {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n))) (R n : ℕ) :
    AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact aux_lem_18412 G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [AuxNs1007.aux_eq_lem_16302, G.aux_eq_lem_3361]
      exact AuxNs3274.aux_sym_62
    · rw [Nat.cast_succ, AuxNs6626.aux_eq_lem_5444, G.aux_sym_3092]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def aux_sym_326 : M.F := G.aux_decl_88.aux_sym_366 (-(1 / 2))
def aux_sym_5988 : M.F := G.w'.aux_sym_366 (1 / 2)

theorem aux_eq_lem_11730 (a : ℝ) : (aux_sym_326 G).step a = G.aux_decl_218 ⌈a⌉ := by
  rw [aux_sym_326, aux_sym_6440.aux_sym_3903, G.aux_eq_lem_7741, sub_neg_eq_add, add_sub_cancel_right]
theorem aux_eq_lem_7691 (a : ℝ) : (aux_sym_5988 G).step a = G.aux_sym_117 (1 - ⌈a⌉) := by
  rw [aux_sym_5988, aux_sym_6440.aux_sym_3903, G.aux_eq_lem_5118, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem aux_eq_zero_lem_2028 : (aux_sym_326 G).aux_sym_181 + (aux_sym_5988 G).aux_sym_181 = 0 := by
  rw [aux_sym_326, aux_sym_5988, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_eq_lem_11344, G.aux_lem_14833.aux_sym_181]
  ring
theorem aux_lem_20624 (R : ℕ) (m : ℤ) :
    IsCompl ((aux_decl_664 R (aux_sym_326 G)).step m) ((aux_decl_664 R (aux_sym_5988 G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, aux_lem_14072, aux_lem_14072, aux_eq_lem_11730,
    aux_eq_lem_7691, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.aux_lem_330 m
def aux_sym_5829 (b : M.F) (R : ℕ) : aux_sym_6093 M :=
  ⟨aux_decl_664 R (aux_sym_326 G), aux_decl_664 R (aux_sym_5988 G), aux_decl_664 R b, R, aux_lem_6400 _ _, aux_lem_6400 _ _,
    aux_lem_6400 _ _, aux_lem_20624 G R⟩

theorem aux_le_lem_2655 (T : aux_sym_6093 M) (e : ℕ) : aux_sym_4509 T.A T.A' T.P e T.R ≤ T.aux_decl_135.aux_decl_973 e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := aux_lem_28943.1 hf
  fin_cases v
  · refine ⟨f, (aux_iff_lem_857 _ _).2 fun j => (h₁ j).1, ?_⟩
    show aux_sym_47 M.W (matrixDef_277 1 e) f = f
    rw [matrix_eq_lem_212, aux_sym_324]
  · refine ⟨fun j => f j.rev, (aux_iff_lem_857 _ _).2 fun j => ?_,
      funext fun i => (aux_sym_6093.aux_eq_lem_7281 e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨aux_sym_47 M.W (aux_sym_8814 K e) f, (aux_iff_lem_857 _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [aux_sym_6093.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show aux_sym_47 M.W (matrixDef_277 (aux_sym_6093.aux_decl_114 K 2) e) _ = f
      rw [aux_sym_2966, mul_eq_one_comm.1 (aux_sym_6093.aux_eq_lem_8727 e), aux_sym_324]
def aux_sym_5331 (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem aux_lem_13978 (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (aux_decl_664 R z).step ((R : ℝ) - n) := by
  exact_mod_cast aux_le_lem_1828 z (R := R) (m := R - n) (by omega)

theorem aux_eq_lem_2715 (h : H ∈ Set.Icc (-R : ℤ) R) : aux_sym_5331 K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem coeff_eq_zero_lem_53 {i : ℕ} (h : H < R - i) : (aux_sym_5331 K R m H).coeff i = 0 := by
  unfold aux_sym_5331
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem coeff_eq_zero_lem_57 {i : ℕ} (h : (R + m : ℤ) - i < H) : (aux_sym_5331 K R m H).coeff i = 0 := by
  unfold aux_sym_5331
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem aux_lt_lem_1025 : (aux_sym_5331 K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeff_eq_zero_lem_57 (by have := hH.1; omega)
  · rw [aux_sym_5331, if_neg hH, coeff_zero]

private theorem poly_lt_lem_6 : (aux_sym_5331 K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : aux_sym_5331 K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 aux_lt_lem_1025

theorem coeff_le_lem_35 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (aux_sym_5331 K R m H)).coeff j =
    if m ≤ j then auxDef_8940 K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [aux_eq_lem_2715 h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [auxDef_8940, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem eval_eq_lem_125 (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (aux_sym_5331 K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [aux_eq_lem_2715 h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def aux_decl_349 (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.aux_sym_262 fun H => (aux_sym_5331 K R m H).coeff i).1 v

theorem coeff_sum_of_poly_lem_4 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • aux_decl_349 G R m v i =
      (G.aux_sym_262 fun H => (T (aux_sym_5331 K R m H)).coeff r).1 v := by
  have e : (fun H => (T (aux_sym_5331 K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (aux_sym_5331 K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ poly_lt_lem_6]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, sum_eq_of_finset_lem_15 G]
  simp [aux_decl_349]
variable {b : M.F} {v : M.W}

theorem aux_mem_lem_1439 (low : ∀ n, AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)))
    (aux_sym_6589 : (G.aux_sym_297 (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ aux_sym_241 (b.step (R - m : ℤ))) :
    aux_decl_349 G R m v ∈ (aux_sym_4509 (aux_sym_5829 G b R).A (aux_sym_5829 G b R).A' (aux_sym_5829 G b R).P (2 * R + m + 1) R).1 := by
  refine aux_lem_28943.2 ⟨fun i => ⟨aux_lem_11169 (aux_lem_13978 _ _) ?_, aux_lem_11169 (aux_lem_13978 _ _) ?_⟩, fun j => ?_⟩
  · rw [aux_eq_lem_11730, Int.ceil_intCast]
    exact aux_mem_lem_2428 G (fun H hH => coeff_eq_zero_lem_53 hH) v
  · rw [aux_eq_lem_7691, Int.ceil_intCast]
    exact aux_mem_lem_1680 G (fun H hH => coeff_eq_zero_lem_57 (by have := i.2; omega)) v
  have h := coeff_sum_of_poly_lem_4 G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    aux_eq_lem_2459 G aux_sym_6589 fun H hH => coeff_le_lem_35 hH j] at h
  refine aux_lem_11169 (aux_le_lem_1828 b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := aux_lem_18944 G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, aux_sym_10917 G]
    exact zero_mem _
theorem aux_lem_33122 (aux_sym_6589 : (G.aux_sym_297 (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    aux_sym_47 M.W (aux_sym_8762 (t, 1) _) (aux_decl_349 G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.aux_sym_262 fun H => t⁻¹ ^ H).1 v := by
  have h := coeff_sum_of_poly_lem_4 G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [aux_sym_9294, aux_sym_8762, one_pow, mul_one]
  rw [h, aux_eq_lem_2459 G aux_sym_6589 (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => eval_eq_lem_125 hH ht, G.aux_eq_lem_13710]
  rfl
theorem aux_mem_lem_381 [Infinite K]
    (low : ∀ n, AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)))
    (aux_sym_6589 : (G.aux_sym_297 (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ aux_sym_241 (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.aux_sym_262 fun H => t⁻¹ ^ H).1 v ∈ aux_sym_241 (((aux_sym_5829 G b R).aux_decl_135.aux_sym_228.aux_sym_347 (t, 1)).step l) := by
  have hp : (aux_sym_5829 G b R).aux_decl_135.aux_sym_10349 (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [AuxStruct29.aux_sym_378, aux_sym_6093.aux_decl_135, aux_sym_6093.aux_decl_114, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (aux_sym_5829 G b R).aux_decl_135.aux_sym_204 ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [AuxStruct29.aux_sym_204, aux_sym_6093.aux_eq_lem_14469, aux_sym_5829]
    omega
  rw [AuxStruct29.aux_eq_lem_13012 _ hp, AuxStruct29.aux_eq_lem_9223 _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← aux_lem_33122 G aux_sym_6589 h₀]
  exact ⟨_, aux_le_lem_2655 _ _ (aux_mem_lem_1439 G low aux_sym_6589 hb), rfl⟩
end aux_sym_4249.AuxNs4096.AuxNs6626
