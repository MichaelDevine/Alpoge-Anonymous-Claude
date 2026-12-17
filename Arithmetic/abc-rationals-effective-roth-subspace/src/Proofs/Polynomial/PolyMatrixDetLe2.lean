module

public import Proofs.Measure.MeasureIntegrableIntegralLe2
public import Proofs.Matrix.MatrixSubmoduleLinearMap14
public import Proofs.Polynomial.PolyMatrixDetLt

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_443 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure aux_sym_6093 (M : aux_sym_3844.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  aux_sym_5521 : AuxNs2652 x₀ R
  aux_sym_3811 : AuxNs2652 x' R
  aux_sym_2670 : AuxNs2652 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace aux_sym_6093
variable (T : aux_sym_6093 M)

def aux_decl_114 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_lem_35 (v : Fin 3) : (aux_decl_114 K v).det ≠ 0 := by fin_cases v <;> simp [aux_decl_114, Matrix.det_fin_two]

theorem aux_ne_lem_57 : Pairwise fun v w => aux_decl_114 K v 0 0 * aux_decl_114 K w 0 1 ≠ aux_decl_114 K v 0 1 * aux_decl_114 K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [aux_decl_114]

theorem aux_lem_23955 (v : Fin 3) : AuxNs2652 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.aux_sym_5521, T.aux_sym_3811, T.aux_sym_2670]

def aux_decl_135 : AuxStruct29 M 3 := ⟨aux_decl_114 K, det_lem_35, aux_ne_lem_57, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.aux_lem_23955⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem aux_lem_29977 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem aux_mono_lem_21 : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem aux_eq_lem_14469 : T.aux_decl_135.aux_sym_5734 = 3 * T.R := by simp [AuxStruct29.aux_sym_5734, aux_decl_135]

theorem aux_eq_lem_16040 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem aux_eq_zero_lem_1298 : T.x₀.aux_sym_181 + T.x'.aux_sym_181 = 0 := by
  have h₀ := T.aux_sym_5521.aux_sym_5814
  have h' := T.aux_sym_3811.aux_sym_5814
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), aux_sym_6360 (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), aux_sym_6360 (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.aux_sym_127 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.aux_sym_127) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← aux_eq_lem_14465, h.sup_eq_top, h.inf_eq_bot, aux_eq_zero_lem_1398, add_zero, aux_sym_3844.aux_sym_127]
  linarith

theorem aux_eq_lem_7281 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : aux_sym_47 M.W (matrixDef_277 (aux_decl_114 K 1) e) y i = y i.rev := by
  rw [aux_sym_9294, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [matrixDef_277, polyMatrixDef_9, aux_decl_114, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [matrixDef_277, polyMatrixDef_9, aux_decl_114, coeff_X_pow, this]

theorem aux_eq_lem_8727 (e : ℕ) : aux_sym_8814 K e * matrixDef_277 (aux_decl_114 K 2) e = 1 := by
  ext j k
  have bas : AuxNs231.aux_decl_33 (aux_decl_114 K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [AuxNs231.aux_decl_33, polyMatrixDef_9, aux_decl_114, sub_eq_add_neg]
  have h := AuxNs231.coeff_sum_eq_of_poly_lem_3 (taylor (1 : K)) (AuxNs231.lt_of_matrix_lem_6 (aux_decl_114 K 2) k.2) j
  have h_step_39806 : taylor (1 : K) (AuxNs231.aux_decl_33 (aux_decl_114 K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [h_step_39806, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem aux_le_lem_6304 (e : ℕ) : T.aux_decl_135.aux_decl_973 e ≤ aux_sym_4509 T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ aux_sym_241 ((T.aux_decl_135.z v).step (T.R - j))) ∧
      aux_sym_47 M.W (matrixDef_277 (aux_decl_114 K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (aux_sym_3244 fun j : Fin e =>
      (T.aux_decl_135.z v).step (T.aux_decl_135.R v - j)).map (matrixDef_277 (T.aux_decl_135.g v) e)) v hf
    exact ⟨y, (aux_iff_lem_857 _ _).1 hy, h⟩
  refine ⟨(aux_iff_lem_857 _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show aux_decl_114 K 0 = 1 from rfl, matrix_eq_lem_212, aux_sym_324]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [aux_eq_lem_7281, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [AuxStruct26.Sub.comap_eq_of_matrix_lem_3, SetLike.mem_coe, Submodule.mem_comap, aux_sym_2966, aux_eq_lem_8727, aux_sym_324]
    refine (aux_iff_lem_857 _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def aux_sym_139 (s d : ℕ) : ℝ := aux_sym_6360 (T.P (T.R - s)) - aux_sym_6360 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem aux_le_lem_7000 (s d : ℕ) : 0 ≤ T.aux_sym_139 s d := sub_nonneg.2 (aux_le_lem_1915 (aux_le_lem_6411 _ _))

def aux_sym_7622 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, aux_sym_6360 (T.x₁.step ((3 * T.R : ℕ) - j)) - aux_sym_6360 (T.aux_decl_135.aux_decl_973 e)

theorem aux_le_lem_3432 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.aux_sym_7622 e := by
  have := aux_le_lem_1915 (T.aux_le_lem_6304 e)
  rw [aux_eq_lem_8573 fun i hi => T.aux_eq_lem_16040 he hi, aux_eq_zero_lem_1398] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => aux_le_lem_9167 _))

theorem sum_le_lem_211 (t : ℕ) : ∑ s ∈ Finset.range t, T.aux_sym_139 s (t - s) ≤ T.aux_sym_7622 (2 * T.R + t) := by
  have h := (aux_le_lem_1915 (T.aux_le_lem_6304 (2 * T.R + t))).trans
    (finset_sum_le_lem_97 T.aux_lem_29977 T.aux_mono_lem_21 (fun i hi => T.aux_eq_lem_16040 le_rfl hi) t T.R)
  simp only [aux_sym_139, Finset.sum_sub_distrib, aux_sym_7622, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => aux_le_lem_9167 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem finset_sum_mem_lem_79 {z : M.F} {ρ : ℕ} (hz : AuxNs2652 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), aux_sym_6360 (z.step (ρ - j)) =
      (aux_sym_2804 z ^ 2 + (2 * ρ + 1) * z.aux_sym_181 + ρ * (ρ + 1) * M.aux_sym_127) / 2 := by
  let D : AuxStruct29 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.aux_sym_5734 = ρ := by simp [AuxStruct29.aux_sym_5734, D]
  have h := D.finset_sum_mem_lem_51 hp
  simp only [D.finset_sum_eq_lem_157 hp, aux_eq_lem_13103 D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem finset_sum_eq_lem_4 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.aux_sym_7622 (e + 1) = (aux_sym_2804 T.x₁ ^ 2 - aux_sym_2804 (T.aux_decl_135.aux_sym_228.aux_sym_347 q) ^ 2) / 2 := by
  have h := T.aux_decl_135.finset_sum_mem_lem_51 hq
  have hm : ∑ v, (T.aux_decl_135.z v).aux_sym_181 = T.x₁.aux_sym_181 := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.aux_sym_181) T.aux_eq_zero_lem_1298).trans (zero_add _)
  rw [T.aux_eq_lem_14469, hm] at h
  simp only [aux_sym_7622, Finset.sum_sub_distrib]
  rw [h, finset_sum_mem_lem_79 (T.aux_sym_2670.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem aux_lem_20820 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.aux_sym_139 (s₀ + a) (u + 1) ≤ (aux_sym_2804 T.x₁ ^ 2 - aux_sym_2804 (T.aux_decl_135.aux_sym_228.aux_sym_347 q) ^ 2) / 2 := by
  refine aux_lem_443 T.aux_le_lem_7000 hW hT ?_
  rw [← T.finset_sum_eq_lem_4 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.aux_le_lem_3432 (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_le_lem_211 (t + 1)

end aux_sym_6093
end aux_sym_4249.aux_sym_1256.AuxNs1007
