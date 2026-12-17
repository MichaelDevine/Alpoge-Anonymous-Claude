import Proofs.LinearMap.LinearMapRingHomNnrealIff

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253 LinearMapRingHomNs
open scoped NNReal Classical

theorem aux_lem_22236 : AuxNs4864 := by
  intro hC hA hB h_step_46992 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, h_step_46083, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have h_step_5815 := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  have h_step_9502 : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.aux_sym_377.natAbs + 2 * aux_sym_2928 Ω F := ⟨_, rfl⟩
  have aux_sym_8921 : ∀ m ≥ N, 2 * (aux_sym_2928 Ω F : ℤ) ≤ (m • C.X.K + -E).aux_sym_377 := by
    intro m hm
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_eq_lem_6122, hC.fld_1093 Ω F C.X]
    have : E.aux_sym_377 ≤ (E.aux_sym_377.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => aux_ne_zero_lem_984 hC h_step_46992 C.X x (N + r) E (aux_sym_8921 _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * aux_sym_181 (fun b => aux_sym_6360 (μ b)) - aux_sym_6081 (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * aux_sym_181 (fun b => aux_sym_6360 (μ b)) - aux_sym_6081 (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * aux_sym_181 (fun b => aux_sym_6360 (μ b)) - aux_sym_6081 (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * aux_sym_181 (fun b => aux_sym_6360 (μ b)) - aux_sym_6081 (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have aux_sym_9599 := hu r
  have aux_sym_9696 := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc aux_sym_9599 aux_sym_9696 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = aux_decl_138 C.X m x.aux_sym_350 x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at aux_sym_9696
  have aux_sym_3668 : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := aux_le_lem_8863 hC C.X m hE aux_sym_9599
  obtain ⟨lm, hlm⟩ := linear_map_eq_lem_11 hC h_step_46992 C.X x m (E x)
  have h_step_13150 : u r ≠ 0 := fun h0 => aux_sym_9696 (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : aux_sym_3292 L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr aux_sym_9696
  have h_step_12390 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have aux_sym_10764 := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg h_step_9502]
      exact (aux_iff_lem_2082 (by simp; ring)).mp (((aux_iff_lem_1671 hC C.X m (-E) (u r)).mp aux_sym_9599) x))
    rw [Int.toNat_of_nonneg h_step_9502, ← ha] at aux_sym_10764
    change _ ≤ C.ν m b (u r) at aux_sym_10764
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at aux_sym_10764
    rcases aux_sym_10764 with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : aux_sym_3292 L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have h_step_1004 : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (h_step_12390 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have h_step_32780 : (fun b => aux_sym_6360 (φ b)) =
      fun b => aux_sym_6360 (C.ν m b (u r)) + (3 * j : ℝ) * aux_sym_6360 (μ b) + (-1) * aux_sym_6360 (b.1 a) := by
    funext b
    rw [hφ, aux_lem_10854 (mul_ne_zero (h_step_12390 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      aux_lem_10854 (h_step_12390 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), aux_lem_27474, aux_lem_27474, aux_eq_lem_503]
    push_cast
    ring
  have aux_sym_10768 : AuxNs46 fun b => aux_sym_6360 (C.ν m b (u r)) :=
    (h_step_5815.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m aux_sym_3668).1 hu0 h_step_13150).1
  have aux_sym_1795 := (hM.product a aux_sym_9696).1
  have sM : AuxNs46 ((3 * j : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) h_step_46083 h_step_46083
  have h_step_21898 : AuxNs46 ((-1 : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) aux_sym_1795 aux_sym_1795
  have h_step_16846 : AuxNs46 ((fun b => aux_sym_6360 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) aux_sym_10768 sM
  have h_step_34247 : (fun b => aux_sym_6360 (φ b)) = ((fun b => aux_sym_6360 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (μ b)) +
      (-1 : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a) := by
    rw [h_step_32780]
    funext b
    simp [smul_eq_mul]
  have h_step_47868 : AuxNs46 fun b => aux_sym_6360 (φ b) := by
    rw [h_step_34247]
    exact hM.map₂ (· + ·) _ _ (by simp) h_step_16846 h_step_21898
  have h_step_47938 : aux_sym_181 (fun b => aux_sym_6360 (φ b)) = aux_sym_6081 (C.ν m) (u r) + (3 * j : ℝ) * aux_sym_181 (fun b => aux_sym_6360 (μ b)) := by
    rw [h_step_34247, hM.fld_1035.add _ _ h_step_16846 h_step_21898, hM.fld_1035.add _ _ aux_sym_10768 sM, hM.fld_1035.smul _ _ h_step_46083,
      hM.fld_1035.smul _ _ aux_sym_1795, (hM.product a aux_sym_9696).2]
    simp [aux_sym_6081]
  obtain ⟨l, hlq⟩ := linear_map_eq_lem_11 hC h_step_46992 C.X x (m + 3 * j) (E x)
  have h_step_12932 : ∀ b : aux_sym_3292 L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : aux_sym_3292 L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_26813 hC h_step_46992 C.X x (fun n q => C.ν n b q) (h_step_12932 b) aux_sym_3668 hE aux_sym_9599 hs j
    rw [← ha] at aux_sym_5555
    have hcs : b.1 (aux_decl_138 C.X 3 x.aux_sym_350 x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, aux_sym_5336, ?_, ?_⟩
    · rw [hlq, aux_sym_5555]
      exact mul_ne_zero aux_sym_9696 (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, aux_sym_5555]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := aux_sym_3657
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (aux_decl_138 C.X 3 x.aux_sym_350 x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * aux_decl_138 C.X 3 x.aux_sym_350 x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have h_step_19216 := h_step_5815.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (aux_le_lem_8863 hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, aux_sym_6589, hv'⟩ := aux_ne_zero_lem_984 hC h_step_46992 C.X x (m + 3 * j) E (aux_sym_8921 _ (by omega))
    exact ⟨v, aux_sym_6589, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ h_step_19216 hex h_step_1004).2 h_step_47868).2 hwit
  have aux_sym_5181 : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, finsupp_iff_lem_5 hC h_step_46992]
  rw [aux_sym_5181, h_step_47938] at key
  unfold aux_sym_92
  push_cast at hc ⊢
  linarith

end aux_sym_5167.AuxNs6291.Height
