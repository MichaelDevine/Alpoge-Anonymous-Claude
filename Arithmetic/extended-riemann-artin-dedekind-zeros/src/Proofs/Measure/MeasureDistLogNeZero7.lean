module
public import Proofs.Measure.MeasureDistLogLe6
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDistExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

set_option maxHeartbeats 800000 in
theorem dist_log_ne_zero_lem_4 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st - 2 * k * σ' * nnrealSumDef_3 e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨h_step_24890, hU⟩ := log_nnreal_ne_zero_lem_7 hS 1
  obtain ⟨aux_sym_9065, hL⟩ := aux_sym_10207.AuxNs124.AuxNs5731.nnreal_le_lem_6 hS 1
  refine ⟨h_step_24890 + aux_sym_9065 + 20, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp
    h_step_53483 hlh Θ h_step_22233 hQ h_step_55190 h_step_45884 J k ν hν aux_sym_9068 h_step_33949 h_step_11153 h_step_12390 σ' hσ1 h_step_41347 h_step_13805 hΛ Z aux_sym_5944 D h_step_5815 h_step_3064 hDz p hp => ?_⟩
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_41279 : (0 : ℝ) < σ' := by linarith
  have h_step_4729 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_step_41279
  have h_step_26573 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have h_step_5248 : 0 ≤ hi := by linarith
  obtain ⟨h_step_8675, h_step_4250⟩ := MeasureDistNs14.le_of_log_lem_32 (c := c) (by omega) hR h_step_45884 h_step_55190
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, h_step_37110⟩ := card_le_of_nnreal_lem_16 sc.n st hlo hsupp h_step_53483 h_step_10179.le_one
  have aux_sym_4448 := card_le_of_nnreal_lem_6 e sc.n st hlo h_step_5248 hsupp h_step_10179.le_one
  obtain ⟨hR1, h_step_2433⟩ := h_step_3064 ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have aux_sym_6163 : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_step_41279]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h_step_56018 : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H h_step_10179 J (ν v) (h_step_11153 v) _ aux_sym_6163).2 Z aux_sym_5944
    have h := MeasureDistNs14.dist_le_lem_372 h_step_4729 hx hxd
    rw [h_step_56018] at h
    exact h
  have h_step_6153 : ∀ v, (σ' • (z v).Y Z).aux_sym_181 = 0 := fun v => by
    rw [aux_sym_6440.aux_sym_1080, (z v).mean Z aux_sym_5944, mul_zero]
  set D' : aux_sym_10033.AuxStruct29 w.A.M k := AuxNs207.nnrealDef_29 hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = aux_sym_10033.aux_decl_664 R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [h_step_5815 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', AuxNs207.nnrealDef_29, matrixDetDef_15, AuxNs207.aux_sym_439, aux_sym_3825, aux_sym_9362]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with h_step_42076
  have aux_sym_2439 : q0 ≠ 0 := by simp [h_step_42076]
  have h_step_15043 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact aux_sym_9320 v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.aux_sym_228.aux_sym_347 q0) (D'.aux_sym_228.aux_sym_347 q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.aux_sym_228.aux_sym_347 q0) (D'.aux_sym_228.aux_sym_347 q0) ≤ ∑ v, dist (D.z v) (D'.z v) := aux_sym_10033.dist_sum_le_lem_20 D D' hg q0 aux_sym_2439
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => h_step_15043 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_33769 : |(D'.aux_sym_228.aux_sym_347 q0).aux_sym_181| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.sum_eq_lem_765 aux_sym_2439]
    calc |∑ v, (D'.z v).aux_sym_181| ≤ ∑ v, |(D'.z v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := aux_sym_6440.dist_le_lem_339 hm (D'.z v) (σ' • (z v).Y Z)
          rw [h_step_6153 v, sub_zero] at h
          have h2 := aux_sym_9320 v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_2202 : AuxNs207.auxDef_4804 ν (0, 1) := ⟨by simp, fun v => by simpa using h_step_12390 v⟩
  have h_step_30410 := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H h_step_10179 lo hi hsupp h_step_53483 hlh J ν hν aux_sym_9068 h_step_33949 h_step_11153
    σ' hσ1 h_step_41347 h_step_13805 hΛ R hR1 h_step_2433 0 aux_sym_2202 (by norm_num; linarith [h_step_10179.aux_sym_6723]) Θ hQ Z aux_sym_5944
  set a := aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (0, 1) σ' R z).Y Z) with h_step_6211
  have ha0 : 0 ≤ a := aux_sym_6881 _
  have h_step_2061 : (k : ℝ) ≠ 0 := aux_sym_6142.ne'
  have h_step_20038 : (σ' : ℝ) ≠ 0 := h_step_41279.ne'
  have h_step_46732 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 q0).aux_sym_2728 = (k : ℝ) * σ' * a := by
    have hY : (AuxNs207.aux_sym_5632 hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.aux_sym_228.aux_sym_347 q0).aux_sym_2728 := rfl
    rw [h_step_6211, hY, aux_sym_10020.aux_eq_lem_14871]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with h_step_18713
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt h_step_41279.le).symm
  have hs1 : 1 ≤ s := by rw [h_step_18713]; exact Real.one_le_sqrt.mpr h_step_14561
  have hs0 : 0 < s := by linarith
  have h_step_285 : a ^ 2 ≤ nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := h_step_30410
  have h_step_52409 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st - 2 * k * σ' * nnrealSumDef_3 e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left h_step_285 (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st - 2 * k * σ' * nnrealSumDef_3 e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have h_step_47360 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) = aux_sym_2804 (D.aux_sym_228.aux_sym_347 q0) := by
    rw [D.aux_sym_228.aux_eq_lem_11738 hp, D.aux_sym_228.aux_eq_lem_11738 aux_sym_2439]
  have hA : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := aux_sym_6440.aux_eq_lem_10909 hm (D'.aux_sym_228.aux_sym_347 q0)
    rw [h_step_46732] at h
    have h1 : (D'.aux_sym_228.aux_sym_347 q0).aux_sym_181 ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (h_step_33769.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply MeasureDistNs14.aux_le_lem_3979 (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.aux_sym_228.aux_sym_347 q0) (D'.aux_sym_228.aux_sym_347 q0) 0
    have e1 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 q0) = dist (D.aux_sym_228.aux_sym_347 q0) 0 := rfl
    have e2 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 q0) = dist (D'.aux_sym_228.aux_sym_347 q0) 0 := rfl
    have h_step_23329 : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left h_step_41279.le aux_sym_4786 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h_step_23329 aux_sym_6142.le]
  have h_step_14704 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have aux_sym_9303 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h_step_31842 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := MeasureDistNs14.aux_le_lem_1131 h_step_26573 h_step_14561 hs0.le h_step_31842 aux_sym_9572 hM1 hPl (Nat.cast_nonneg _) h_step_4250 (Nat.cast_nonneg _) h_step_8675 hc0
    h_step_14704 aux_sym_9303 h_step_37110 aux_sym_4448 h_step_5248 h_step_13805 ha0 h_step_52409
  have hfin := MeasureDistNs14.aux_le_lem_6568 aux_sym_6142.le hss hs1 aux_sym_9572 hM1 hPl (Nat.cast_nonneg _) h_step_4250 (Nat.cast_nonneg _) h_step_8675 hc0 h_step_14704 aux_sym_9303
    rfl (MeasureDistNs14.aux_le_lem_7495 (by omega) h_step_8675) (aux_sym_6881 _) hF hab h_step_52409
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h_step_41279, Real.rpow_one, h_step_18713,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end aux_sym_10207.AuxNs124.AuxNs3147
