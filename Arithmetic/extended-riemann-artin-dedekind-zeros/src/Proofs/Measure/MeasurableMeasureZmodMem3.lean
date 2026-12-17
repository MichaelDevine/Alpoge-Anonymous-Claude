module

public import Proofs.Measure.MeasurableMeasureIntegrableMem5
public import Proofs.Measure.MeasurableMeasureIntegrableLe71
public import Proofs.Measure.MeasureZmodDist38
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasureExpNnreal
import Proofs.Measure.MeasurableMeasureIntegrable65
import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem exp_mem_lem_14 (g : aux_sym_6503) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.aux_sym_2084 i := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.fld_2681)) g.fld_2271

private theorem exp_finset_eq_of_nnreal_lem_2 {g : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ht : g.AuxNs4445 a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.aux_sym_2084 i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (exp_mem_lem_14 g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (aux_sym_6503.aux_lem_23971 g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem measurable_of_nnreal_lem_4 {g : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ht : g.AuxNs4445 a) (m : ℕ) :
    Measurable (a m) := by
  rw [exp_finset_eq_of_nnreal_lem_2 ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem sum_mem_of_nnreal_finset_lem_3 {g : aux_sym_6503} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.AuxNs4445 (b i)) : g.AuxNs4445 (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem zmod_dist_le_lem_37 (hH : expNnrealDef_4) : ∀ c₀ h_step_49064 : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : AuxStruct286, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ aux_sym_7899 c₀ sc' g S z ∧ aux_sym_7899 h_step_49064 sc' g S z ∧
      ∃ h_step_35441 : ∀ α (l : Fin L), w.AuxNs3805 sc' (q α) (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831,
      ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
        dist (w.zmodNnrealDef_11 N J X) (aux_sym_4518 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.zmodNnrealDef_11 N (fun α => h_step_35441 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, h_step_51983⟩ := nnreal_le_lem_23 hH
  intro c₀ h_step_49064
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + h_step_49064 + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + h_step_49064 + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ h_step_34781 J L aux_sym_9303 hL2
  obtain ⟨⟨⟨h_step_14050, h_step_37521⟩, hW⟩, h_step_39070, h_step_3067, hST, hnz, h_step_56121, h_step_46499, aux_sym_4200, hη, h_step_32086⟩ := hM
  obtain ⟨h_step_49586, h_step_29689, h_step_43031, h_step_11860, h_step_24800, h_step_8078, h_step_12741, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_24639 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_2979 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := h_step_24639 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_43031
  have h_step_45916 : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_54353 : (0 : ℝ) < g.β * sc.T := by linarith
  have h_step_1003 : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le hβ) j
  have h_step_1147 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg aux_sym_4786.le r)
  have h_step_45997 : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg h_step_45916 (pow_nonneg aux_sym_4786.le r)) h_step_1147 cF
  have h_step_73 : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_7542 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  have h_step_40926 : sc.lo ≤ sc.Y := (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (h_step_7542.trans (sc.aux_sym_7862 P hP).2)
  have h_step_8188 : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg h_step_40752
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    nlinarith [sc.log_fld_46]
  have h_step_32759 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) aux_sym_9303
  have h_step_14704 : (0 : ℝ) < L := by linarith
  have h_step_44519 : 1 ≤ L := by exact_mod_cast h_step_32759
  have h_step_23698 : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (h_step_24639 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have h_step_25535 : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 h_step_44519)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := h_step_14050.trans (inv_anti₀ (pow_pos aux_sym_4786 r) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_157 : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left aux_sym_4786.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have h_step_28532 : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (div_le_div_of_nonneg_right hee aux_sym_4786.le) 4)
  have h_step_46660 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_54353.le k) (pow_nonneg aux_sym_4786.le r))
            (mul_le_mul_of_nonneg_left (h_step_1003 r) (pow_nonneg h_step_54353.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := h_step_24800
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46, aux_sym_5686 := sc.aux_sym_5686,
      aux_sym_10381 := h_step_157, aux_sym_1729 := inv_pos.2 (pow_pos aux_sym_4786 r), aux_sym_2272 := h_step_28532, aux_sym_3445 := sc.aux_sym_3445, fld_2523 := hτ',
      fld_1990 := h_step_46660 }
  have h_step_8966 : ∀ j, j ≤ c₀ + h_step_49064 → aux_sym_7899 j sc' g S z := fun j hj =>
    { aux_sym_7415 := ⟨⟨inv_anti₀ (pow_pos aux_sym_4786 j) (pow_le_pow_right₀ aux_sym_9572 (by omega)), h_step_37521⟩,
        (aux_sym_4585.aux_lem_21635 hW aux_sym_9572 (by omega) : aux_sym_4585 j sc g sc.T)⟩
      fld_935 := h_step_39070, aux_sym_7790 := h_step_3067, fld_767 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, aux_sym_9024 := hnz,
      log_fld_46 := h_step_56121, aux_sym_8480 := h_step_46499, aux_sym_4968 := aux_sym_4200, fld_1681 := hη,
      fld_2759 := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_step_21305 : ∀ α (l : Fin L),
      AuxNs5949 sc.n (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 ∧
      g.AuxNs4445 (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 ∧
      ∀ m μ, (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ ≤ 1 := fun α l =>
    le_of_nnreal_lem_111 (J α).aux_sym_3831 (h_step_34781.tiles α) (hθ l)
  have hWr : aux_sym_4585 cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := h_step_45997.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨h_step_49586.trans (le_self_pow₀ aux_sym_9572 (by omega)), h_step_29689.trans (le_self_pow₀ aux_sym_9572 (by omega)), h_step_73.trans h_step_43031,
      hXm.trans h_step_11860, hXm.trans h_step_24800, h_step_8078, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := h_step_12741 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos aux_sym_4786 r) cF) h_step_73
    gcongr
  have h_step_25441 : ∀ α (l : Fin L),
      Nonempty (w.AuxNs3805 sc' (q α) (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831) := by
    intro α l
    have h_step_1097 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
      refine sc.fld_2523.trans ((pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (h_step_14050.trans (inv_anti₀ (pow_pos (pow_pos aux_sym_4786 r) cF) h_step_73))))
    have aux_sym_2439 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact h_step_51983 w sc' g (sc.T ^ r) (le_self_pow₀ aux_sym_9572 (by omega)) le_rfl hWr
      (h_step_45997.trans (pow_le_pow_right₀ hX1 (by omega))) h_step_1097 h_step_37521 _ (q α) (h_step_21305 α l).1 (h_step_21305 α l).2.1 (h_step_21305 α l).2.2
      ((mul_le_mul_of_nonneg_left (h_step_45997.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (h_step_34781.aux_sym_1787 α))
      ((Real.log_le_iff_le_exp aux_sym_2439).1 (J α).log_fld_15)
  let h_step_35441 : ∀ α (l : Fin L), w.AuxNs3805 sc' (q α) (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 :=
    fun α l => (h_step_25441 α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg aux_sym_4786.le r)) (by linarith)
  have h_step_5139 : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos aux_sym_4786 r))
  have h_step_46890 : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le) aux_sym_4786.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ aux_sym_9572 (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos aux_sym_4786 r) aux_sym_4786]
    linarith
  have h_step_24743 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le)
      (div_le_div_of_nonneg_right (hee.trans hee') aux_sym_4786.le) 4)
  have h_step_12446 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg h_step_54353.le _) h_step_5139.le)
              (div_le_div_of_nonneg_left (pow_nonneg h_step_54353.le _) (inv_pos.2 (pow_pos aux_sym_4786 r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_54353.le _) (pow_nonneg aux_sym_4786.le _))
              (mul_le_mul_of_nonneg_left (h_step_1003 r) (pow_nonneg h_step_54353.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := h_step_24800
    · rw [max_eq_left h]
      have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
      exact (pow_le_pow_left₀ (div_nonneg h_step_41509 h_step_5139.le)
        (div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 (hee.trans hee')) 20).trans sc.fld_1990
  let h_step_3506 : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862,
      aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46, aux_sym_5686 := sc.aux_sym_5686, aux_sym_10381 := sc.aux_sym_10381.trans (le_max_left _ _),
      aux_sym_1729 := h_step_5139, aux_sym_2272 := h_step_46890, aux_sym_3445 := sc.aux_sym_3445, fld_2523 := h_step_24743, fld_1990 := h_step_12446 }
  have h_step_8738 : ∀ α, ∃ J' : w.AuxNs3805 h_step_3506 (q α) (a α), J'.Y = (J α).Y := fun α =>
    AuxNs1686.AuxNs3805.aux_decl_337 w (J α) (sc' := h_step_3506) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose aux_sym_2608 h_step_18954 using h_step_8738
  have h_step_55155 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((h_step_21305 α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ h_step_25535]
  have h_step_46111 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (h_step_1003 r) (pow_nonneg h_step_54353.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := h_step_11860
      _ ≤ sc.Y := h_step_40926
    exact (Real.log_le_log (mul_pos (pow_pos h_step_54353 k) (pow_pos aux_sym_4786 r)) h1).trans h_step_8188
  have h_step_39906 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have h_step_27117 : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_step_14704.le h_step_23698 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_27117 (by norm_num)) aux_sym_4786.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg aux_sym_4786.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg h_step_54353.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ aux_sym_9572 (by omega)).trans (h_step_1003 _)) (pow_nonneg h_step_54353.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have h_step_49295 : ∀ α, ∃ F : w.AuxNs3805 h_step_3506 (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ),
      ∀ V, F.Y V = aux_sym_4518 Finset.univ fun l => (L : ℝ≥0)⁻¹ • (h_step_35441 α l).Y V := by
    intro α
    exact AuxNs1686.sum_eq_of_exp_log_lem w (sc := h_step_3506) (Finset.univ : Finset (Fin L)) (N := L) (by simp) h_step_44519
      (fun l => (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (h_step_35441 α l).toAuxStruct96) (inv_pos.2 (pow_pos aux_sym_4786 r)).le (fun l _ => (h_step_21305 α l).1)
      (fun l _ => (h_step_35441 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast h_step_44519))
      (h_step_55155 α) (inv_pos.2 (pow_pos aux_sym_4786 r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg h_step_14704.le (inv_nonneg.2 (pow_nonneg aux_sym_4786.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) h_step_46111 (h_step_23698.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) h_step_39906
      (J α).hat (J α).log_fld_15
  choose F hF using h_step_49295
  have h_step_45784 : ∀ α, g.AuxNs4445 (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ) := fun α =>
    sum_mem_of_nnreal_finset_lem_3 Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (h_step_21305 α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := finset_sum_le_lem_118 h_step_44519 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have h_step_36098 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (expNnrealFinsetDef g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).aux_sym_3831 m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [lt_of_nnreal_lem_10 (J α).aux_sym_3831 (h_step_34781.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [h_step_36098, abs_sub_le_iff]
    constructor <;> linarith
  have h_step_7850 : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have aux_sym_10234 : (1 : ℝ) ≤ z := by linarith
    have h_step_18726 : (0 : ℝ) < z := by linarith
    have h_step_45611 : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos h_step_18726 3)).2 (by rw [one_mul]; exact le_self_pow₀ aux_sym_10234 (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz h_step_46499 (Nat.cast_nonneg _) h_step_18726.le) hη g.fld_2681.le (mul_nonneg h_step_18726.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left h_step_45611 hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have h_step_513 : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 h_step_14704.le) (inv_anti₀ (pow_pos hS0 7) aux_sym_9303) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul h_step_7850 h_step_513 (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have h_step_14798 : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := h_step_24639 23 (by omega)
    have h_step_19766 : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h_step_38964 : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos aux_sym_4786 r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) aux_sym_4786.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * h_step_38964
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_14798 aux_sym_4786.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left h_step_19766 hSn
  refine ⟨sc', rfl, rfl, rfl, h_step_8966 c₀ (by omega), h_step_8966 h_step_49064 (by omega), h_step_35441, fun X hX => ?_⟩
  have h_step_20499 : w.zmodNnrealDef_11 N J X = w.zmodNnrealDef_11 N aux_sym_2608 X := by
    simp only [AuxNs1686.zmodNnrealDef_11, AuxNs1686.nnrealFinsetDef, h_step_18954]
  have hreg := finset_eq_of_zmod_nnreal_lem w N L F h_step_35441 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [h_step_20499, ← hreg]
  have h_step_12338 : ∀ aux_sym_2730 : σ × Fin N, dist ((aux_sym_2608 aux_sym_2730.1).Y (X aux_sym_2730)) ((F aux_sym_2730.1).Y (X aux_sym_2730)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro aux_sym_2730
    have h_step_6856 : AuxNs2909 (X aux_sym_2730) := (aux_iff_lem_1763.mp hX).1 aux_sym_2730
    have h1 := dist_le_of_zmod_nnreal_lem_14 w (aux_sym_2608 aux_sym_2730.1) (F aux_sym_2730.1) h_step_6856
    have h2 := le_of_measurable_nnreal_lem_3 (n := sc.n) (measurable_of_nnreal_lem_4 (h_step_34781.tiles aux_sym_2730.1))
      (measurable_of_nnreal_lem_4 (h_step_45784 aux_sym_2730.1)) (h_step_34781.tiles aux_sym_2730.1) (h_step_45784 aux_sym_2730.1) (J aux_sym_2730.1).le_one
      (h_step_55155 aux_sym_2730.1) (hδ aux_sym_2730.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.zmodNnrealDef_11 N aux_sym_2608 X) (w.zmodNnrealDef_11 N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [dist_sum_eq_of_zmod_lem_2 w N aux_sym_2608 F X hX]
    calc _ ≤ ∑ h_step_7484 : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun aux_sym_2730 _ => h_step_12338 aux_sym_2730
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h_step_6083 : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have h_step_12408 : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg h_step_12408 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left h_step_6083 (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end aux_sym_10207.AuxNs3800

end
