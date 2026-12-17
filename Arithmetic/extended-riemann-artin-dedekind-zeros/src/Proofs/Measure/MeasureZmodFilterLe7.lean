module

public import Proofs.Topology.ZmodFilterFinset2
public import Proofs.Topology.ZmodFilterFinsetEq2
public import Proofs.Measure.MeasureZmodFilterEq2
public import Proofs.Topology.FilterLogSqrtLe8
public import Proofs.Measure.MeasureZmodFilterLe42
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem zmod_exp_le_lem_9 (hH : expNnrealDef_4) (hR : zmodDistExpDef) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : AuxStruct286) (g' : aux_sym_6503), 4 * aux_sym_2776 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → aux_sym_6649 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, AuxNs3837 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, aux_sym_2776 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.aux_sym_2084 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.AuxNs3805 sc' (2 ^ k i) (aux_sym_9833.Cone.auxDef_5939 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302))
        (aux_sym_10576 (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : AuxStruct196 κ m → ZMod (2 ^ sc'.n)) (x : aux_sym_8954 𝓔 N) =>
          fun α => A α + ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (AuxStruct302.aux_sym_8746 (5 * m : ℝ≥0)) (aux_sym_10576 (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨aux_sym_9729, aux_sym_1771, hTop⟩ := zmod_dist_le_lem hH hR
  refine ⟨aux_sym_9729 + 10, aux_sym_1771 + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N h_step_55697 ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 h_step_2433 sc' g' hn' h_step_42058 hω hT' hG hβ
    he1 aux_sym_5187 k h_step_43154 h_step_17422 h_step_53081 aux_sym_11025 h_step_51685 h_step_41141 J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, h_step_49283, -⟩ := h_step_42058.aux_sym_7415
  obtain ⟨h_step_962, -, -⟩ := h_step_42058.aux_sym_4140
  have h_step_49552 : (100 : ℝ) ≤ sc'.T := sc'.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_step_49552
  have h_step_10953 : 1 ≤ g'.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_17974 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_4520 : AuxNs1240 aux_sym_1771 sc' g' := AuxNs1240.mono (by omega) h_step_42058.aux_sym_7415
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have aux_sym_4786 : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) aux_sym_9572
  have h_step_54507 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  have h_step_50216 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact h_step_17422 i
  have htop : ∀ i, ∀ B : aux_sym_1797 → ZMod (2 ^ k i), AuxNs2909 B →
      dist (aux_decl_921 (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • aux_sym_9505 w.A.toAuxStruct53 fun o => (B o).val / 2 ^ sc'.n))
        (aux_sym_9505 w.A.toAuxStruct53 fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ aux_sym_9729 * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (aux_sym_1771 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (aux_sym_1771 * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((aux_sym_1771 + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ h_step_17974 (Nat.mul_le_mul_right (sc'.n + 1) (by omega : aux_sym_1771 ≤ aux_sym_1771 + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (h_step_51685 i)
    have aux_sym_4200 : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [h_step_50216 i, hrp, h_step_54507])
    have h1 := hTop w sc' g' h_step_4520 (by rw [hT']; exact he1) (by rw [hT']; exact aux_sym_5187) (k i) (aux_sym_11025 i) hY aux_sym_4200
    rw [h_step_41141] at h1
    exact h1 (J i) B hB
  clear hTop
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast aux_sym_11025 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := h_step_50216 0
  have h_step_6634 : ∀ α : AuxStruct196 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact h_step_50216 α.2
  have h_step_4010 : ∀ α : AuxStruct196 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, h_step_31128, hτ1, hnum⟩ := AuxNs4212.sqrt_le_of_log_lem (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (AuxStruct196 κ m) : ℝ)) (R := max aux_sym_2776 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : AuxStruct196 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (aux_sym_9729 : ℝ))
    h_step_962 hS.aux_sym_1209
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748)
    (by positivity) (by push_cast; linarith only [h_step_22233])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.fld_2473 (by linarith only [h_step_22233]) (by positivity) (by linarith only [h_step_36657])
      nlinarith only [h1, h_step_36657])
    (le_max_right _ _)
    (by rcases le_total aux_sym_2776 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => h_step_4010 α)
    (by
      calc ∑ α : AuxStruct196 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : AuxStruct196 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [h_step_6634 α, h_step_54507]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.aux_sym_7420; push_cast at this; linarith only [this])
  have h1 := AuxNs207.aux_lem_17874 hle (AuxNs4212.auxDef_11098 (κ := κ) aux_sym_11025)
  have hM := AuxNs207.aux_lem_29905 (AuxNs207.aux_lem_18682 (AuxNs4212.auxDef_11098 (κ := κ) aux_sym_11025))
    (AuxNs207.of_nnreal_lem_76 (5 * m : ℝ≥0) (aux_sym_7357.card_of_log_nnreal_lem_13 (sc := sc') h_step_42058.aux_sym_4140 (by rwa [hT'] at hσ ⊢)
      (Q := fun α : AuxStruct196 κ m => 2 ^ k α.2) (fun α => by linarith only [h_step_6634 α, h_step_54507]) (fun α => J α.2) le_rfl))
  have h2 := AuxNs207.of_finset_card_lem_15 h1 (AuxNs4212.bijective_of_finset_lem_4 𝓔 N) h_step_31128 hτ1
    (by
      first
      | exact AuxNs4212.finset_card_le_lem_42 (κ := κ) (N := N) aux_sym_11025 (𝓔 := 𝓔) h_step_15686
      | (convert AuxNs4212.finset_card_le_lem_42 (κ := κ) (N := N) aux_sym_11025 (𝓔 := 𝓔) h_step_15686 using 4 <;> rfl)
      | (convert AuxNs4212.finset_card_le_lem_42 (κ := κ) (N := N) aux_sym_11025 (𝓔 := 𝓔) h_step_15686 using 2 <;> simp)) hM
  have h3 := AuxNs207.aux_lem_398 h2 (AuxNs207.MeasureDistNs.of_nnreal_lem_32 (w := w) (AuxNs4212.bijective_of_finset_lem_4 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := AuxNs207.aux_lem_14883 (h_step_36240 := fun (A : AuxStruct196 κ m → ZMod (2 ^ sc'.n)) (x : aux_sym_8954 𝓔 N) =>
      fun α => A α + ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((finsetDef_400 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := AuxNs207.aux_lem_9056 h4 (AuxNs4212.sqrt_card_of_zmod_lem aux_sym_11025 J (5 * m : ℝ≥0) htop)
  have hz : AuxNs207.aux_sym_7087 (AuxNs207.add (aux_sym_10576 (w := w) 𝓔 N ϖ R) AuxNs207.aux_sym_256) (aux_sym_10576 (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.aux_sym_256]
  have aux_sym_10106 := AuxNs207.aux_lem_32163 h5 hz
  refine AuxNs207.aux_lem_29511 aux_sym_10106 ?_
  have aux_sym_5406 : Θ ^ 10 ≤ Θ ^ (aux_sym_9729 + 10) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_23329 : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact aux_sym_4786) _
  rw [hT'] at hnum
  simp only [aux_sym_7357.aux_decl_302]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right aux_sym_5406 h_step_23329]

end aux_sym_10207.Filter
