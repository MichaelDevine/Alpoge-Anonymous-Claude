module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureZmodNnrealLe15
public import Proofs.Measure.MeasureZmodNnrealEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem ne_zero_of_exp_nnreal_lem_2 {g : aux_sym_6503} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α))
    (h_step_23016 : ∀ α, g.AuxNs4445 (a α)) (aux_sym_4153 : ∀ α m μ, a α m μ ≤ 1) {aux_sym_998 h_step_47293 : ℝ} (h_step_5902 : 0 ≤ aux_sym_998)
    (h_step_10953 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < h_step_47293) :
    (∀ α, AuxNs5949 n ((aux_sym_998.toNNReal • a) α)) ∧ (∀ α m μ, ((aux_sym_998.toNNReal • a) α m μ : ℝ) ≤ aux_sym_998) ∧
      ∀ α m μ, (aux_sym_998.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293 := by
  have hc : ((aux_sym_998.toNNReal : ℝ)) = aux_sym_998 := Real.coe_toNNReal _ h_step_5902
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ aux_sym_8036 => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, aux_sym_6647⟩ := ha α
    refine ⟨fun m => ?_, ⟨aux_sym_998.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show aux_sym_998.toNNReal * a α m μ = 0
      rw [aux_sym_6647 m hm]
      simp
  · show ((aux_sym_998.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ aux_sym_998
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_4153 α m μ
    rw [NNReal.coe_mul, hc]
    calc aux_sym_998 * (a α m μ : ℝ) ≤ aux_sym_998 * 1 := mul_le_mul_of_nonneg_left h1 h_step_5902
      _ = aux_sym_998 := mul_one aux_sym_998
  · have hne' : a α m μ ≠ 0 := fun h => aux_sym_8036 (by
      show aux_sym_998.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
      by_contra h
      push Not at h
      exact hne' ((h_step_23016 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, h_step_55639⟩ := hμ
    have hη := g.fld_2681
    have hβ := g.fld_2271
    have aux_sym_8999 : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have h_step_34010 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp aux_sym_8999
    have h_step_47289 : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have h_step_34463 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr h_step_47289
    constructor
    · calc (1 : ℝ) ≤ g.β := h_step_10953
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le h_step_34010
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_step_55639
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left h_step_34463 hβ.le
        _ < h_step_47293 := hK

theorem ne_zero_of_nnreal_lem_4 {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T aux_sym_998 lo hi aux_sym_1872 : ℝ} {k : ℕ}
    (h_step_5902 : 0 < aux_sym_998) (h_step_49956 : hi ≤ aux_sym_1872) (hk : 0 < k) (aux_sym_969 : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (aux_sym_3898 : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ aux_sym_998 * ((a i m μ : ℝ) - a j m μ) ∧
      aux_sym_998 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (aux_sym_998.toNNReal • a) j m μ ≤ (aux_sym_998.toNNReal • a) i m μ ∧
      (aux_sym_998.toNNReal • a) i (m + 1) μ ≤ (aux_sym_998.toNNReal • a) j m μ) ∧
    (∀ m μ, ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ∧
        ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / k ≤ ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ∧
        ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((aux_sym_998.toNNReal : ℝ)) = aux_sym_998 := Real.coe_toNNReal _ h_step_5902.le
  have hdiff : ∀ m μ, ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ =
      aux_sym_998 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_2030 : ∀ m μ, ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ∧
        ((aux_sym_998.toNNReal • a) i m μ : ℝ) - (aux_sym_998.toNNReal • a) j m μ ≤ μ := by
    intro m μ aux_sym_8036
    rw [hdiff] at aux_sym_8036 ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => aux_sym_8036 (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := aux_sym_3898 m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := aux_sym_969
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, h_step_2030, fun m μ aux_sym_8036 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := h_step_2030 m μ aux_sym_8036
    exact ⟨hhi.trans h_step_49956, h1, h2⟩

theorem zmod_dist_eq_zero_of_nnreal_lem (w : AuxNs1686) (sc : AuxStruct286) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, AuxNs5949 sc.n (a α)) {V : σ → aux_sym_1797 → ℤ} {x : w.A.M.F} (hx : w.AuxNs6522 sc a V x) {aux_sym_998 : ℝ}
    (h_step_5902 : 0 ≤ aux_sym_998) :
    (aux_sym_998.toNNReal • x).aux_sym_181 = 0 ∧ w.aux_sym_49 (aux_sym_998.toNNReal • x) (aux_sym_998 * sc.G) (aux_sym_998 * sc.G) (aux_sym_998 * sc.e) ∧
      sc.ω.AuxNs6603 (1 / 10) fun P => ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E V →
        dist (w.A.auxDef_6224 P (aux_sym_998.toNNReal • x)) (w.aux_decl_413 P sc.n (aux_sym_998.toNNReal • a) E) ≤ aux_sym_998 * sc.e := by
  obtain ⟨h_step_47938, ⟨y, hy, hdy⟩, h_step_50292⟩ := hx
  have hc : ((aux_sym_998.toNNReal : ℝ)) = aux_sym_998 := Real.coe_toNNReal _ h_step_5902
  refine ⟨?_, ⟨aux_sym_998.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [aux_sym_6440.aux_sym_1080, h_step_47938, mul_zero]
  · have h := IsRat.smul w.aux_sym_8186 hy aux_sym_998.toNNReal
    rwa [hc] at h
  · rw [aux_sym_10020.dist_eq_of_nnreal_lem, hc]
    exact mul_le_mul_of_nonneg_left hdy h_step_5902
  · unfold AuxNs26.AuxNs6603 at h_step_50292 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_step_50292
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP.1
    rw [AuxNs1686.eq_of_nnreal_lem_142 w P h7 ha aux_sym_998.toNNReal hE.1, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) h_step_5902

theorem of_zmod_lem_191 {c : ℕ} (hc : 2 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (h_step_4520 : AuxNs1240 c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925]
    [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {X : aux_sym_1797 → ZMod N} {T₀ : aux_sym_1797 → h_step_41925} {T₁ : aux_sym_1797 → h_step_39495}
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (aux_sym_4014 β)] {U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β)}
    (hU₀ : ∀ a, auxDef_10189 (U (.inl a)) T₀) (hU₁ : ∀ b, auxDef_10189 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T)
    (h_step_2016 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω β => E β ω) ∧
      ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ sc.τ / 4)
    (h_step_19525 : (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs1163 (sc.τ / 4) E (fun α => α.elim (aux_sym_1850 X) fun β => aux_sym_1850 (U β)) := by
  intro P hP
  obtain ⟨E, h_step_50981, h_step_42209⟩ := h_step_2016 P hP
  have h_step_17289 : AuxNs2909 (aux_sym_352 X (aux_sym_352 T₀ T₁)) := h_step_1663
  have aux_sym_5944 : Loc (aux_sym_352 T₀ T₁) := (AuxNs2909.snd h_step_17289).1
  have hX : AuxNs2909 X := AuxNs2909.aux_decl_90 h_step_17289
  have hXZ : Indep X (aux_sym_352 T₀ T₁) := AuxNs2909.aux_lem_150 h_step_17289
  have hV : ∀ β, auxDef_10189 (aux_sym_1850 (U β)) (aux_sym_352 T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, h_step_37521⟩, -, -, h_step_49283, -⟩ := h_step_4520
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_15323 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_10953 : (1 : ℝ) ≤ g.β := by linarith
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_2699 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 hc
  have h_step_31844 : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
  have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have h_step_17208 : (0 : ℝ) ≤ (aux_sym_4014 (.inr j) : ℝ) := by positivity
  have h_step_17581 : (aux_sym_4014 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_step_17208 h_step_13241) h_step_19525
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ aux_sym_4014 (.inr j) := hQ
      _ ≤ N := h_step_17581
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_step_45884
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', h_step_44198, h_step_10254, h_step_23858⟩ := zmod_option_le_lem aux_sym_5944 hm hX hXZ hV h_step_50981
  refine ⟨E', h_step_44198, ?_⟩
  rintro (_ | β)
  · refine h_step_23858.trans ?_
    have h_step_7190 : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have h_step_49034 : (0 : ℝ) < g.β := g.fld_2271
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ h_step_7190]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) h_step_51406) (by linarith [sc.aux_sym_3445])
  · exact (h_step_10254 β).trans (h_step_42209 β)

end aux_sym_9833
