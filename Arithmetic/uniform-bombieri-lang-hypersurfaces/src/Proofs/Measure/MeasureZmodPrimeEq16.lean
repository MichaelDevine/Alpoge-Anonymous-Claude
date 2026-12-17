module

public import Proofs.Measure.MeasureZmodPrimeEq2
public import Proofs.Measure.MeasureZmodPrime5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {Y G W Y₁ Y₂ : AuxNs112 a} {Φ : AuxNs473 Y 0}

theorem aux_eq_lem_4058 {ε : ℝ} (h : Y₁ = Y₂) (Φ : AuxNs473 Y₁ ε) : ∃ Ψ : AuxNs473 Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.aux_sym_3452 = Φ.aux_sym_3452 := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem aux_lem_9488 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hn : Y.auxDef_9106 0 n) (hn' : Y.auxDef_9106 0 n')
    (hs : ∀ s, aux_sym_6440.AuxNs5301 n n' (Y.F (zmodDef_275 s))) (h₁ : Φ.AuxNs11 0 n) (h₂ : Φ.AuxNs11 0 n') : aux_sym_6440.AuxNs5301 n n' Φ.H₀ := by
  have sum : ∑ s, aux_sym_6129 (Y.F (zmodDef_275 s)) n + ∑ s, aux_sym_6129 (Y.F (zmodDef_275 s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.aux_sym_187 (hs s)
  exact h.aux_lem_31647 (by linarith [h₁ hn, h₂ hn'])
theorem aux_lem_25774 (hc : AuxNs415 G Y) (h₁ : Φ.AuxNs11 0 (G.f 2)) (h₂ : Φ.AuxNs11 0 (G.h 2)) : G.auxDef_9106 2 Φ.H₀ :=
  aux_lem_9488 (aux_lem_22008 G 2) (aux_lem_31552 hc 0 2) (aux_lem_8974 hc 0 2)
    (fun s => hc.symm.of_zmod_lem_89 (aux_lem_23404 2) (by simp) (ne_zero_of_zmod_lem_21 s) (.inl (by
      induction s using OnePoint.rec <;> simp [zmodDef_275]))) h₁ h₂
theorem aux_lem_29043 (hc : AuxNs415 G Y) (h₁ : Φ.AuxNs11 0 G.V) (h₂ : Φ.AuxNs11 0 G.V') : aux_sym_6440.AuxNs5301 G.V G.V' Φ.H₀ :=
  aux_lem_9488 G.aux_lem_27520 ((aux_lem_22008 Y 0).aux_lem_29127 (aux_lem_31552 hc 0 0) (aux_lem_31552 hc 0 1))
    ((aux_lem_22008 Y 0).aux_lem_29127 (aux_lem_8974 hc 0 0) (aux_lem_8974 hc 0 1)) (fun s => (hc.symm.aux_lem_11901 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_19135 {z : M.F} (h₀ : G.auxDef_9106 0 z) (hV : aux_sym_6440.AuxNs5301 G.V G.V' z) : G.auxDef_9106 1 z := by
  have o := aux_lem_22008 G 0
  have h₁ := o.aux_lem_27896 (aux_lem_31552 G.aux_sym_9629 0 1) h₀
  have h₂ := o.symm.aux_lem_27896 (aux_lem_8974 G.aux_sym_9629 0 1).symm h₀.symm
  have h₃ : aux_sym_6129 z G.V + aux_sym_6129 z G.V' = 0 := G.aux_lem_27520.aux_sym_187 hV
  rw [V, V', aux_sym_7494, aux_sym_7494 (G.h 0), h₁, h₂] at h₃
  exact (aux_lem_22008 G 1).aux_lem_31647 (by linarith [o.aux_eq_lem_14407 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_le_lem_6864 {i : ℕ} {z : M.F} (h : G.auxDef_9106 i z) : aux_sym_3781 (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((aux_lem_22008 G i).aux_sym_187 h)).le

theorem aux_le_lem_6708 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (h₁ : AuxNs3724 Y W Y₁) (h₂ : AuxNs3724 W Y₂ Y)
    (v₁ : Φ.aux_sym_384 0 Y₁) (v₂ : Φ.aux_sym_384 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * aux_sym_3781 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * aux_sym_2804 (W.f 0)) ^ 2 := by
  have o := aux_lem_22008 Y 0
  have aux_sym_3954 := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.aux_lem_28.1, aux_sym_7494 (Y.f 0), o.aux_eq_lem_8972 (aux_lem_8974 aux_sym_3954 0 0)]
  have w₁ := v₁ (aux_lem_31552 (h₁.aux_sym_258 Y.aux_sym_9629 aux_sym_3954) 0 0)
  have w₂ := v₂ (aux_lem_31552 (h₂.aux_lem_25335 aux_sym_3954 Y.aux_sym_9629) 0 0)
  have n₁ : aux_sym_2804 (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ aux_eq_lem_15214 (Y.f 0) (W.f 0)
  have n₂ : aux_sym_2804 (Y₂.f 0) ^ 2 = _ := h₂.aux_lem_28.1 ▸ aux_eq_lem_15214 (Y.f 0) (W.h 0)
  rw [(aux_lem_22008 W 0).aux_eq_lem_14407 (aux_lem_31552 h₁.1 0 0), (aux_lem_22008 W 0).aux_sym_4301] at n₂
  rw [← h₁.aux_lem_28.1, aux_lem_28527 hM, aux_lem_28527 hM, n₁] at w₁
  rw [e₂, aux_lem_28527 hM, aux_lem_28527 hM, n₂, (aux_lem_22008 W 0).aux_sym_4301] at w₂
  rw [aux_sym_3781]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * aux_sym_2804 (W.f 0))]

theorem le_of_tendsto_eventually_lem_3 {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end aux_sym_4249.aux_sym_1256.AuxNs2598
