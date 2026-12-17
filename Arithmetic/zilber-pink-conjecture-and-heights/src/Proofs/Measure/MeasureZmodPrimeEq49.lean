module

public import Proofs.Measure.MeasureZmodPrimeEq24
public import Proofs.Measure.MeasureZmodPrime63

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {Y G W Y₁ Y₂ : AuxNs112 a} {Φ : AuxNs473 Y 0}
theorem aux_eq_lem_4058 {ε : ℝ} (h : Y₁ = Y₂) (Φ : AuxNs473 Y₁ ε) :
    ∃ Ψ : AuxNs473 Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.aux_sym_3452 = Φ.aux_sym_3452 := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem aux_lem_9488 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hn : Y.auxDef_9106 0 n) (hn' : Y.auxDef_9106 0 n')
    (hs : ∀ s, aux_sym_6440.AuxNs5301 n n' (Y.F (zmodDef_275 s))) (h₁ : Φ.AuxNs11 0 n) (h₂ : Φ.AuxNs11 0 n') :
    aux_sym_6440.AuxNs5301 n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.aux_sym_6701 _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.aux_lem_31647 (by linarith [h₁ hn, h₂ hn'])
theorem aux_lem_25774 (hc : AuxNs415 G Y) (h₁ : Φ.AuxNs11 0 (G.f 2)) (h₂ : Φ.AuxNs11 0 (G.h 2)) :
    G.auxDef_9106 2 Φ.H₀ :=
  aux_lem_9488 (aux_lem_22008 G 2) (aux_lem_31552 hc 0 2) (aux_lem_8974 hc 0 2)
    (fun s => hc.symm.of_zmod_lem_89 (aux_lem_23404 2) (by simp) (ne_zero_of_zmod_lem_21 s)
      (.inl (by cases s <;> simp [zmodDef_275]))) h₁ h₂
theorem aux_lem_29043 (hc : AuxNs415 G Y) (h₁ : Φ.AuxNs11 0 G.V) (h₂ : Φ.AuxNs11 0 G.V') :
    aux_sym_6440.AuxNs5301 G.V G.V' Φ.H₀ :=
  aux_lem_9488 G.aux_lem_27520 ((aux_lem_22008 Y 0).aux_lem_29127 (aux_lem_31552 hc 0 0) (aux_lem_31552 hc 0 1))
    ((aux_lem_22008 Y 0).aux_lem_29127 (aux_lem_8974 hc 0 0) (aux_lem_8974 hc 0 1))
    (fun s => (hc.symm.aux_lem_11901 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_lem_19135 {z : M.F} (h₀ : G.auxDef_9106 0 z) (hV : aux_sym_6440.AuxNs5301 G.V G.V' z) :
    G.auxDef_9106 1 z := by
  have o := aux_lem_22008 G 0
  have k := G.aux_sym_9629
  have := (G.aux_lem_27520.aux_sym_6701 z).1 hV
  rw [V, V', aux_sym_7494 (G.f 0), aux_sym_7494 (G.h 0), o.aux_lem_27896 k.2.2.1 h₀,
    o.symm.aux_lem_27896 k.2.2.2.symm h₀.symm] at this
  exact ((aux_lem_22008 G 1).aux_sym_6701 z).2 (by linarith [(o.aux_sym_6701 z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_le_lem_6864 {i : ℕ} {z : M.F} (h : G.auxDef_9106 i z) :
    aux_sym_3781 (G.f i) (G.h i) z ≤ 0 := by
  rw [aux_sym_3781, ((aux_lem_22008 G i).aux_sym_6701 z).1 h, neg_zero]
theorem aux_le_lem_6708 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (h₁ : AuxNs3724 Y W Y₁)
    (h₂ : AuxNs3724 W Y₂ Y) (v₁ : Φ.aux_sym_384 0 Y₁) (v₂ : Φ.aux_sym_384 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * aux_sym_3781 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * aux_sym_2804 (W.f 0)) ^ 2 := by
  have o := aux_lem_22008 Y 0
  have kf := aux_lem_31552 h₁.1.symm 0 0
  have aux_sym_2565 := aux_lem_8974 h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.aux_lem_29127 o.aux_sym_5519 kf)
  have a₂ := v₂ (by rw [h₂.aux_lem_28.1]; exact o.aux_lem_29127 o.aux_sym_5519 aux_sym_2565)
  rw [h₁.2.1, aux_sym_7494 (Y.f 0), o.aux_eq_lem_8972 kf] at a₁
  rw [h₂.aux_lem_28.1, aux_sym_7494 (Y.f 0), o.aux_eq_lem_8972 aux_sym_2565, (aux_lem_22008 W 0).aux_sym_4301] at a₂
  have n₁ := h₁.2.1 ▸ aux_eq_lem_15214 (Y.f 0) (W.f 0)
  have n₂ := h₂.aux_lem_28.1 ▸ aux_eq_lem_15214 (Y.f 0) (W.h 0)
  rw [(aux_lem_22008 W 0).aux_eq_lem_14407 (aux_lem_31552 h₁.1 0 0), (aux_lem_22008 W 0).aux_sym_4301] at n₂
  simp only [aux_lem_28527 hM, zero_mul, add_zero] at a₁ a₂
  rw [aux_sym_3781, aux_sym_876 Φ.H₀, aux_sym_876 Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * aux_sym_2804 (W.f 0))]
theorem le_of_tendsto_eventually_lem_3 {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end aux_sym_4249.aux_sym_1256.AuxNs2598
