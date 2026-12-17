module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open Filter Topology

private lemma zmod_complex_mem_lem {p : ℕ} [NeZero p] (Λ : PeriodPair) {ω : ℂ}
    (hω : ω ∈ Λ.lattice) (n : ℕ) :
    (n : ℂ) * ω / p - ((n : ZMod p).val : ℂ) * ω / p ∈ Λ.lattice := by
  rw [ZMod.val_natCast]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hn : (n : ℂ) = ((n % p : ℕ) : ℂ) + p * ((n / p : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n p).symm
  have h : (n : ℂ) * ω / p - ((n % p : ℕ) : ℂ) * ω / p = (n / p) • ω := by
    rw [nsmul_eq_mul, hn]
    field_simp
    ring
  rw [h]
  exact nsmul_mem hω _

private lemma mem_of_zmod_lem_11 {p : ℕ} [NeZero p] (Λ : PeriodPair) (i : Fin 2)
    (a : Fin 2 → ZMod p) :
    aux_sym_728 Λ a + ![Λ.ω₁, Λ.ω₂] i / p - aux_sym_728 Λ (a + Pi.single i 1) ∈ Λ.lattice := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, b = a + Pi.single i 1 := ⟨_, rfl⟩
  rw [← hb]
  have h₀ := zmod_complex_mem_lem (p := p) Λ Λ.ω₁_mem_lattice
    ((a 0).val + if i = 0 then 1 else 0)
  have h₁ := zmod_complex_mem_lem (p := p) Λ Λ.ω₂_mem_lattice
    ((a 1).val + if i = 1 then 1 else 0)
  have e₀ : ((((a 0).val + if i = 0 then 1 else 0 : ℕ)) : ZMod p) = b 0 := by
    subst hb
    fin_cases i <;> simp
  have e₁ : ((((a 1).val + if i = 1 then 1 else 0 : ℕ)) : ZMod p) = b 1 := by
    subst hb
    fin_cases i <;> simp
  rw [e₀] at h₀
  rw [e₁] at h₁
  have e : aux_sym_728 Λ a + ![Λ.ω₁, Λ.ω₂] i / p - aux_sym_728 Λ b =
      ((((a 0).val + if i = 0 then 1 else 0 : ℕ) : ℂ) * Λ.ω₁ / p - ((b 0).val : ℂ) * Λ.ω₁ / p) +
        ((((a 1).val + if i = 1 then 1 else 0 : ℕ) : ℂ) * Λ.ω₂ / p - ((b 1).val : ℂ) * Λ.ω₂ / p) := by
    simp only [aux_sym_728]
    fin_cases i <;> simp <;> ring
  rw [e]
  exact add_mem h₀ h₁

private lemma complex_lem_242 (Λ : PeriodPair) (i : Fin 2) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) : (r : ℂ) * ![Λ.ω₁, Λ.ω₂] i ∉ Λ.lattice := by
  intro H
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp H
  have hm : ∃ k : ℤ, (k : ℝ) = r := by
    fin_cases i
    · have := LinearIndependent.pair_iff.mp Λ.indep ((m : ℝ) - r) n
        (by simp only [Complex.real_smul]; push_cast; simp at e; linear_combination e)
      exact ⟨m, by linarith [this.1]⟩
    · have := LinearIndependent.pair_iff.mp Λ.indep m ((n : ℝ) - r)
        (by simp only [Complex.real_smul]; push_cast; simp at e; linear_combination e)
      exact ⟨n, by linarith [this.2]⟩
  obtain ⟨k, hk⟩ := hm
  have aux_sym_6142 : (0 : ℤ) < k := by exact_mod_cast hk ▸ h0
  have aux_sym_6640 : k < 1 := by exact_mod_cast hk ▸ h1
  omega

theorem aux_lem_28624 : zmodComplexDef_12 := by
  intro p _ Λ l Y S G i _ hC a t ht
  obtain ⟨hS, -, hG⟩ := hC
  have hd := mem_of_zmod_lem_11 Λ i a
  set ω := ![Λ.ω₁, Λ.ω₂] i
  set b := a + Pi.single i 1
  have key : ∀ u : ℂ, |u.im| ≤ Y + 1 → ω / 2 + u * ω / p + aux_sym_728 Λ b ∉ Λ.lattice →
      G a (u + 1) = G b u := by
    intro u hu hz
    have e : ω / 2 + (u + 1) * ω / p + aux_sym_728 Λ a =
        (ω / 2 + u * ω / p + aux_sym_728 Λ b) + (aux_sym_728 Λ a + ω / p - aux_sym_728 Λ b) := by
      ring
    have hu' : |(u + 1).im| ≤ Y + 1 := by simpa using hu
    have hz' : ω / 2 + (u + 1) * ω / p + aux_sym_728 Λ a ∉ Λ.lattice := by
      rw [e]
      intro h
      have e' : ω / 2 + u * ω / p + aux_sym_728 Λ b = (ω / 2 + u * ω / p + aux_sym_728 Λ b) +
          (aux_sym_728 Λ a + ω / p - aux_sym_728 Λ b) - (aux_sym_728 Λ a + ω / p - aux_sym_728 Λ b) := by
        ring
      exact hz (e' ▸ sub_mem h hd)
    rw [((hG a).2 (u + 1) hu').2 hz', ((hG b).2 u hu).2 hz, hS, e]
    exact congrArg (S u * ·) (Λ.weierstrassP_add_coe _ ⟨_, hd⟩)
  by_cases hz : ω / 2 + t * ω / p + aux_sym_728 Λ b ∈ Λ.lattice
  swap
  · exact key t ht hz
  have h_step_42453 : ∀ δ : ℝ, 0 < δ → δ < 1 → G a (t + δ + 1) = G b (t + δ) := by
    intro δ h0 h1
    have hδ : |(t + δ).im| ≤ Y + 1 := by simpa using ht
    refine key _ hδ fun h => ?_
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    refine complex_lem_242 Λ i (r := δ / p) (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith)) ?_
    have e : ((δ / p : ℝ) : ℂ) * ω =
        (ω / 2 + (t + δ) * ω / p + aux_sym_728 Λ b) - (ω / 2 + t * ω / p + aux_sym_728 Λ b) := by
      push_cast
      ring
    rw [e]
    exact sub_mem h hz
  have fa : Tendsto (fun δ : ℝ => G a (t + δ + 1)) (𝓝[>] 0) (𝓝 (G a (t + 1))) := by
    have hc : ContinuousAt (G a) (t + 1) :=
      ((hG a).1 (t + 1) (by simpa using ht)).continuousAt
    have hl : Tendsto (fun δ : ℝ => t + (δ : ℂ) + 1) (𝓝 0) (𝓝 (t + 1)) := by
      have : Continuous (fun δ : ℝ => t + (δ : ℂ) + 1) := by fun_prop
      simpa using this.tendsto 0
    exact (hc.tendsto.comp hl).mono_left nhdsWithin_le_nhds
  have fb : Tendsto (fun δ : ℝ => G b (t + δ)) (𝓝[>] 0) (𝓝 (G b t)) := by
    have hc : ContinuousAt (G b) t := ((hG b).1 t ht).continuousAt
    have hl : Tendsto (fun δ : ℝ => t + (δ : ℂ)) (𝓝 0) (𝓝 t) := by
      have : Continuous (fun δ : ℝ => t + (δ : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    exact (hc.tendsto.comp hl).mono_left nhdsWithin_le_nhds
  have ev : (fun δ : ℝ => G a (t + δ + 1)) =ᶠ[𝓝[>] 0] fun δ => G b (t + δ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    exact h_step_42453 δ hδ.1 hδ.2
  exact tendsto_nhds_unique (fa.congr' ev) fb

end AuxNs3019.AuxNs6114.AuxNs4897
