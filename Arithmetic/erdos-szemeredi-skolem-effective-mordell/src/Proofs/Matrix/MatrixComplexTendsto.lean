module

public import Proofs.Matrix.MatrixComplexContinuous
public import Proofs.Matrix.MatrixComplexExp
public import Proofs.Matrix.MatrixDetRingHom16

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Filter Topology

variable {g : ℕ}

private def matrixComplexExpDef_25 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem complex_of_matrix_lem_40 {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ (w + (M : ℂ) • aux_sym_8733 τ a b) c =
      matrixComplexExpDef_25 M a τ w * aux_sym_3667 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • aux_sym_8733 τ a b = aux_sym_8733 τ (M • a) (M • b) := by
    simp only [aux_sym_8733, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, aux_lem_31008 g M τ w _ _ c hτ, matrixComplexExpDef_25, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem continuous_of_matrix_complex_lem_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ContinuousAt (matrixComplexDef_3 γ) τ := by
  have hden : Continuous (matrixComplexDef_27 γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixComplexDef_27 γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (aux_lem_29930 g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (matrixComplexDef_27 γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem matrix_complex_lem_30 (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      matrixComplexExpDef_25 M a x.1 x.2 := by
  unfold matrixComplexExpDef_25
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem aux_lem_24635 : auxDef_9293 := by
  intro hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 hX hC g
  obtain ⟨K, hK, h_step_21196⟩ := matrix_complex_lt_lem_2 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM aux_sym_2075 τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨h_step_37754, aux_sym_9445, s, r⟩ := p
  change AuxNs1421 h_step_37754 at hp
  have h_step_50112 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ aux_sym_2075
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ aux_sym_2075
  have h_step_13418 : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ aux_sym_2075
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h_step_50112
  have aux_sym_7333 : M ≠ 0 := hM.ne'
  have h_step_35130 : ∀ c, s * aux_sym_3667 M h_step_37754 0 c = aux_sym_3667 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [aux_sym_534, matrixComplexDef_45, aux_sym_5297, matrixComplexDef_138] using this
  have h_step_29447 : ∀ c, r * aux_sym_3667 M h_step_37754 aux_sym_9445 c = aux_sym_3667 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [aux_sym_534, matrixComplexDef_45] using this
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM h_step_50112 hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [matrixComplexDef_138]
    rw [← h_step_35130 c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← h_step_29447 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, h_step_17397⟩ := h_step_21196 M hM hKM h_step_37754 τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, matrixComplexDef_138]
      rw [h_step_35130 c]⟩
  obtain ⟨h_step_4341, A, h, h_step_9407, hA, hh, hθ⟩ := hT M hM h_step_13418 h_step_50112 γ hγ hcong
  have h_step_34578 : ∀ τ', AuxNs1421 τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (h_step_37754, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (h_step_34578 h_step_37754 hp 0)
  have key : ∀ c, h_step_4341 c = e := by
    intro c
    obtain ⟨c', h_step_44515, aux_sym_8036⟩ := hC g 2 M h_step_37754 c le_rfl hM h_step_50112 hp
    rw [h_step_9407 c c' h_step_44515, he, eq_div_iff (h_step_34578 h_step_37754 hp 0)]
    simp only [matrixComplexDef_138] at aux_sym_8036
    apply mul_right_cancel₀ aux_sym_8036
    have := (hθ h_step_37754 hp 0).2 c'
    rw [mulVec_zero, ← h_step_17397] at this
    rw [h_step_35130 c', this]
    ring
  have hθs : ∀ c, aux_sym_3667 M τ (A h_step_37754 *ᵥ aux_sym_9445) c =
      h (h_step_37754, aux_sym_9445) * e / r * aux_sym_3667 M τ z₀ c := by
    intro c
    have := (hθ h_step_37754 hp aux_sym_9445).2 c
    rw [← h_step_17397, key c] at this
    rw [this, ← h_step_29447 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A h_step_37754 *ᵥ aux_sym_9445) hM2 hτ
    ⟨h (h_step_37754, aux_sym_9445) * e / r, div_ne_zero (mul_ne_zero (h_step_34578 h_step_37754 hp aux_sym_9445) he0) hr,
      funext fun c => by
        simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have h_step_17512 : matrixComplexExpDef_25 M a τ z₀ = h (h_step_37754, aux_sym_9445) * e / r := by
    have h₁ := hθs c₂
    rw [hab, complex_of_matrix_lem_40 aux_sym_7333 hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨h_step_23618, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => matrixComplexDef_3 γ q.1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_403, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • aux_sym_8733 (h_step_23618 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, aux_sym_6822⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * matrixComplexExpDef_25 M a (h_step_23618 q) (aux_sym_403 q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | AuxNs1421 q.1} with h_step_38171
  have hpS : (h_step_37754, aux_sym_9445, s, r) ∈ S := hp
  have h_step_9938 : h_step_23618 (h_step_37754, aux_sym_9445, s, r) = τ := by rw [hfτ, h_step_17397]
  have aux_sym_6534 : aux_sym_403 (h_step_37754, aux_sym_9445, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← h_step_17397, hab, add_sub_cancel_right]
  have aux_sym_4233 : fs (h_step_37754, aux_sym_9445, s, r) = 1 := by
    rw [aux_sym_6822]
    simp only
    rw [he]
    field_simp [h_step_34578 h_step_37754 hp 0]
  have vr : fr (h_step_37754, aux_sym_9445, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [h_step_9938, aux_sym_6534, h_step_17512]
    field_simp [h_step_34578 h_step_37754 hp aux_sym_9445]
  have aux_sym_8299 : ContinuousWithinAt h_step_23618 S (h_step_37754, aux_sym_9445, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (h_step_37754, aux_sym_9445, s, r)) (continuous_of_matrix_complex_lem_7 hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have aux_sym_10311 : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (h_step_37754, aux_sym_9445, s, r) :=
    (hA h_step_37754 hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have aux_sym_7755 : ContinuousWithinAt aux_sym_403 S (h_step_37754, aux_sym_9445, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (h_step_37754, aux_sym_9445, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (aux_sym_10311.prodMk continuous_snd.fst.continuousWithinAt)
    have h_step_6662 : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => aux_sym_8733 σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have h_step_48847 : ContinuousWithinAt (fun q => aux_sym_8733 (h_step_23618 q) a b) S (h_step_37754, aux_sym_9445, s, r) :=
      h_step_6662.continuousAt.comp_continuousWithinAt aux_sym_8299
    exact hmul.sub (h_step_48847.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (h_step_37754, aux_sym_9445, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (h_step_37754, aux_sym_9445, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (h_step_37754, aux_sym_9445, s, r))
      (hh (h_step_37754, w (h_step_37754, aux_sym_9445, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (h_step_37754, aux_sym_9445, s, r) := by
    rw [aux_sym_6822]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (h_step_34578 h_step_37754 hp 0) he0)
  have cr : ContinuousWithinAt fr S (h_step_37754, aux_sym_9445, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((matrix_complex_lem_30 M a).continuousAt.comp_continuousWithinAt
        (aux_sym_8299.prodMk aux_sym_7755))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (h_step_34578 h_step_37754 hp aux_sym_9445) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (h_step_37754, aux_sym_9445, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (h_step_37754, aux_sym_9445, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have aux_sym_398 : ∀ᶠ q in 𝓝[S] (h_step_37754, aux_sym_9445, s, r), (∀ i j, ‖h_step_23618 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖aux_sym_403 q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs aux_sym_4233).and (hball cr vr)))
    · have t₁ : Tendsto h_step_23618 (𝓝[S] (h_step_37754, aux_sym_9445, s, r)) (𝓝 τ) := h_step_9938 ▸ aux_sym_8299.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp aux_sym_7755) (by rw [aux_sym_6534])
  rw [eventually_nhdsWithin_iff] at aux_sym_398
  filter_upwards [aux_sym_398] with q hq h_step_32101
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq h_step_32101
  have hsq := aux_lem_29930 g γ q.1 hγ h_step_32101
  have h_step_31389 : h_step_23618 q = matrixComplexDef_3 γ q.1 := by rw [hfτ]
  refine ⟨h_step_23618 q, aux_sym_403 q, fs q, fr q, h_step_31389 ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 h_step_32101 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [aux_sym_534, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, aux_sym_5297,
      matrixComplexDef_138]
    rw [h_step_31389, hc, aux_sym_6822]
    field_simp [h_step_34578 q.1 h_step_32101 0]
  · have hc := (hθ q.1 h_step_32101 q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = aux_sym_403 q + (M : ℂ) • aux_sym_8733 (h_step_23618 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← h_step_31389, complex_of_matrix_lem_40 aux_sym_7333 (h_step_31389 ▸ hsq.2).1] at hc
    simp only [aux_sym_534, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * aux_sym_3667 M (h_step_23618 q) (aux_sym_403 q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (matrixComplexExpDef_25 M a (h_step_23618 q) (aux_sym_403 q) * aux_sym_3667 M (h_step_23618 q) (aux_sym_403 q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * aux_sym_3667 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * aux_sym_3667 M q.1 q.2.1 c := by
          field_simp [h_step_34578 q.1 h_step_32101 q.2.1]

end aux_sym_5167.aux_sym_6953

