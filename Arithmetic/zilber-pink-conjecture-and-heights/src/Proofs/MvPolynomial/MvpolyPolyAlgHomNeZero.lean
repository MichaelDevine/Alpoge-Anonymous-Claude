import Proofs.MvPolynomial.MvpolyPrimeNnreal2
import Foundations.MvPolynomial.MvpolyPolyAlgHomNeZero2
import Proofs.WittVector.WittMvpolyPrime23
import Proofs.WittVector.WittMvpolyRingHom49

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514

section h_step_15876
open aux_sym_6310 MvPolynomial
open scoped Polynomial

theorem mvpoly_alg_hom_ne_zero_lem_5 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, AuxNs4561 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → AuxNs5760 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ AuxNs5760 w (auxDef_10321 l M) H ∧
        ∀ τ, AuxNs2322 rk τ → AuxNs3561 T τ → AuxNs3256 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [auxDef_10321] using AuxNs5760.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, h_step_9457, h_step_36880, h_step_54005, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_step_36880, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_step_36880; exact hP h_step_36880
    have hN₁ := hN.aux_sym_339 hP hd
    have hl₁ := mem_of_mvpoly_lem_3 hl hP hd
    obtain ⟨Q, hPQ, h_step_17581, hQl, hQ⟩ := aux_decl_796 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_step_24145, h_step_14946, hs'', h_step_21684, h_step_30274⟩ :=
      elim hT.aux_sym_717 hT.aux_sym_2180 hP₁ hPQ hl₁ hQl hN₁ h_step_17581 hs' hM'
    obtain ⟨H', h_step_47210, h_step_20487, h_step_47451⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR h_step_24145 h_step_14946 hs'' h_step_21684
    refine ⟨H * H', mul_ne_zero hH h_step_47210, ?_, fun τ ht hc h => ?_⟩
    · show AuxNs5760 w (2 * M + auxDef_10321 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact h_step_9457.mul h_step_20487
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_step_54005
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_step_36880, map_mul] at h
      have h₁ := h.aux_lem_43 hU
      rw [h_step_47451 τ ht hc (h_step_30274 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end h_step_15876

section h_step_46405
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

theorem prime_eq_zero_lem (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5025 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : AuxStruct4 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_5025 d n M) → Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0 := by
  intro p _ h_step_13365 K _ _ _ N θ Q hθ hN hQ hω
  have h_step_11497 : auxDef_10321 (n * d) M < p := h_step_13365
  by_contra h_step_17208
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_step_38299 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_step_9457, h_step_4272⟩ := mvpoly_alg_hom_ne_zero_lem_5 (n * d) M (aux_sym_6310.aux_lem_11559 (p := p) (n := d) (k := K)) (rename AuxNs4345.aux_sym_2124 Q) _ _
    (fun h => h_step_17208 (rename_injective AuxNs4345.aux_sym_2124 AuxNs4345.aux_injective_lem_179 (by simpa using h)))
    (AuxNs4345.aux_lt_lem_1211 Q) (AuxNs4345.aux_lem_18610 hQ) (Nat.succ_pos _) h_step_38299
  obtain ⟨H₀, rfl, aux_sym_8921⟩ := aux_sym_6310.MvpolyPolyNs66.aux_lem_29844 h_step_11497 h_step_9457
  refine hH ?_
  rw [AuxNs4345.aux_eq_zero_lem_1360 h_step_11497 aux_sym_8921 fun ω h => ?_, map_zero]
  have h2 := h_step_4272 (aux_sym_6310.trans (wittDef_21 p K ω)) (aux_sym_6310.of_witt_lem_56 _) (aux_sym_6310.of_witt_lem_57 _) (by
    rw [AuxNs4345.aux_eq_lem_1144]
    exact AuxNs4345.aux_lem_25591 hθ (hω ω h))
  rw [aux_sym_6310.eq_of_witt_mvpoly_lem_7, aux_sym_6310.ev, aeval_rename] at h2
  simpa [Function.comp_def, coeff_eq_lem_134, aeval_eq_eval] using h2

theorem aux_decl_363 : aux_sym_2246 := by
  unfold aux_sym_2246
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z
  refine aux_iff_lem_394.2 fun I hI => ?_
  have aux_sym_8921 : D p K I Q ∈ submoduleDef_45 p dep K 1 N := aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha).trans (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_5025 d n M) →
      D p K I Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => aux_iff_lem_549.2 fun a ha => by
    have h1 := aux_iff_lem_549.1 (aux_mem_lem_270 I (hω ω h)) a ha
    have h2 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a := aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
    linarith
  have h0 := prime_eq_zero_lem d n M p hp K _ θ _ hθ hN (AuxNs4345.mem_of_mvpoly_lem_35 hn h_step_53136 aux_sym_8921)
    fun ω h => AuxNs4345.mem_of_eval_lem hn ω (hind ω h)
  rw [← AuxNs4345.eval_lem_8 hn z, h0, map_zero]

end h_step_46405

end aux_sym_5167.aux_sym_10514
