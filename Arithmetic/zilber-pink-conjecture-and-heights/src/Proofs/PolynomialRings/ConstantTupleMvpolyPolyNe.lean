import Proofs.PolynomialRings.ConstantTupleArtinGaloisNs674
import Foundations.TensorSpectrum.WittJetPolynomialsMvpolyPolyNePart2
import Proofs.WittSubspace.WittSubspaceNs738PolynomialRingsEqPart2
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple

section h_step_hyp_17978
open WittJetPolynomials MvPolynomial
open scoped Polynomial

theorem mvpoly_poly_ne_zero_lem_108 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, HasHasseSchmidtDerivationKernel w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolynomialRingsNs1934 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialRingsNs1934 w (absDef_420 l M) H ∧
        ∀ τ, CoreArithmeticNs1322 rk τ → ConvexMeasureNs1104 T τ → PolynomialRingsNs1090 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [absDef_420] using PolynomialRingsNs1934.C (w := w) 0 (1 : k)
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
    obtain ⟨H, U, P₁, r, hH, h_step_hyp_10776, h_eq_hyp_6392, h_mem_hyp_4184, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_eq_hyp_6392, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_eq_hyp_6392; exact hP h_eq_hyp_6392
    have hN₁ := hN.polynomial_rings_eq_lem_88 hP hd
    have hl₁ := supp_mem_of_mvpoly_poly_lem_2 hl hP hd
    obtain ⟨Q, hPQ, h_le_hyp_4876, hQl, hQ⟩ := coreArithmeticDef_1870 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_step_hyp_27298, h_mem_hyp_1210, hs'', h_step_hyp_24486, h_step_hyp_34356⟩ :=
      elim hT.prop_fld_66 hT.tensor_liouville_lt_lem_4 hP₁ hPQ hl₁ hQl hN₁ h_le_hyp_4876 hs' hM'
    obtain ⟨H', h_lt_hyp_1960, h_step_hyp_23140, h_step_hyp_53608⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR h_step_hyp_27298 h_mem_hyp_1210 hs'' h_step_hyp_24486
    refine ⟨H * H', mul_ne_zero hH h_lt_hyp_1960, ?_, fun τ ht hc h => ?_⟩
    · show PolynomialRingsNs1934 w (2 * M + absDef_420 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact h_step_hyp_10776.mul h_step_hyp_23140
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_mem_hyp_4184
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_eq_hyp_6392, map_mul] at h
      have h₁ := h.polynomial_rings_eq_lem_18 hU
      rw [h_step_hyp_53608 τ ht hc (h_step_hyp_34356 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end h_step_hyp_17978

section h_step_hyp_52426
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

theorem prime_eq_zero_lem_36 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], mvpolyPolyDef_666 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ mvpolyPolyDef_666 d n M) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0 := by
  intro p _ h_step_hyp_15138 K _ _ _ N θ Q hθ hN hQ hω
  have h_step_hyp_13040 : absDef_420 (n * d) M < p := h_step_hyp_15138
  by_contra h_ne_zero_hyp_604
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_supp_mem_hyp_60 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_step_hyp_10776, h_step_hyp_4864⟩ := mvpoly_poly_ne_zero_lem_108 (n * d) M (WittJetPolynomials.witt_subspace_prop_lem_334 (p := p) (n := d) (k := K)) (rename WittSubspaceNs738.polynomial_rings_eq_lem_1228 Q) _ _
    (fun h => h_ne_zero_hyp_604 (rename_injective WittSubspaceNs738.polynomial_rings_eq_lem_1228 WittSubspaceNs738.inj_eq_lem_240 (by simpa using h)))
    (WittSubspaceNs738.supp_abs_lt_lem Q) (WittSubspaceNs738.witt_subspace_prop_of_mvpoly_poly_lem_176 hQ) (Nat.succ_pos _) h_supp_mem_hyp_60
  obtain ⟨H₀, rfl, IsPolyCoeffNatDegLePred6⟩ := WittJetPolynomials.PolynomialRingsNs1666.witt_subspace_eq_lem_3194 h_step_hyp_13040 h_step_hyp_10776
  refine hH ?_
  rw [WittSubspaceNs738.matrix_linear_eq_zero_of_card_lem_4 h_step_hyp_13040 IsPolyCoeffNatDegLePred6 fun ω h => ?_, map_zero]
  have h2 := h_step_hyp_4864 (WittJetPolynomials.trans (wittDef_82 p K ω)) (WittJetPolynomials.witt_subspace_eq_of_witt_lem_70 _) (WittJetPolynomials.poly_eq_of_witt_lem _) (by
    rw [WittSubspaceNs738.witt_subspace_eq_lem_216]
    exact WittSubspaceNs738.witt_subspace_prop_lem_764 hθ (hω ω h))
  rw [WittJetPolynomials.witt_subspace_eq_of_witt_mvpoly_lem_34, WittJetPolynomials.ev, aeval_rename] at h2
  simpa [Function.comp_def, witt_coeff_eq_lem_84, aeval_eq_eval] using h2

theorem IsCoreArithmeticLePred4 : ArtinGaloisNs674 := by
  unfold ArtinGaloisNs674
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I hI => ?_
  have IsPolyCoeffNatDegLePred6 : D p K I Q ∈ IsSubmoduleAbsLePred p dep K 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ mvpolyPolyDef_666 d n M) →
      D p K I Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => supp_iff_lem_16.2 fun a ha => by
    have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
    have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a := sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith
  have h0 := prime_eq_zero_lem_36 d n M p hp K _ θ _ hθ hN (WittSubspaceNs738.witt_subspace_mem_of_tot_deg_lem_2 hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6)
    fun ω h => WittSubspaceNs738.witt_subspace_mem_lem_210 hn ω (hind ω h)
  rw [← WittSubspaceNs738.witt_subspace_eq_lem_308 hn z, h0, map_zero]

end h_step_hyp_52426

end Arithmetic2.ConstantTuple
