import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Foundations.TensorSpectrum.WittJetPolynomialsMvpolyPolyNe
import Proofs.WittSubspace.WittSubspaceNs738PolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs738WittEq70

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem polynomial_rings_le_lem_632 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : wittSubspaceDef_564 T l ≤ wittSubspaceDef_564 T' l := by
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem polynomial_rings_le_lem_964 {dep : ι → ℕ} {y : ArtinGaloisNs1088 p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : submoduleDef_36 dep K y ω θ ≤ submoduleDef_36 dep K y ω' θ :=
  fun _ hQ => supp_iff_lem_16.2 fun a ha => (supp_iff_lem_16.1 hQ a ha).trans_le (sum_le_lem_1482 h a)

end Index

theorem mvpoly_poly_eq_lem_744 : PrimeStruct82 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [witt_subspace_eq_of_witt_lem_68 fun l hl => witt_eq_lem_16 (h l ?_)]
  · exact polynomial_rings_le_lem_964 (polynomial_rings_le_lem_632 hT)
  · by_contra h'
    exact hl (by simp [wittSubspaceDef_564, h'])

section Span
open WittJetPolynomials
open scoped Polynomial

private theorem submodule_sum_iff_lem_4 (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : HasHasseSchmidtDerivationKernel w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : PolynomialRingsNs1934 w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialRingsNs1934 w (Arithmetic2.ConstantTuple.absDef_420 l M) H ∧
      ∀ τ, CoreArithmeticNs1322 rk τ → ConvexMeasureNs1104 T τ → PolynomialRingsNs1090 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show PolynomialRingsNs1934 w 0 1 by simpa using PolynomialRingsNs1934.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, h_step_hyp_10776, h_eq_hyp_6392, h_mem_hyp_4184, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_eq_hyp_6392, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using h_eq_hyp_6392)
    have hN₁ := hN.polynomial_rings_eq_lem_88 hP hd
    have hl₁ := supp_mem_of_mvpoly_poly_lem_2 hl hP hd
    obtain ⟨Q, hPQ, h_le_hyp_4876, hQl, hQ⟩ := coreArithmeticDef_1870 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_step_hyp_27298, h_mem_hyp_1210, hs'', h_step_hyp_24486, h_step_hyp_34356⟩ :=
      elim hT.prop_fld_66 hT.tensor_liouville_lt_lem_4 hP₁ hPQ hl₁ hQl hN₁ h_le_hyp_4876 (by omega) hM'
    obtain ⟨H', h_lt_hyp_1960, h_step_hyp_23140, h_step_hyp_53608⟩ := ih _ R N' s' hR h_step_hyp_27298 h_mem_hyp_1210 hs'' h_step_hyp_24486
    refine ⟨H * H', mul_ne_zero hH h_lt_hyp_1960, h_step_hyp_10776.mul h_step_hyp_23140, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_mem_hyp_4184
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_eq_hyp_6392, map_mul] at h
      have h₁ := h.polynomial_rings_eq_lem_18 hU
      rw [h_step_hyp_53608 τ ht hc (h_step_hyp_34356 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end Span

private theorem matrix_linear_eq_zero_of_card_lem_4 (d n M p : ℕ) [Fact p.Prime] (hp : Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n M) →
      Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) : Q = 0 := by
  by_contra h_ne_zero_hyp_604
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_supp_mem_hyp_60 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_step_hyp_10776, h_step_hyp_4864⟩ := submodule_sum_iff_lem_4 (n * d) M (WittJetPolynomials.witt_subspace_prop_lem_334 (p := p) (n := d)
    (k := K)) (rename WittSubspaceNs738.polynomial_rings_eq_lem_1228 Q) _ _
    (fun h => h_ne_zero_hyp_604 (rename_injective WittSubspaceNs738.polynomial_rings_eq_lem_1228 WittSubspaceNs738.inj_eq_lem_240 (by simpa using h)))
    (WittSubspaceNs738.supp_abs_lt_lem Q) (WittSubspaceNs738.witt_subspace_prop_of_mvpoly_poly_lem_176 hQ) (Nat.succ_pos _) h_supp_mem_hyp_60
  obtain ⟨H₀, rfl, IsPolyCoeffNatDegLePred6⟩ := WittJetPolynomials.PolynomialRingsNs1666.witt_subspace_eq_lem_3194 hp h_step_hyp_10776
  refine hH ?_
  rw [WittSubspaceNs738.matrix_linear_eq_zero_of_card_lem_4 hp IsPolyCoeffNatDegLePred6 fun ω h => ?_, map_zero]
  have h2 := h_step_hyp_4864 (WittJetPolynomials.trans (wittDef_82 p K ω)) (WittJetPolynomials.witt_subspace_eq_of_witt_lem_70 _) (WittJetPolynomials.poly_eq_of_witt_lem _) (by
    rw [WittSubspaceNs738.witt_subspace_eq_lem_216]
    exact WittSubspaceNs738.witt_subspace_prop_lem_764 hθ (hω ω h))
  rw [WittJetPolynomials.witt_subspace_eq_of_witt_mvpoly_lem_34, WittJetPolynomials.ev, aeval_rename] at h2
  simpa [Function.comp_def, witt_coeff_eq_lem_84, aeval_eq_eval] using h2

theorem core_arithmetic_eq_lem_16012 : WittSubspaceNs738 := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I hI => ?_
  have IsPolyCoeffNatDegLePred6 : D p K I Q ∈ IsSubmoduleAbsLePred p dep K 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n M) :
      D p K I Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ := supp_iff_lem_16.2 fun a ha => by
    have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
    have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a :=
      sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith
  have h0 := matrix_linear_eq_zero_of_card_lem_4 d n M p hp K _ θ _ hθ hN (WittSubspaceNs738.witt_subspace_mem_of_tot_deg_lem_2 hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6)
    fun ω h => WittSubspaceNs738.witt_subspace_mem_lem_210 hn ω (hind ω h)
  rw [← WittSubspaceNs738.witt_subspace_eq_lem_308 hn z, h0, map_zero]

end ExplicitBounds.CoreArithmeticNs200
