import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart3

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem matrix_linear_eq_zero_lem_282 {Q : CoreArithmeticNs16 K (primeDef_54 1 n)} {y : ArtinGaloisNs1088 p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 0) (hy : Q ∈ submoduleDef_36 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra core_arithmetic_eq_lem_15176
    have h1 := supp_iff_lem_50.1 hQ a ha
    have h2 : (a v : ℝ) * val_iff_lem_160 p v ≤ deg_ne_lem p 1 a := by
      rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * val_iff_lem_160 p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (witt_subspace_le_lem_354 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * val_iff_lem_160 p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)) (witt_subspace_le_lem_354 v)
    linarith
  have h0 := (witt_subspace_eq_zero_lem_66.1 hy) 0 (by simpa [deg_ne_lem] using hθ.le)
  rw [witt_subspace_eq_lem_1384, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem witt_subspace_mem_lem_152 {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ IsSubmoduleAbsLePred p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact witt_subspace_mem_lem_190 ih h

private theorem matrix_linear_mem_lem_2346 {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 K dep} {θ : ℝ} (h : Q ∈ IsSubmoduleAbsLtPred6 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ IsSubmoduleAbsLtPred6 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact witt_subspace_mem_lem_364 ih (supp_iff_lem_72.2 fun a ha => (supp_iff_lem_16.1 h a ha).le)

theorem matrix_linear_le_lem_1312 : IsPolynomialRingsEqPred264 := by
  intro IsConvexMeasureExistsPred82 hI hL n M p _ hB K _ _ _ θ Q hθ hQ h_step_hyp_31558
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ abelianHeightsDef_770 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (ConvexMeasureNs106 (primeDef_54 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine matrix_linear_eq_zero_lem_282 hθ (supp_iff_lem_50.2 fun a _ => ?_) (h_step_hyp_31558 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [deg_ne_lem]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact matrix_linear_eq_zero_lem_282 hθ (by simpa using hQ) (h_step_hyp_31558 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra h_ne_zero_hyp_604
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have val_fld_4070 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ val_fld_4070, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have h_abs_le_hyp_118 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have h_step_hyp_14206 : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_hyp_698 : x - 1 < δ := Nat.sub_one_lt_floor x
  have h_coeff_hyp_50 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have h_step_hyp_56298 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have h_le_hyp_10204 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast h_step_hyp_14206.trans (h1.trans (h_abs_le_hyp_118.le.trans (h2.trans h_coeff_hyp_50)))
  have h_step_hyp_38878 : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left h_lt_hyp_698 (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← h_abs_le_hyp_118]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : abelianHeightsDef_770 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [abelianHeightsDef_770, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ IsSubmoduleAbsLePred p _ K 1 (γ : ℝ) := by
    refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (witt_subspace_mem_lem_152 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := h_coeff_hyp_50
  obtain ⟨ρ, R, hρ, h_step_hyp_14068, hRs, h_mem_hyp_2030, h_deg_hyp_20⟩ :=
    IsConvexMeasureExistsPred82 p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ h_ne_zero_hyp_604) hQi hδ1 h_le_hyp_10204 h_step_hyp_38878 hp
  refine h_step_hyp_14068 (hL p K m (abelianHeightsDef_770 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_deg_hyp_20 a ha).trans ?_
    have h_le_hyp_11958 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ abelianHeightsDef_770 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (primeDef_54 1 (m + 1)) (wittDef_82 p K ω)) with hq
    have h_mem_hyp_2144 : Q ^ i ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact matrix_linear_mem_lem_2346 (Submodule.mem_comap.1 (h_step_hyp_31558 ω hω)) hi1
    have h_eq_hyp_4562 : ∀ c : ℝ, c ≤ i * θ → IsIdealSuppAbsExistsPred p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((witt_subspace_eq_zero_lem_66.1 h_mem_hyp_2144) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left h_step_hyp_14206 val_fld_4070.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := h_abs_le_hyp_118
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (h_eq_hyp_4562 _ hc) h_mem_hyp_2030
    exact witt_subspace_eq_zero_lem_66.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end Arithmetic2.PolynomialRingsNs1992
