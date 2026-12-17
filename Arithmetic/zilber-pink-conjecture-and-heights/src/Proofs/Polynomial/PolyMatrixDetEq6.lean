import Proofs.Matrix.MatrixSubmoduleRingHom4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem complex_eq_of_matrix_lem_8 {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • aux_sym_9701 A)ᵀ * aux_sym_9701 Ω * ((D : ℂ)⁻¹ • aux_sym_9701 A) = aux_sym_9701 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← eq_of_matrix_lem_410, ← map_mul, ← map_mul, hA, complex_eq_of_matrix_lem_94,
    smul_smul, smul_smul]
  convert one_smul ℂ (aux_sym_9701 Ω); push_cast; field_simp
theorem aux_lem_970 (h : AuxNs781 Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * aux_sym_9701 Ω * a = aux_sym_9701 Ω) :
    (-(aux_sym_9701 Ω * aᵀ * aux_sym_9701 Ω)) * a = 1 ∧ a * (-(aux_sym_9701 Ω * aᵀ * aux_sym_9701 Ω)) = 1 := by
  have : (-(aux_sym_9701 Ω * aᵀ * aux_sym_9701 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (aux_sym_9701 Ω), mul_assoc (aux_sym_9701 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem aux_lem_16628 {A B : Matrix ι ι ℤ} (h : aux_sym_9701 A = aux_sym_9701 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem aux_sym_110 {χ₁ χ₂ h_step_24045 h_step_33022 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_step_24015 : Matrix ι ι ℝ} {h_step_39495 h_step_52831 h_step_2049 h_step_3305 : (ι → ℂ) → ℂ}
    {u₁ aux_sym_2424 : ℕ → Matrix ι ι ℤ} (D₁ : aux_sym_2482 Ω χ₁ J₁ h_step_39495) (D₂ : aux_sym_2482 Ω χ₂ J₂ h_step_52831) (D₁' : aux_sym_2482 Ω h_step_24045 J₁' h_step_2049)
    (D₂' : aux_sym_2482 Ω h_step_33022 h_step_24015 h_step_3305) (h₁ : AuxNs4148 Ω σ h_step_39495 h_step_2049 u₁) (h₂ : AuxNs4148 Ω σ h_step_52831 h_step_3305 aux_sym_2424)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (aux_sym_5952 : aux_sym_1372 A * J₁ = J₂ * aux_sym_1372 A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → aux_sym_2711 N (aux_sym_2424 N * A) (B * u₁ N)) ∧
      aux_sym_1372 B * J₁' = h_step_24015 * aux_sym_1372 B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_eq_of_matrix_lem_8 hD hA
  set a := (D : ℂ)⁻¹ • aux_sym_9701 A with aux_sym_5150
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_lem_970 hF ha
  have h_step_54974 : -(aux_sym_9701 Ω * aᵀ * aux_sym_9701 Ω) = (D : ℂ)⁻¹ • aux_sym_9701 A' := by
    simp [aux_sym_5150, hA', eq_of_matrix_lem_410]
  rw [h_step_54974] at aux_sym_7635 aux_sym_4725
  have h_step_41257 : A * A' = ((D : ℤ) ^ 2) • 1 := aux_lem_16628 (by
    rw [map_mul, complex_eq_of_matrix_lem_94, map_one, ← aux_sym_4725, aux_sym_5150, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • aux_sym_9701 A' with h_step_47459
  have ha' : a'ᵀ * aux_sym_9701 Ω * a' = aux_sym_9701 Ω := by
    calc a'ᵀ * aux_sym_9701 Ω * a' = (a * a')ᵀ * aux_sym_9701 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [aux_sym_4725]; simp
  have h_step_6214 : a * aux_sym_267 J₁ = aux_sym_267 J₂ * a := by
    rw [aux_sym_5150, smul_mul_assoc, mul_smul_comm, ← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_5952]
  have h_step_25875 : a' * aux_sym_267 J₂ = aux_sym_267 J₁ * a' := by
    rw [← mul_one (a' * _), ← aux_sym_4725, ← mul_assoc, mul_assoc a', ← h_step_6214, ← mul_assoc, aux_sym_7635, one_mul]
  have hp := D₂.proj (mem_of_matrix_complex_lem_15 ha' h_step_25875 D₁.aux_sym_5811) (fun h => D₁.ne (funext fun y => by
      simpa [aux_sym_7635] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ aux_sym_7755 (((2 * D : ℕ) : ℤ) • m) = aux_sym_7755 (A' *ᵥ m + A' *ᵥ m) := by
      rw [complex_eq_lem_731, h_step_47459, mulVec_smul, smul_mulVec, smul_smul, eq_of_matrix_lem_315, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [eq_of_matrix_complex_lem_94 ha', this, D₁.law, D₁.aux_eq_lem_14586, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := aux_lem_26003 (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : aux_sym_3382 (a' *ᵥ x) := by rw [h_step_47459, smul_mulVec]; exact (hx.mul _).aux_decl_448 hD
    convert h₁.of_complex_lem_879 D₁' hq using 2
    rw [eq_of_matrix_complex_lem_94 ha', mulVec_mulVec, aux_sym_7635, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.aux_decl_130 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.aux_decl_130 D₂'
  obtain ⟨κ, hκ, aux_sym_6589⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => aux_sym_2424 N * A * w₁ N
  have aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (b N) (b N') := fun N N' h h' => aux_iff_lem_1224.2 (by
    simp only [b, map_mul, aux_iff_lem_1224.1 (h₂.aux_sym_6375 N N' h h'), aux_iff_lem_1224.1 (m₁.aux_sym_6375 N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ aux_sym_1357 ι →
      κ * h_step_3305 (aux_sym_9701 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 aux_sym_10146 t ht => by
    have h_step_21322 : (N : ℂ) • (D : ℂ) • t ∈ aux_sym_1357 ι := by rw [smul_comm]; exact complex_mem_lem_73 D ht
    have e1 := (hrel N N' c1 c2 aux_sym_10146 _ (mem_of_matrix_complex_lem_14 (w₁ N') h_step_21322)).1
    obtain ⟨v, hv', e⟩ := (aux_iff_lem_1224.2 (by simpa using (hw₁ N' c2).2) : aux_sym_2711 N' (u₁ N' * w₁ N') 1).complex_eq_of_matrix_lem_55 aux_sym_10146 h_step_21322
    rw [mulVec_mulVec _ (aux_sym_9701 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 aux_sym_10146 _ h_step_21322).2 v hv'] at e1
    have e2 := aux_sym_6589 N N' c2 aux_sym_10146 _ (mem_of_matrix_complex_lem_14 A (mem_of_matrix_complex_lem_14 (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, aux_sym_5150, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have h_step_32086 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.aux_decl_22 aux_sym_6375 (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (aux_sym_5266 (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.norm_eq_of_complex_lem_34 (aux_sym_3382.mul ⟨N, hN, ht⟩ _).aux_sym_74 (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.aux_decl_448 hD).aux_decl_448 hD
      refine ⟨_, aux_sym_3382.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : aux_sym_2711 n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := aux_iff_lem_1224.2 (by
        rw [map_mul, ← aux_iff_lem_1224.1 (aux_sym_6375 n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (aux_sym_7793 n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (aux_sym_7793 n A), ← map_mul _ A, h_step_41257, aux_eq_lem_2107,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, aux_sym_6589, e⟩ := this.aux_sym_317 (e := 1) (N := n) (by simp) hz
      rw [complex_eq_of_matrix_lem_94, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert aux_sym_6589 using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → aux_sym_2711 N (aux_sym_2424 N * A) (B * u₁ N) := fun N hN => aux_iff_lem_1224.2 (by
    rw [map_mul _ B, aux_iff_lem_1224.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := aux_lem_30131 fun N hN => aux_iff_lem_1224.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := zmod_eq_lem_229 hN (e₁.symm.trans e₂)
    rw [aux_iff_lem_1224, map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107] at c₁ c₂
    have c₃ := congrArg (aux_sym_7793 N) hA
    rw [map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107] at c₃ ⊢
    rw [aux_iff_lem_1224.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize aux_sym_7793 N (u₁ N) = U at *
    generalize aux_sym_7793 N (aux_sym_2424 N) = V at *
    generalize aux_sym_7793 N (w₁ N) = W at *
    generalize aux_sym_7793 N A = X at *
    generalize aux_sym_7793 N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := complex_eq_of_matrix_lem_8 hD hBs
  set β := (D : ℂ)⁻¹ • aux_sym_9701 B with h_step_38061
  have aux_sym_3246 : ∀ y, κ * h_step_3305 (β *ᵥ y) = G y := by
    refine aux_sym_10343.aux_lem_537 ((complex_lem_36 κ).mul (by simpa using D₂'.aux_sym_5811.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.aux_decl_448 hD
    have ht' := aux_sym_5266 (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, aux_sym_6589, e⟩ := (hB _ c).complex_eq_of_matrix_lem_55 dvd_rfl ht'
    rw [h_step_38061, smul_mulVec, ← mulVec_smul, e, D₂'.aux_sym_5201 (mem_of_matrix_complex_lem_14 _ ht') aux_sym_6589,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have h_step_6597 : ∀ p q, aux_sym_165 Ω (aux_sym_9701 B *ᵥ (aux_sym_267 J₁' *ᵥ p + I • p)) (aux_sym_267 h_step_24015 *ᵥ q + I • q) = 0 := fun p q => by
    refine aux_sym_105 hF D₂'.ne (fun c y => ?_) (D₂'.aux_sym_5811.2 _ (eq_of_complex_lem_667 D₂'.sq q))
    set v := (c * D) • (aux_sym_267 J₁' *ᵥ p + I • p) with h_step_35170
    have e1 : c • aux_sym_9701 B *ᵥ (aux_sym_267 J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [h_step_38061, h_step_35170, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(aux_sym_9701 Ω * βᵀ * aux_sym_9701 Ω) *ᵥ y, by rw [mulVec_mulVec, (aux_lem_970 hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [h_step_35170, mulVec_smul, eq_of_complex_lem_667 D₁'.sq, smul_comm]) z
    rw [← aux_sym_3246, ← aux_sym_3246, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, eq_of_matrix_complex_lem_173, hβ]; rfl
  have h_step_54887 : aux_sym_1372 Ω * aux_sym_1372 Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (aux_sym_1372 B * J₁')ᵀ * aux_sym_1372 Ω + (aux_sym_1372 B)ᵀ * (aux_sym_1372 Ω * h_step_24015) = 0 := by
    ext i j
    have := congrArg im (h_step_6597 (aux_decl_24 (Pi.single i 1)) (aux_decl_24 (Pi.single j 1)))
    rw [← aux_eq_lem_13068 B, mulVec_add, mulVec_smul] at this
    simp only [eq_of_matrix_lem_619, aux_eq_lem_9143, aux_eq_lem_13934, aux_eq_lem_3684, aux_eq_lem_3091, aux_sym_165, ← aux_eq_lem_13068 Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, aux_decl_24, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * aux_sym_1372 Ω) h3
  simp only [mul_assoc, h_step_54887, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 h_step_30764 : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem eq_of_matrix_lem_318 (n : ℤ) (X : Matrix ι ι ℤ) : aux_sym_1372 (n • X) = (n : ℝ) • aux_sym_1372 X := by
  ext i j; rw [eq_of_matrix_lem_579, Matrix.smul_apply, Matrix.smul_apply, eq_of_matrix_lem_579]; simp
theorem of_matrix_det_lem_10 {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (aux_sym_1372 S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, aux_sym_1372, ← RingHom.map_det]; simpa using h
theorem matrix_ne_zero_lem_9 (D₁ : aux_sym_2482 Ω χ J Θ) (D₁' : aux_sym_2482 Ω χ' J' aux_sym_2771) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (aux_sym_5952 : aux_sym_1372 t * J = J * aux_sym_1372 t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → aux_sym_2711 N (u N * (Δ • t)) (T * u N)) ∧ aux_sym_1372 T * J' = J' * aux_sym_1372 T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have h_step_43385 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have aux_sym_6792 : aux_sym_1372 P * J = J * aux_sym_1372 P := by simp only [hP, map_add, eq_of_matrix_lem_318, map_one, add_mul, mul_add, aux_sym_5952]; simp
  have aux_sym_5078 : aux_sym_1372 Q * J = J * aux_sym_1372 Q := by simp only [hQ, map_sub, eq_of_matrix_lem_318, map_one, sub_mul, mul_sub, aux_sym_5952]; simp
  obtain ⟨B, -, hB, h_step_29197⟩ := aux_sym_110 D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((of_matrix_det_lem_10 hδ).mul_right_cancel (by
      rw [mul_assoc, ← aux_sym_5078, ← mul_assoc, mul_assoc J, ← map_mul, h_step_43385, eq_of_matrix_lem_318, smul_mul_assoc, mul_smul_comm, aux_sym_6792]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (aux_sym_7793 N (u N) * ((c : ZMod N) • 1 + aux_sym_7793 N t)) =
      aux_sym_7793 N B * aux_sym_7793 N (u N) * ((c : ZMod N) • 1 - aux_sym_7793 N t) := fun N hN => by
    have e1 := congrArg (aux_sym_7793 N) h_step_43385
    have e2 := aux_iff_lem_1224.1 (hB N hN)
    simp only [map_mul, aux_eq_lem_2107, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have h_step_34500 : ∀ N, aux_sym_7793 N S = ((D : ℤ) : ZMod N) • 1 + aux_sym_7793 N B := fun N => by rw [hS, map_add, aux_eq_lem_2107, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.aux_decl_130 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := aux_eq_zero_lem_106 fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : aux_sym_7793 N S * (aux_sym_7793 N (u N) * ((c : ZMod N) • 1 - aux_sym_7793 N t)) = ((2 * c * D : ℤ) : ZMod N) • aux_sym_7793 N (u N) := by
        rw [h_step_34500, add_mul, ← mul_assoc (aux_sym_7793 N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * aux_sym_7793 N (w N)).det) e1
      have aux_sym_7858 : (aux_sym_7793 N S).det = 0 := by rw [aux_sym_7793, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, aux_sym_7858, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => aux_iff_lem_1224.2 ?_, (of_matrix_det_lem_10 hΔ).mul_left_cancel ?_⟩
  · have e1 : aux_sym_7793 N S * (aux_sym_7793 N (u N) * aux_sym_7793 N t) = aux_sym_7793 N (c • (B - (D : ℤ) • 1)) * aux_sym_7793 N (u N) := by
      have := hE N hN
      simp only [h_step_34500, aux_eq_lem_2107, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, aux_eq_lem_2107,
      aux_eq_lem_2107, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : aux_sym_1372 S * J' = J' * aux_sym_1372 S := by simp only [hS, map_add, eq_of_matrix_lem_318, map_one, add_mul, mul_add, h_step_29197]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, eq_of_matrix_lem_318, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      h_step_29197]
theorem AuxNs4148.aux_decl_100 (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) : AuxNs4148 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => aux_sym_2771 (y ∘ .inl) * aux_sym_2771 (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, aux_sym_6589⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.aux_sym_6375 N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (aux_sym_9701 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = aux_sym_9701 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, eq_of_matrix_lem_860]
    have e2 : (aux_sym_9701 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = aux_sym_9701 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, eq_of_matrix_lem_860]
    rw [map_mul, e1, e2, aux_sym_6589 N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      aux_sym_6589 N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem matrix_ne_zero_lem_6 (D₁ : aux_sym_2482 Ω χ J Θ) (D₁' : aux_sym_2482 Ω χ' J' aux_sym_2771) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) {φ : Matrix ι ι ℤ}
    (aux_sym_5952 : aux_sym_1372 φ * J = J * aux_sym_1372 φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → aux_sym_2711 N (u N * (Δ • φ)) (T * u N)) ∧ aux_sym_1372 T * J' = J' * aux_sym_1372 T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, aux_sym_1372 (fromBlocks a b c d) = fromBlocks (aux_sym_1372 a) (aux_sym_1372 b) (aux_sym_1372 c) (aux_sym_1372 d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have h_step_54887 : aux_sym_1372 Ω * aux_sym_1372 Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * aux_sym_1372 Ω = -(aux_sym_1372 Ω * Jᵀ) := by
    have := congrArg (fun X => aux_sym_1372 Ω * X * aux_sym_1372 Ω) a1
    simp only [← mul_assoc, h_step_54887, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (aux_sym_1372 Ω), h_step_54887] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := matrix_ne_zero_lem_9 D₁.aux_decl_100 D₁'.aux_decl_100 h.aux_decl_100 (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have aux_sym_8407 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.aux_sym_3752, mul_assoc, D₁.form.sq]
      have aux_sym_6691 : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, aux_sym_8407, aux_sym_6691, fromBlocks_zero]) (by
      have aux_sym_8407 : aux_sym_1372 (Ω * φᵀ * Ω) * J = J * aux_sym_1372 (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, eq_of_matrix_lem_570, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (aux_sym_1372 Ω), mul_assoc (aux_sym_1372 Ω) Jᵀ, ← transpose_mul, ← transpose_mul, aux_sym_5952]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, aux_sym_8407, aux_sym_5952])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem AuxNs4148.trans {σ' : ℂ ≃+* ℂ} (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (h' : AuxNs4148 Ω σ' aux_sym_2771 h_step_30764 u') :
    AuxNs4148 Ω (σ.trans σ') Θ h_step_30764 fun N => u' N * u N := by
  obtain ⟨κ, hκ, aux_sym_6589⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => aux_iff_lem_1224.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, aux_iff_lem_1224.1 (h.aux_sym_6375 N N' a b), aux_iff_lem_1224.1 (h'.aux_sym_6375 N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, eq_of_ring_hom_complex_lem_13 a', Int.cast_mul, mul_div_assoc]
    · simp only [aux_iff_lem_1224, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (aux_sym_7793 N Ω), ← mul_assoc (aux_sym_7793 N (u' N))ᵀ, ← mul_assoc (aux_sym_7793 N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, aux_sym_6589 N N' a b y hy, map_mul, hv' N N' a b _ (mem_of_matrix_complex_lem_14 _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem complex_ne_zero_of_matrix_lem_11 (D₁ : aux_sym_2482 Ω χ J Θ) (D₁' : aux_sym_2482 Ω χ' J' aux_sym_2771) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (aux_sym_5952 : aux_sym_1372 γ * J = J' * aux_sym_1372 γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * aux_sym_2771 (aux_sym_9701 γ *ᵥ y) := by
  have ha : (aux_sym_9701 γ)ᵀ * aux_sym_9701 Ω * aux_sym_9701 γ = aux_sym_9701 Ω := by rw [← eq_of_matrix_lem_410, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (mem_of_matrix_complex_lem_15 ha (by rw [← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_5952]) D₁'.aux_sym_5811) fun m =>
    funext fun y => by rw [eq_of_matrix_complex_lem_94 ha, eq_of_matrix_lem_315, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (aux_lem_970 D₁.form ha).2, -mul_neg] using congrFun hc ((-(aux_sym_9701 Ω * (aux_sym_9701 γ)ᵀ * aux_sym_9701 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show aux_sym_2771 (aux_sym_9701 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem eq_of_matrix_complex_lem_8 (D₁ : aux_sym_2482 Ω χ J Θ) (D₁' : aux_sym_2482 Ω χ' J' aux_sym_2771) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, aux_sym_3382 y → Θ y = κ * aux_sym_2771 (aux_sym_9701 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (aux_sym_9701 γ)ᵀ * aux_sym_9701 Ω * aux_sym_9701 γ = aux_sym_9701 Ω := by rw [← eq_of_matrix_lem_410, ← map_mul, ← map_mul, hγ]
  have h' := D₁.aux_sym_5811.1.aux_lem_537 ((complex_lem_36 κ).mul (by simpa using D₁'.aux_sym_5811.1.comp (aux_sym_9701 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + aux_sym_7755 m)
  rw [mulVec_add, eq_of_matrix_lem_315, D₁.eq_of_complex_lem_723, D₁'.eq_of_complex_lem_723, ← eq_of_matrix_lem_315, eq_of_matrix_complex_lem_173, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (aux_ne_zero_lem_866 _) (mul_right_cancel₀ hy this)).symm
theorem ring_hom_complex_of_matrix_lem {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * aux_sym_2771 (aux_sym_9701 γ *ᵥ y)) :
    AuxNs4148 Ω (RingEquiv.refl ℂ) Θ aux_sym_2771 fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => aux_iff_lem_1224.2 rfl, fun N _ => ⟨1, by simp, aux_iff_lem_1224.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end aux_sym_9078.AuxNs6879
