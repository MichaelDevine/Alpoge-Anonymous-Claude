module
public import Proofs.NumberField.NumberFieldMatrixComplexEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero4
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe5
public import Proofs.NumberField.NumberFieldMatrixZmodLe
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixLt
public import Proofs.NumberField.NumberFieldValuationMatrixEqZero
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem aux_le_lem_2875 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ aux_sym_7900 w (n : L) := by
  unfold aux_sym_7900
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem aux_iff_lem_344 (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : aux_sym_7900 w ((x * y : ℕ) : L) = 0 ↔ aux_sym_7900 w (x : L) = 0 ∧ aux_sym_7900 w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : aux_sym_7900 w ((x * y : ℕ) : L) = aux_sym_7900 w (x : L) + aux_sym_7900 w (y : L) := by
    unfold aux_sym_7900
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := aux_le_lem_2875 w x
  have := aux_le_lem_2875 w y
  omega

omit [Fact p.Prime] in
private theorem aux_eq_zero_lem_946 (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : aux_sym_7900 w ((6 * p * m : ℕ) : L) = 0) :
    aux_sym_7900 w (6 * p : L) = 0 ∧ aux_sym_7900 w (p : L) = 0 ∧ aux_sym_7900 w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (aux_iff_lem_344 w (by positivity) hm).1 h
  have h₃ := ((aux_iff_lem_344 w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem coprime_lem_11 {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem aux_lem_4447 (τ : ℍ) : aux_sym_9908 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem eq_of_intermediate_field_matrix_lem_2 (f : Frame W p L) (h_step_46349 : IntermediateField.adjoin ℚ {aux_sym_4971 W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_36059 : aux_sym_9908 X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (h_step_22451 : aux_sym_7900 w (6 * p : L) = 0)
    (h_step_26083 : 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (aux_sym_6589 : (v : ZMod p) ≠ 0) (h_step_10227 : (v : ZMod p) * k = u)
    (hw : aux_sym_7900 w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact aux_sym_6589 (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := det_zmod_iff_of_matrix_lem h_step_36059 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := det_zmod_iff_of_matrix_lem (aux_lem_4447 (f.τ a)) hv₀ p
  have hμ₁ : matrixDetComplexDef_48 1 (f.τ a) = 1 := by simp [matrixDetComplexDef_48]
  have aux_sym_5060 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [aux_sym_5060, one_mulVec] at hW₂
  have h_step_54617 : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h_step_10227]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine eq_of_number_field_ring_hom_lem_6 f.ι w (f.τ a) (a (aux_sym_4971 W)) (f.invariant a) h_step_26083 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.fld_2317, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.fld_2317, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := ring_hom_lt_of_alg_hom_zmod_lem f w h_step_22451 s a h_step_26083 hs k' (smul_ne_zero aux_sym_6589 hv')
      rwa [hsab, h_step_54617] at h
  have hμ := aux_ne_zero_lem_525 h_step_36059
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine eq_of_intermediate_field_ring_hom_lem f h_step_46349 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * matrixDetComplexDef_48 X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * matrixDetComplexDef_48 X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * matrixDetComplexDef_48 X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem matrix_ring_hom_eq_zero_of_intermediate_field_lem (f : Frame W p L) (h_step_46349 : IntermediateField.adjoin ℚ {aux_sym_4971 W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_36059 : aux_sym_9908 X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      aux_sym_7900 w (6 * p * M : L) = 0 → 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ matrixZmodDef_25 ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := h_step_36059.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have h_step_14067 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), aux_sym_7900 w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → matrixZmodDef_25 (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have aux_sym_6395 := det_eq_of_ring_hom_alg_hom_lem_2 f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, h_step_14067, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have h_step_55572 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, h_step_55572, ?_⟩
    rw [h_step_55572, Matrix.det_smul, Fintype.card_fin, h_step_14067] at aux_sym_6395
    exact aux_sym_6395
  set N := X₀.det.natAbs with hN
  have h_step_55697 : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have h_step_16365 : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [h_step_55697]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, aux_sym_10642, hu2, aux_sym_3543, h_step_10227⟩ := aux_lem_26973 k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd aux_sym_10642 h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have h_step_6195 : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at h_step_10227
      exact mul_ne_zero hvp h_step_6195 h_step_10227
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have h_step_47763 : 0 < V := Int.natAbs_pos.2 aux_sym_10642.ne'
    have aux_sym_3777 : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact aux_sym_3543
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw h_step_26083 hs hsab aux_sym_9897
    have hw' : aux_sym_7900 w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨h_step_22451, hwp, h_step_43837⟩ := aux_eq_zero_lem_946 w hp₀ (by positivity) hw'
    have h_step_46038 := ((aux_iff_lem_344 w hN₀.ne' (by positivity)).1 h_step_43837).2
    obtain ⟨k, h_step_55572, aux_sym_969⟩ := key w s hwp hs aux_sym_9897
    have h_step_3248 : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (aux_sym_969.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' h_step_16807
      refine hab (eq_of_intermediate_field_matrix_lem_2 f h_step_46349 a b h_step_36059 w s h_step_22451 h_step_26083 hs hsab h_step_55572
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp h_step_16807 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (aux_iff_lem_344 w (by positivity) (by positivity)).2 ⟨hw', h_step_46038⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ aux_sym_3777
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have h_step_30129 : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (coprime_lem_11 hU₀ hUp)).mul_right
          (coprime_lem_11 hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (coprime_lem_11 h_step_47763 h_step_30129))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 h_step_3248 with rfl | rfl
    · exact core u rfl h_step_10227
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, h_step_10227, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw h_step_26083 hs hsab aux_sym_9897
    have hw' : aux_sym_7900 w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := aux_eq_zero_lem_946 w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, aux_sym_969⟩ := key w s hwp hs aux_sym_9897
    exact hk₀ ⟨k, aux_sym_969⟩

end AuxNs3019.AuxNs273
