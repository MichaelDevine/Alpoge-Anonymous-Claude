module
public import Proofs.NumberField.NumberFieldMatrixComplexEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero3
public import Proofs.Matrix.MatrixDetSubmodule28
public import Proofs.NumberField.NumberFieldMatrixDetIff
public import Proofs.Weierstrass.WeierstrassLinearMapRingHomEq2
public import Proofs.Complex.ComplexFinset
public import Proofs.Weierstrass.WeierstrassComplex
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem det_ring_hom_eq_of_matrix_lem (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_36059 : aux_sym_9908 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, aux_sym_9908 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    ∃ P : (W.map (f.ι.comp a)).toAffine.Point, (addOrderOf P : ℤ) = X₀.det ∧
      ∀ (τ : ℂ ≃+* ℂ) (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)),
        (∀ y, τ (f.ι (a y)) = f.ι (a y)) → (∀ y, τ (f.ι (b y)) = f.ι (b y)) →
          auxDef_8265 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P := by
  have hF := aux_sym_6140
  obtain ⟨h_step_30799, aux_sym_741, h_step_19756, hca, h_step_53705⟩ := complex_iff_of_ring_hom_lem_3 f hΔ a
  obtain ⟨h_step_5298, aux_sym_3044, h_step_36294, hcb, h_step_50759⟩ := complex_iff_of_ring_hom_lem_3 f hΔ b
  have h_step_11608 := iff_of_complex_lem_96 h_step_53705
  have h_step_33645 := iff_of_complex_lem_96 h_step_50759
  set μ := matrixDetComplexDef_48 X₀ (f.τ a) with h_step_44800
  have hμ0 : μ ≠ 0 := aux_ne_zero_lem_525 h_step_36059
  obtain ⟨hμ₁, hμ₂⟩ := eq_of_matrix_lem_600 h_step_36059
  have h_step_2030 : ∀ m k : ℤ, μ * (m + k * f.τ a) =
      ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) + ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
    intro m k
    push_cast
    linear_combination (m : ℂ) * hμ₁ + (k : ℂ) * hμ₂
  obtain ⟨β, h_step_28129⟩ : ∃ β, β = aux_sym_3044 / aux_sym_741 * μ := ⟨_, rfl⟩
  have h_step_45916 : β ≠ 0 := h_step_28129 ▸ mul_ne_zero (div_ne_zero hcb hca) hμ0
  have h_step_5457 : β ∈ aux_decl_480 h_step_30799 h_step_5298 := by
    intro ω hω
    obtain ⟨m, k, rfl⟩ := (h_step_11608 ω).mp hω
    refine (h_step_33645 _).mpr ⟨m * X₀ 0 0 - k * X₀ 0 1, k * X₀ 1 1 - m * X₀ 1 0, ?_⟩
    rw [← h_step_2030 m k, h_step_28129]
    field_simp
  have h_step_39628 : ∀ γ ∈ aux_decl_480 h_step_30799 h_step_5298, ∃ k : ℤ, γ = k * β := by
    intro γ hγ
    rcases eq_or_ne γ 0 with rfl | h_step_29846
    · exact ⟨0, by simp⟩
    have hγ' : γ * aux_sym_741 / aux_sym_3044 ∈ aux_decl_480 (aux_sym_2315 (f.τ a)) (aux_sym_2315 (f.τ b)) := by
      intro ω hω
      obtain ⟨m, k, rfl⟩ := iff_of_complex_lem_118.mp hω
      obtain ⟨u, v, huv⟩ := (h_step_33645 _).mp (hγ _ ((h_step_11608 _).mpr ⟨m, k, rfl⟩))
      refine iff_of_complex_lem_118.mpr ⟨u, v, ?_⟩
      field_simp
      linear_combination huv
    obtain ⟨X, hX, h_step_23603⟩ := eq_of_complex_lem_385 hγ' (div_ne_zero (mul_ne_zero h_step_29846 hca) hcb)
    obtain ⟨k, rfl⟩ := hgen X hX
    refine ⟨k, ?_⟩
    rw [eq_of_matrix_lem_624, ← h_step_44800, eq_div_iff hcb] at h_step_23603
    have hγ : γ = k * μ * aux_sym_3044 / aux_sym_741 := by
      rw [h_step_23603]
      field_simp
    rw [hγ, h_step_28129]
    ring
  let ℓ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ aux_sym_741 * ((w 0 : ℂ) + w 1 * f.τ b) / μ)
    fun w w' ↦ by
      simp only [Pi.add_apply, Int.cast_add]
      ring
  have hℓ : ∀ w, ℓ w = aux_sym_741 * ((w 0 : ℂ) + w 1 * f.τ b) / μ := fun _ ↦ rfl
  have hrange : ∀ z, β * z ∈ h_step_5298.lattice ↔ ∃ w, ℓ w = z := by
    intro z
    rw [h_step_33645]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨![u, v], ?_⟩
      rw [hℓ, div_eq_iff hμ0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc aux_sym_741 * ((u : ℂ) + v * f.τ b) = aux_sym_741 / aux_sym_3044 * (aux_sym_3044 * (u + v * f.τ b)) := by field_simp
        _ = aux_sym_741 / aux_sym_3044 * (β * z) := by rw [huv]
        _ = z * μ := by
          rw [h_step_28129]
          field_simp
    · rintro ⟨w, rfl⟩
      refine ⟨w 0, w 1, ?_⟩
      rw [hℓ, h_step_28129]
      field_simp
  let φ := (complexDef_458 hF h_step_19756).comp ℓ
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![X₀ 0 0, -X₀ 0 1; -X₀ 1 0, X₀ 1 1]
  have h_step_15243 : A.det = X₀.det := by
    rw [det_fin_two_of, det_fin_two]
    ring
  have hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d := by
    intro d hd
    refine of_matrix_lem_310 h_step_36059 hgen d fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [A] using hd 0 0
    · simpa [A] using hd 0 1
    · simpa [A] using hd 1 0
    · simpa [A] using hd 1 1
  have aux_sym_5181 : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w := by
    intro w
    change aux_sym_8733 _ h_step_30799 (ℓ w) = 0 ↔ _
    rw [iff_of_complex_lem_109 hF h_step_19756, h_step_11608]
    constructor
    · rintro ⟨m, k, aux_sym_1068⟩
      rw [hℓ, div_eq_iff hμ0] at aux_sym_1068
      have h : ((w 0 : ℤ) : ℂ) + (w 1 : ℤ) * f.τ b = ((m * X₀ 0 0 - k * X₀ 0 1 : ℤ) : ℂ) +
          ((k * X₀ 1 1 - m * X₀ 1 0 : ℤ) : ℂ) * f.τ b := by
        rw [← h_step_2030 m k]
        exact mul_left_cancel₀ hca (aux_sym_1068.trans (by ring))
      obtain ⟨h0, h1⟩ := (complex_iff_lem_21 (f.τ b)).mp h
      refine ⟨![m, k], ?_⟩
      funext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h0]
        ring
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two, h1]
        ring
    · rintro ⟨v, rfl⟩
      refine ⟨v 0, v 1, ?_⟩
      rw [hℓ, div_eq_iff hμ0, mul_assoc, mul_comm (_ + _) μ, h_step_2030]
      congr 1
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨w₀, h_step_26621, hcyc⟩ := det_eq_of_matrix_lem_31 (h_step_15243 ▸ h_step_36059.1) hprim φ aux_sym_5181
  refine ⟨φ w₀, h_step_26621.trans h_step_15243, fun τ h _ h_step_47604 ↦ ?_⟩
  have hτ₂ : (W.map (f.ι.comp b)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext y
    exact h_step_47604 y
  have hsymm : ∀ {V : WeierstrassCurve ℂ}, V.map (τ : ℂ →+* ℂ) = V →
      V.map (τ.symm : ℂ →+* ℂ) = V := by
    intro V hV
    conv_lhs => rw [← hV]
    rw [WeierstrassCurve.map_map]
    convert WeierstrassCurve.map_id V
    ext x
    simp
  obtain ⟨k, hk⟩ := h_step_39628 _ (mem_of_ring_hom_complex_lem_27 τ hF h hτ₂ h_step_19756 h_step_36294 h_step_5457)
  obtain ⟨m, hm⟩ := h_step_39628 _ (mem_of_ring_hom_complex_lem_27 τ.symm hF (hsymm h) (hsymm hτ₂) h_step_19756 h_step_36294 h_step_5457)
  have aux_sym_9143 : k * m = 1 := by
    have h1 : (k : ℂ) * m * β = 1 * β := by
      rw [mul_assoc, ← hm, ← map_intCast τ.symm k, ← map_mul, ← hk, RingEquiv.symm_apply_apply,
        one_mul]
    exact_mod_cast mul_right_cancel₀ h_step_45916 h1
  have aux_sym_6094 : ∀ z, τ β * z ∈ h_step_5298.lattice ↔ β * z ∈ h_step_5298.lattice := by
    intro z
    rcases Int.eq_one_or_neg_one_of_mul_eq_one aux_sym_9143 with rfl | rfl
    · rw [hk, Int.cast_one, one_mul]
    · rw [hk, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, neg_mem_iff]
  obtain ⟨L', hL', -⟩ := weierstrass_iff_of_complex_lem_2 h_step_5298 h_step_45916
  obtain ⟨s, hs⟩ := complex_finset_exists_lem (L := h_step_30799) (L' := L') fun ω hω ↦ (hL' ω).mpr (h_step_5457 ω hω)
  obtain ⟨L'', s'', h_step_21556, hs'', e, he⟩ := ring_hom_complex_iff_lem_4 τ hF h hτ₂ h_step_19756 h_step_36294 h_step_45916 hL' hs
  have hz : ℓ w₀ ∈ L'.lattice := (hL' _).mpr ((hrange _).mpr ⟨w₀, rfl⟩)
  rcases hs.2.2.2 _ hz with h0 | ⟨t, ht, hzt⟩
  · have hP : φ w₀ = 0 := (iff_of_complex_lem_109 hF h_step_19756 _).mpr h0
    rw [hP, map_zero]
    exact zero_mem _
  · have hP : φ w₀ = aux_sym_8733 _ h_step_30799 t := by
      change aux_sym_8733 _ h_step_30799 (ℓ w₀) = _
      rw [← sub_add_cancel (ℓ w₀) t, eq_of_complex_lem_104 hF h_step_19756,
        (iff_of_complex_lem_109 hF h_step_19756 _).mpr hzt, zero_add]
    have het : (e ⟨t, ht⟩ : ℂ) ∈ L''.lattice := (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    obtain ⟨w', hw'⟩ := (hrange _).mp ((aux_sym_6094 _).mp ((h_step_21556 _).mp het))
    rw [hP, ← he ⟨t, ht⟩, ← hw', ← hP]
    exact hcyc w'

end AuxNs3019.AuxNs273
