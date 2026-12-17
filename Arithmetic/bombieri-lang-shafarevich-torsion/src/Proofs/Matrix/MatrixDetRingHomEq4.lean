import Proofs.Polynomial.PolyMatrixDetEq6
import Proofs.Measure.MeasureMatrixSubmodule2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {g : ℕ}

theorem aux_eq_lem_7650 (τ : aux_sym_3628 g) (m : aux_sym_6975 g → ℤ) (N : ℕ) : (aux_sym_5344 τ fun i => (m i : ℚ) / N) = auxDef_12410 τ ((N : ℂ)⁻¹ • aux_sym_7755 m) := by
  rw [aux_eq_lem_7111]; congr 1; ext i; simp [aux_eq_lem_4516, div_eq_inv_mul]
theorem iff_of_ring_hom_complex_lem_5 {σ : ℂ ≃+* ℂ} {τ τ' : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} :
    AuxNs1714 σ τ τ' u ↔ τ ∈ aux_sym_5808 g ∧ τ' ∈ aux_sym_5808 g ∧ AuxNs4148 (J (Fin g) ℤ) σ (auxDef_12410 τ) (auxDef_12410 τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.aux_sym_6375, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.aux_sym_6375, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, aux_sym_6589⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := aux_sym_6589 N N' a b m
    rwa [aux_eq_lem_7650, aux_eq_lem_7650, ← eq_of_matrix_lem_315, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, aux_sym_6589⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [aux_eq_lem_7650, aux_eq_lem_7650, ← eq_of_matrix_lem_315, ← mulVec_smul]
    exact aux_sym_6589 N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact aux_mem_lem_2402 m)
theorem aux_eq_lem_8692 (A : AuxNs196 g ℤ) : toR (aux_sym_345 A) = aux_sym_1372 A := by ext i j; simp [toR, aux_sym_345, eq_of_matrix_lem_579]
theorem aux_eq_lem_5416 (c : ℚ) (A : AuxNs196 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by ext i j; simp [aux_sym_345, mul_apply]
theorem aux_eq_lem_8133 (c : ℤ) (A : AuxNs196 g ℤ) : aux_sym_345 (c • A) = (c : ℚ) • aux_sym_345 A := by
  ext i j; rw [aux_sym_345, aux_sym_345, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem aux_eq_lem_7955 (A : AuxNs196 g ℤ) : aux_sym_345 Aᵀ = (aux_sym_345 A)ᵀ := rfl
theorem aux_sym_9508 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, aux_sym_345, one_apply]
theorem aux_sym_5009 {A B : AuxNs196 g ℤ} (h : aux_sym_345 A = aux_sym_345 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem aux_lem_18546 (α : AuxNs196 g ℚ) : ∃ (D : ℕ) (A : AuxNs196 g ℤ), 0 < D ∧ aux_sym_345 A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem det_lem_61 {α : AuxNs196 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem aux_eq_lem_16387 (aux_sym_1247 : AuxNs459) {α : AuxNs196 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    complexDef_601 α τ ∈ aux_sym_5808 g ∧ toR α * aux_sym_822 τ = aux_sym_822 (complexDef_601 α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((aux_sym_1247 g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (det_lem_61 h)]⟩
theorem aux_eq_lem_1907 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g ∧ aux_sym_1372 γ.1 * aux_sym_822 τ = aux_sym_822 (aux_sym_47 γ.1 τ) * aux_sym_1372 γ.1 := by
  rw [(aux_sym_1247 g).1, ← aux_eq_lem_8692]; exact aux_eq_lem_16387 aux_sym_1247 ((aux_sym_1247 g).2.1 γ).1 hτ
theorem aux_lem_12720 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (hχ : ∀ m, aux_sym_4076 (γ.1 *ᵥ m) = aux_sym_4076 m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, auxDef_12410 τ y = κ * auxDef_12410 (aux_sym_47 γ.1 τ) (aux_sym_9701 γ.1 *ᵥ y) :=
  complex_ne_zero_of_matrix_lem_11 (aux_sym_3970 l1 hτ) (aux_sym_3970 l1 (aux_eq_lem_1907 aux_sym_1247 γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (aux_eq_lem_1907 aux_sym_1247 γ hτ).2
theorem aux_eq_lem_1797 (l1 : AuxNs382) {γ : AuxNs196 g ℤ} {N : ℕ} (h : AuxNs1940 (2 * N) γ 1 ∨ AuxNs1940 (2 * N) γ (-1)) (m : aux_sym_6975 g → ℤ) :
    aux_sym_4076 (γ *ᵥ m) = aux_sym_4076 m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : aux_sym_2711 2 γ 1 := by
    rcases h with h | h
    · exact aux_sym_2711.aux_sym_339 h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (aux_sym_2711.aux_sym_339 h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : AuxNs196 g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : AuxNs196 g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (aux_sym_3970 l1 hτ).aux_eq_lem_1977]
theorem ring_hom_complex_lem_4 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (hχ : ∀ m, aux_sym_4076 (γ.1 *ᵥ m) = aux_sym_4076 m) :
    AuxNs1714 (RingEquiv.refl ℂ) τ (aux_sym_47 γ.1 τ) fun _ => γ.1 :=
  iff_of_ring_hom_complex_lem_5.2 ⟨hτ, (aux_eq_lem_1907 aux_sym_1247 γ hτ).1, ring_hom_complex_of_matrix_lem (SymplecticGroup.mem_iff'.1 γ.2) (aux_lem_12720 l1 aux_sym_1247 γ hτ hχ)⟩

theorem aux_sym_1992 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) : ringHomComplexDef_24 := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => iff_of_ring_hom_complex_lem_5.2 ⟨h.src, h'.tgt, (iff_of_ring_hom_complex_lem_5.1 h).2.2.trans (iff_of_ring_hom_complex_lem_5.1 h').2.2⟩,
    fun γ _ hτ h => ring_hom_complex_lem_4 l1 aux_sym_1247 γ hτ (aux_eq_lem_1797 l1 (N := 2) h)⟩
theorem aux_sym_6428 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) : auxDef_5313 := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := aux_lem_18546 α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_110 (aux_sym_3970 l1 h.src) (aux_sym_3970 l1 h'.src) (aux_sym_3970 l1 h.tgt) (aux_sym_3970 l1 h'.tgt)
    (iff_of_ring_hom_complex_lem_5.1 h).2.2 (iff_of_ring_hom_complex_lem_5.1 h').2.2 (A := A) hD (aux_sym_5009 (by
      rw [aux_sym_2869, aux_sym_2869, aux_eq_lem_7955, aux_eq_lem_8133, aux_sym_9508, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← aux_eq_lem_8692, hA, aux_eq_lem_5416, smul_mul_assoc, mul_smul_comm, (aux_eq_lem_16387 aux_sym_1247 hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • aux_sym_345 B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← aux_sym_9508, ← aux_eq_lem_7955,
      ← aux_sym_2869, ← aux_sym_2869, aux_sym_8407, aux_eq_lem_8133, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := aux_eq_lem_16387 aux_sym_1247 hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, aux_sym_6691⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (det_lem_61 hβ)).mul_right_cancel ?_
  rw [← c2, aux_eq_lem_5416, aux_eq_lem_8692, smul_mul_assoc, mul_smul_comm, aux_sym_5404]
theorem aux_sym_5002 (l1 : AuxNs382) : auxDef_798 := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (iff_of_ring_hom_complex_lem_5.1 h).2.2.aux_decl_130 (aux_sym_3970 l1 h.tgt)
    exact ⟨w, iff_of_ring_hom_complex_lem_5.2 ⟨h.tgt, h.src, a⟩, fun N hN => aux_iff_lem_1224.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := aux_lem_18546 φ
    obtain ⟨Δ, T, a, b, c⟩ := matrix_ne_zero_lem_6 (aux_sym_3970 l1 h.src) (aux_sym_3970 l1 h.tgt) (iff_of_ring_hom_complex_lem_5.1 h).2.2 (φ := A) (by
      rw [← aux_eq_lem_8692, hA, aux_eq_lem_5416, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • aux_sym_345 (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => aux_iff_lem_1224.2 ?_⟩, ?_⟩
    · rw [aux_eq_lem_8133, aux_eq_lem_8133, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, aux_eq_lem_2107, aux_eq_lem_2107 N Δ (T * _), aux_iff_lem_1224.1 (b N hN)]
    · rw [aux_eq_lem_5416, aux_eq_lem_8692, eq_of_matrix_lem_318]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end aux_sym_9078.AuxNs6879
