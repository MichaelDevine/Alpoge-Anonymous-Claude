import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.Measure.MeasurableMeasureIntegrable6

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AuxStruct297} [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014}
  {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (aux_sym_9092 n)} {R : Finset (aux_sym_9092 n)} {F : V n → ℂ}
section
open Complex

theorem complex_ne_zero_lem_39 (h : aux_sym_4990 Ω) : ∃ J : V n → V n, (∀ a, aux_sym_5201 Ω (J a) = Complex.I • aux_sym_5201 Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.aux_lem_29120
  choose J aux_sym_5952 using fun a => E.surjective (Complex.I • aux_sym_5201 Ω a)
  rw [hE] at aux_sym_5952
  have d := aux_eq_lem_1677 h.1
  have im : ∀ a b : V n, (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [eq_of_complex_lem_647, ← aux_eq_lem_14910]
    simp [aux_sym_5201, aux_sym_822]
  refine ⟨J, aux_sym_5952, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [aux_sym_5952, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (aux_sym_822 b.1 ⬝ᵥ aux_sym_5201 Ω a - aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [aux_sym_5952, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (aux_sym_5952 a)).symm
    simpa [aux_sym_5201, a1, a2, aux_sym_822, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixComplexDef_111 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => aux_sym_5201 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def matrixComplexDef_156 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => aux_sym_5201 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_linear_map_lem_2 {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem det_ne_zero_of_linear_map_lem_2 (h : aux_sym_4990 Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (matrixComplexDef_156 Ω T₀).det ≠ 0 ∧ aux_sym_4990 ((matrixComplexDef_156 Ω T₀)⁻¹ * matrixComplexDef_111 Ω T₀) ∧
      ∀ a, aux_sym_5201 Ω (T₀ a) = matrixComplexDef_156 Ω T₀ *ᵥ aux_sym_5201 ((matrixComplexDef_156 Ω T₀)⁻¹ * matrixComplexDef_111 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (bijective_of_linear_map_lem_2 k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := complex_ne_zero_lem_39 h
  obtain ⟨E, hE⟩ := h.aux_lem_29120
  let φ := T.trans E.toLinearEquiv
  have h_step_53655 : ∀ a, φ a = aux_sym_5201 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_step_53655, h_step_53655, T.apply_symm_apply, aux_sym_7167]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have aux_sym_5555 : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (aux_sym_4350 _ _).1, k], by rw [k', k', (aux_sym_4350 _ _).2]⟩
  have aux_sym_3657 : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ aux_sym_725 _ (by simpa using ha)
  have e : ∀ a : V n, φ a = matrixComplexDef_111 Ω T.toLinearMap *ᵥ aux_sym_822 a.1 + matrixComplexDef_156 Ω T.toLinearMap *ᵥ aux_sym_822 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_step_53655]
      ext i
      simp [matrixComplexDef_111, matrixComplexDef_156, mulVec, dotProduct, aux_sym_822, mul_comm]
  generalize matrixComplexDef_111 Ω T.toLinearMap = A, matrixComplexDef_156 Ω T.toLinearMap = N at e ⊢
  have c0 : aux_sym_822 (0 : n → ℝ) = 0 := AuxNs824.aux_eq_zero_lem_647
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = aux_sym_822 (fun i => (v i).re) + Complex.I • aux_sym_822 fun i => (v i).im := by
        ext i
        simp [aux_sym_822, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have aux_sym_3129 : ((0, y) : V n) = 0 := by_contra fun m => (aux_sym_3657 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd aux_sym_3129
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ aux_sym_5201 (N⁻¹ * A) a = φ a := fun a => by
    rw [aux_sym_5201, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := aux_sym_5555 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (h_step_53655 a).symm.trans (p a).symm⟩
  have := aux_sym_3657 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_12072 (a b : aux_sym_9092 n) : aux_sym_152 (a + b) = aux_sym_152 a + aux_sym_152 b := by ext <;> simp [aux_sym_152]

omit [DecidableEq n] in
theorem aux_eq_lem_2617 (a b : aux_sym_9092 n) : sym (aux_sym_152 a) (aux_sym_152 b) = aux_sym_4960 a b := by simp [sym, aux_sym_4960, aux_sym_152, dotProduct]

theorem aux_lem_32952 : DenseRange (aux_sym_152 : aux_sym_9092 n → V n) :=
  aux_lem_20540.mono fun _ => AuxNs4764.aux_eq_lem_13947

theorem eq_of_linear_map_lem_61 {T : aux_sym_9092 n ≃ₗ[ℚ] aux_sym_9092 n} (h : ∀ a b, aux_sym_4960 (T a) (T b) = aux_sym_4960 a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (aux_sym_152 a) = aux_sym_152 (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : aux_sym_9092 n →ₗ[ℚ] V n := (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => aux_sym_152 (T (b' i)))
  have e : ∀ a, T' (aux_sym_152 a) = aux_sym_152 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : aux_sym_152 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [aux_sym_152, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (aux_sym_152 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => aux_lem_32952.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, aux_eq_lem_2617, aux_eq_lem_2617, h]

end aux_sym_9917
