import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.Measure.MeasurableMeasureIntegrable53
import Proofs.NumberField.NumberFieldMvpolyPolyIff4

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def matrixComplexDef_203 (Ω : Matrix n n ℂ) (L : AddSubgroup (auxDef_12653 n)) (F : auxDef_5114 n → ℂ) :
    Prop :=
  AuxNs4011 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    aux_decl_655 1 (aux_sym_10426 b) F = ε • F

structure LinearMapRingHomComplexStruct {M : intermediateFieldDef_80} (E : ℚ → auxDef_6726) (θ : auxDef_12653 n →
    auxDef_6726) (Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)) :
    Prop where
  aux_sym_2332 : ∀ r, 2 ≤ r → AuxNs2352 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linearMapDef_105 E θ g.1 N U ∧ ∀ a : auxDef_12653 n,
    N • a ∈ auxDef_6338 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset auxDef_6726, ∀ g : auxDef_8156 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  aux_sym_4978 : ∃ m, ∀ g : auxDef_8156 M, ringHomPrimeDef_2 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  aux_sym_822 : ∀ e : auxDef_6726 →+* ℂ, ∃ Ω F, AuxNs628 Ω ∧ matrixComplexDef_203 Ω (auxDef_6338 n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n,
    (∀ l ∈ auxDef_6338 n, U l ∈ auxDef_6338 n) ∧ ∀ a, N • a ∈ auxDef_6338 n →
      e (θ a) = F (aux_sym_10426 (U a)) ∧
      ∀ b, N • b ∈ auxDef_6338 n →
        e (E (auxDef_2073 a b)) = complexExpDef_7 (auxDef_2073 (U a) (U b))

structure MatrixRingHomComplexStruct (e : auxDef_6726 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    auxDef_6726) (θ : auxDef_12653 n → auxDef_6726) : Prop where
  sg : AuxNs628 Ω
  ex : ∀ t, e (E t) = complexExpDef_7 t
  aux_sym_5344 : ∀ a, matrixComplexDef_110 Ω (aux_sym_10426 a) = c * e (θ a)

end aux_sym_4781.AuxNs5210

end

namespace aux_sym_4781.AuxNs5210

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def matrixComplexDef_184 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : auxDef_12653 n → auxDef_12653 n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, matrixComplexDef_131 Ω' (aux_sym_10426 (φ a)) = N *ᵥ matrixComplexDef_131 Ω
    (aux_sym_10426 a)

end

end aux_sym_4781.AuxNs5210

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
open NumberField

structure FinsetStruct3 {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldDef_80} (E : ℚ →
    auxDef_6726) (θ : auxDef_12653 n → auxDef_6726)
    (Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linearMapDef_105 E θ g.1 N U ∧ ∀ a : auxDef_12653 n,
    N • a ∈ auxDef_6338 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset auxDef_6726, ∀ g : auxDef_8156 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure AuxNs2145 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 n') (N : ℕ) : Prop where
  lin : ∀ i, matrixComplexDef_184 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, auxDef_2073 (φ i a) (φ i b) = auxDef_2073 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ auxDef_6338 n, N • φ i a ∈ auxDef_6338 n'

end aux_sym_4781.AuxNs5210

end

end

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldDef_80} [NumberField M] {E : ℚ →
    auxDef_6726} {θ : auxDef_12653 n → auxDef_6726}
  {Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)} {e : auxDef_6726 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxDef_12653 n)} {R : Finset (auxDef_12653 n)} {F : auxDef_5114 n → ℂ}
section
open Complex

theorem complex_ne_zero_lem_68 (h : AuxNs628 Ω) :
    ∃ J : auxDef_5114 n → auxDef_5114 n, (∀ a, matrixComplexDef_131 Ω (J a) = Complex.I • matrixComplexDef_131 Ω a) ∧
    (∀ a b, auxDef_850 (J a) (J b) = auxDef_850 a b ∧
      auxDef_850 (J a) b = auxDef_850 (J b) a) ∧
      ∀ a ≠ 0, 0 < auxDef_850 (J a) a := by
  obtain ⟨E, hE⟩ := h.complex_eq_lem_496
  choose J aux_sym_5952 using fun a => E.surjective (Complex.I • matrixComplexDef_131 Ω a)
  rw [hE] at aux_sym_5952
  have d := aux_eq_lem_1375 h.1
  have im : ∀ a b : auxDef_5114 n,
    (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [eq_of_complex_lem_493, ← aux_eq_lem_7457]
    simp [matrixComplexDef_131, complexDef_592]
  refine ⟨J, aux_sym_5952, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [aux_sym_5952, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (auxDef_850 (J a) (J b) : ℂ) = auxDef_850 a b + Complex.I *
      (auxDef_850 (J a) b - auxDef_850 (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (complexDef_592 b.1 ⬝ᵥ matrixComplexDef_131 Ω a - complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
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
    simpa [matrixComplexDef_131, a1, a2, complexDef_592, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixComplexDef_26 (T : auxDef_5114 n → auxDef_5114 n) : Matrix n n ℂ :=
  (Matrix.of fun j => matrixComplexDef_131 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def matrixComplexDef_157 (T : auxDef_5114 n → auxDef_5114 n) : Matrix n n ℂ :=
  (Matrix.of fun j => matrixComplexDef_131 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_linear_map_lem {T : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n} (hs : ∀ a b,
    auxDef_850 (T a) (T b) = auxDef_850 a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [auxDef_850, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem det_ne_zero_of_linear_map_lem (h : AuxNs628 Ω)
    {T₀ : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n} (k : ∀ a b,
    auxDef_850 (T₀ a) (T₀ b) = auxDef_850 a b) :
    (matrixComplexDef_157 Ω T₀).det ≠ 0 ∧
      AuxNs628 ((matrixComplexDef_157 Ω T₀)⁻¹ * matrixComplexDef_26 Ω T₀) ∧
      ∀ a, matrixComplexDef_131 Ω (T₀ a) = matrixComplexDef_157 Ω T₀ *ᵥ matrixComplexDef_131
        ((matrixComplexDef_157 Ω T₀)⁻¹ * matrixComplexDef_26 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : auxDef_5114 n ≃ₗ[ℝ] auxDef_5114 n, T₀ = T :=
    ⟨.ofBijective T₀ (bijective_of_linear_map_lem k), rfl⟩
  replace k : ∀ a b, auxDef_850 (T a) (T b) = auxDef_850 a b := k
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := complex_ne_zero_lem_68 h
  obtain ⟨E, hE⟩ := h.complex_eq_lem_496
  let φ := T.trans E.toLinearEquiv
  have h_step_53655 : ∀ a, φ a = matrixComplexDef_131 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_step_53655, h_step_53655, T.apply_symm_apply, aux_sym_7167]
  have k' : ∀ a b, auxDef_850 (T.symm a) b = auxDef_850 a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have aux_sym_5555 : ∀ a b, auxDef_850 (K a) (K b) = auxDef_850 a b ∧
    auxDef_850 (K a) b = auxDef_850 (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (aux_sym_4350 _ _).1, k], by rw [k', k', (aux_sym_4350 _ _).2]⟩
  have aux_sym_3657 : ∀ a ≠ 0, 0 < auxDef_850 (K a) a := fun a ha => k' _ _ ▸ aux_sym_725 _ (by simpa using ha)
  have e : ∀ a : auxDef_5114 n,
    φ a = matrixComplexDef_26 Ω T.toLinearMap *ᵥ complexDef_592 a.1 + matrixComplexDef_157 Ω
    T.toLinearMap *ᵥ complexDef_592 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_step_53655]
      ext i
      simp [matrixComplexDef_26, matrixComplexDef_157, mulVec, dotProduct, complexDef_592, mul_comm]
  generalize matrixComplexDef_26 Ω T.toLinearMap = A, matrixComplexDef_157 Ω T.toLinearMap = N at e ⊢
  have c0 : complexDef_592 (0 : n → ℝ) = 0 := aux_eq_zero_lem_995
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = complexDef_592 (fun i => (v i).re) + Complex.I • complexDef_592 fun i =>
        (v i).im := by
        ext i
        simp [complexDef_592, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have aux_sym_3129 : ((0, y) : auxDef_5114 n) = 0 := by_contra fun m => (aux_sym_3657 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [auxDef_850])
      obtain rfl : y = 0 := congrArg Prod.snd aux_sym_3129
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ matrixComplexDef_131 (N⁻¹ * A) a = φ a := fun a => by
    rw [matrixComplexDef_131, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := aux_sym_5555 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [auxDef_850, sub_eq_zero, neg_add_eq_zero] using this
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
  simpa [auxDef_850] using this

end

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_2824 (a b : auxDef_12653 n) :
    aux_sym_10426 (a + b) = aux_sym_10426 a + aux_sym_10426 b := by ext <;> simp [aux_sym_10426]

omit [DecidableEq n] in
theorem aux_eq_lem_5770 (a b : auxDef_12653 n) :
    auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) = auxDef_2073 a b := by
      simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]

theorem aux_lem_33020 : DenseRange (aux_sym_10426 : auxDef_12653 n → auxDef_5114 n) :=
  aux_lem_19598.mono fun _ => aux_eq_lem_14696

theorem eq_of_linear_map_lem_17 {T : auxDef_12653 n ≃ₗ[ℚ] auxDef_12653 n} (h : ∀ a b,
    auxDef_2073 (T a) (T b) = auxDef_2073 a b) :
    ∃ T' : auxDef_5114 n →L[ℝ] auxDef_5114 n, (∀ a, T' (aux_sym_10426 a) = aux_sym_10426 (T a)) ∧ ∀ a b,
      auxDef_850 (T' a) (T' b) = auxDef_850 a b := by
  let r : auxDef_12653 n →ₗ[ℚ] auxDef_5114 n :=
    (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => aux_sym_10426 (T (b' i)))
  have e : ∀ a, T' (aux_sym_10426 a) = aux_sym_10426 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : aux_sym_10426 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [aux_sym_10426, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (aux_sym_10426 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => aux_lem_33020.induction_on₂ (p := fun x y =>
    auxDef_850 (T' x) (T' y) = auxDef_850 x y)
    (isClosed_eq (by unfold auxDef_850; fun_prop) (by
      unfold auxDef_850; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, aux_eq_lem_5770, aux_eq_lem_5770, h]

end aux_sym_4781.AuxNs5210

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediateFieldDef_80} [NumberField M]
  {E : ℚ → auxDef_6726} {θ : auxDef_12653 n → auxDef_6726} {Φ : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 n ⧸ auxDef_6338 n)} {θ' : auxDef_12653 n' → auxDef_6726}
  {Φ' : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n' ⧸ auxDef_6338 n')} {e : auxDef_6726 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def linearMapDef_11 (l : ℝ →ₗ[ℚ] ℚ) : auxDef_5114 n →ₗ[ℚ] auxDef_12653 n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def linearMapDef_27 : auxDef_12653 n →ₗ[ℚ] auxDef_5114 n :=
  (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824).toRatLinearMap

omit [Fintype n] in
theorem eq_of_linear_map_lem_30 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : auxDef_12653 n) :
    linearMapDef_11 l (t • aux_sym_10426 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [linearMapDef_11, aux_sym_10426, this]

omit [Fintype n] in
theorem aux_eq_lem_11037 {x y : auxDef_5114 n} (h : ∀ l,
    linearMapDef_11 l x = linearMapDef_11 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem aux_eq_lem_5310 :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (auxDef_5114 n)) (b' : Module.Basis (n ⊕ n) ℚ (auxDef_12653 n)),
    (∀ i, aux_sym_10426 (b' i) = b i) ∧ ∀ a ∈ auxDef_6338 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [aux_sym_10426, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := aux_iff_lem_1842.1 ha
    rcases i with i | i <;> simp

theorem aux_lem_24550 {p : auxDef_5114 n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • aux_sym_10426 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := aux_eq_lem_5310 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem linear_map_eq_lem_35 (φ : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n') :
    ∃ φ' : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n', (∀ a, φ' (aux_sym_10426 a) = aux_sym_10426 (φ a)) ∧
    ∀ l x, linearMapDef_11 l (φ' x) = φ (linearMapDef_11 l x) := by
  obtain ⟨b, b', e, -⟩ := aux_eq_lem_5310 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => aux_sym_10426 (φ (b' i))) (aux_sym_10426 a) = aux_sym_10426
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => aux_sym_10426 (φ (b' i))).restrictScalars ℚ).comp linearMapDef_27)
    (f₂ := linearMapDef_27.comp φ) fun i => by
      change b.constr ℝ _ (aux_sym_10426 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => aux_lem_24550 (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, eq_of_linear_map_lem_30, eq_of_linear_map_lem_30, map_smul]

end

structure AuxNs3946 (Ω : Matrix n n ℂ) (P : auxDef_5114 n ≃ₗ[ℝ] (n →
    ℂ)) (J : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n)
    (j : (ℝ →ₗ[ℚ] ℚ) → auxDef_12653 n →ₗ[ℚ] auxDef_12653 n) : Prop where
  p : ∀ a, P a = matrixComplexDef_131 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = linearMapDef_11 l (J (aux_sym_10426 a))
  adj : ∀ a b, auxDef_850 (J a) b = auxDef_850 (J b) a
  pos : ∀ a ≠ 0, 0 < auxDef_850 (J a) a

theorem aux_sym_2309 (h : AuxNs628 Ω) :
    ∃ P J j, AuxNs3946 Ω P J j := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := complex_ne_zero_lem_68 h
  rw [← hP] at aux_sym_7167
  let J' : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n :=
    ⟨⟨J, fun a b => P.injective (by simp only [aux_sym_7167, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [aux_sym_7167, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    linearMapDef_11 l ∘ₗ J'.restrictScalars ℚ ∘ₗ linearMapDef_27, congrFun hP, aux_sym_7167,
    fun _ _ => rfl, fun a b => (aux_sym_4350 a b).2, aux_sym_725⟩

variable {P : auxDef_5114 n ≃ₗ[ℝ] (n → ℂ)} {J : auxDef_5114 n →ₗ[ℝ] auxDef_5114 n} {j : (ℝ →ₗ[ℚ] ℚ) →
    auxDef_12653 n →ₗ[ℚ] auxDef_12653 n}
  {P' : auxDef_5114 n' ≃ₗ[ℝ] (n' → ℂ)} {J' : auxDef_5114 n' →ₗ[ℝ] auxDef_5114 n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    auxDef_12653 n' →ₗ[ℚ] auxDef_12653 n'}

theorem AuxNs3946.iff_of_linear_map_lem (h : AuxNs3946 Ω P J j)
    (h' : AuxNs3946 Ω' P' J' j') {φ : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n'} :
    matrixComplexDef_184 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := linear_map_eq_lem_35 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := aux_lem_24550 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := aux_lem_24550 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (aux_eq_lem_11037 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end aux_sym_4781.AuxNs5210

end

end
