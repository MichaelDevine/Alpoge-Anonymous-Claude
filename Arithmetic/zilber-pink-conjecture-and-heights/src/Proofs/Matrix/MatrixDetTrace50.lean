import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix

def detTraceComplexDef_2 : Prop := ∀ N (c : Fin N → aux_sym_5046 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  aux_decl_296 c h ^ 3 = aux_decl_296 c h → (∀ z, aux_decl_296 c z * aux_decl_296 c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : aux_sym_5046 N ℂ) (C : Fin N → aux_sym_5046 N ℤ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, aux_decl_296 c (fun r => E r i) * E = E * (C i).map (Int.cast : ℤ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → aux_decl_296 c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    aux_decl_296 c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def detTraceComplexDef : Prop := ∀ N (c : Fin N → aux_sym_5046 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  aux_decl_296 c h ^ 3 = aux_decl_296 c h → (∀ z, aux_decl_296 c z * aux_decl_296 c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : aux_sym_5046 N ℂ) (C : Fin N → aux_sym_5046 N ℚ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, aux_decl_296 c (fun r => E r i) * E = E * (C i).map (Rat.cast : ℚ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → aux_decl_296 c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    aux_decl_296 c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def detTraceLinIndepDef : Prop := ∀ N (c : Fin N → aux_sym_5046 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  aux_decl_296 c h ^ 3 = aux_decl_296 c h → (∀ z, aux_decl_296 c z * aux_decl_296 c h = 0 → z = 0) →
  ∃ (ι : Type) (_ : Fintype ι) (l : ℕ) (v : ι → aux_sym_3583 N ℂ) (C : ι → ι → ι → ℚ) (wt : ι → Fin l → ℤ)
    (μ : Fin l → ℤ), LinearIndependent ℂ v ∧ Fintype.card ι = N ∧
    (∀ i j, aux_decl_296 c (v i) *ᵥ v j = ∑ k, ((C i k j : ℚ) : ℂ) • v k) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → aux_decl_296 c (v i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ∀ i, aux_decl_296 c h *ᵥ v i = (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ) • v i

section
variable {N : ℕ}

theorem eq_of_det_complex_lem_10 (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) : E⁻¹ * E = 1 ∧ E * E⁻¹ = 1 :=
  ⟨nonsing_inv_mul E hE, mul_nonsing_inv E hE⟩

theorem eq_of_det_complex_lem_7 (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (u v : aux_sym_3583 N ℂ) (h : E *ᵥ u = E *ᵥ v) : u = v := by
  have := congrArg (fun w => E⁻¹ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, nonsing_inv_mul E hE, Matrix.one_mulVec] using this

theorem aux_eq_lem_2591 (M : aux_sym_5046 N ℤ) (j : Fin N) : (M *ᵥ Pi.single j 1) = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem eq_of_complex_lem_202 (M : aux_sym_5046 N ℂ) (j : Fin N) : M *ᵥ Pi.single j 1 = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem eq_of_det_complex_lem_5 (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (A : Fin N → aux_sym_5046 N ℂ) (C : Fin N → aux_sym_5046 N ℤ)
    (hb : ∀ i, A i * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (hanti : ∀ i j, A i *ᵥ (fun r => E r j) = -(A j *ᵥ (fun r => E r i))) (i j k : Fin N) :
    C i k j = -C j k i := by
  have aux_sym_6589 : ∀ i j, A i *ᵥ (fun r => E r j) = E *ᵥ (fun k => ((C i k j : ℤ) : ℂ)) := by
    intro i j
    rw [← eq_of_complex_lem_202 E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, eq_of_complex_lem_202]
    rfl
  have e := hanti i j
  rw [aux_sym_6589, aux_sym_6589, ← Matrix.mulVec_neg] at e
  have e2 := congrFun (eq_of_det_complex_lem_7 E hE _ _ e) k
  simp only [Pi.neg_apply] at e2
  exact_mod_cast e2

theorem sum_eq_of_det_complex_lem (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (c : Fin N → aux_sym_5046 N ℂ) (C : Fin N → aux_sym_5046 N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (h_step_4656 : ∀ x y : aux_sym_3583 N ℂ, (∑ a, x a • c a) * (∑ a, y a • c a) - (∑ a, y a • c a) * (∑ a, x a • c a) =
      ∑ a, ((∑ b, x b • c b) *ᵥ y) a • c a) (i j : Fin N) :
    C i * C j - C j * C i = ∑ k, C i k j • C k := by
  obtain ⟨h1, h2⟩ := eq_of_det_complex_lem_10 E hE
  have hinj : Function.Injective (fun M : aux_sym_5046 N ℤ => M.map (Int.cast : ℤ → ℂ)) :=
    Matrix.map_injective Int.cast_injective
  set aux_sym_2428 : Fin N → aux_sym_5046 N ℂ := fun i => (C i).map (Int.cast : ℤ → ℂ) with h_step_10688
  have hconj : ∀ i, aux_sym_2428 i = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hsum : ∀ y : aux_sym_3583 N ℂ, (∑ k, y k • aux_sym_2428 k) = E⁻¹ * (∑ a, (E *ᵥ y) a • c a) * E := by
    intro y
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have aux_sym_6589 : (∑ b, E b i • c b) *ᵥ (fun r => E r j) = E *ᵥ (fun k => aux_sym_2428 i k j) := by
    rw [← eq_of_complex_lem_202 E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, eq_of_complex_lem_202]
  apply hinj
  have hs : (∑ k, C i k j • C k).map (Int.cast : ℤ → ℂ) = ∑ k, aux_sym_2428 i k j • aux_sym_2428 k := by
    ext a b; rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]; push_cast; simp [h_step_10688]
  have hm : ∀ M M' : aux_sym_5046 N ℤ, (M * M').map (Int.cast : ℤ → ℂ) = M.map Int.cast * M'.map Int.cast :=
    fun M M' => Matrix.map_mul (f := Int.castRingHom ℂ)
  have hsub : ∀ M M' : aux_sym_5046 N ℤ, (M - M').map (Int.cast : ℤ → ℂ) = M.map Int.cast - M'.map Int.cast :=
    fun M M' => map_sub (Int.castRingHom ℂ).mapMatrix M M'
  simp only [hs]
  rw [hsub, hm, hm]
  change aux_sym_2428 i * aux_sym_2428 j - aux_sym_2428 j * aux_sym_2428 i = _
  rw [hsum (fun k => aux_sym_2428 i k j), ← aux_sym_6589]
  have hcol : ∀ i, (fun r => E r i) = E *ᵥ Pi.single i 1 := fun i => (eq_of_complex_lem_202 E i).symm
  rw [← h_step_4656 (fun r => E r i) (fun r => E r j), hconj i, hconj j]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul, ← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]

theorem eq_of_complex_lem_630 (E A : aux_sym_5046 N ℂ) (h1 : E⁻¹ * E = 1) (h2 : E * E⁻¹ = 1) (n : ℕ) :
    (E⁻¹ * A * E) ^ n = E⁻¹ * A ^ n * E := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, ih]
    calc E⁻¹ * A ^ n * E * (E⁻¹ * A * E) = E⁻¹ * A ^ n * (E * E⁻¹) * A * E := by
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [h2, Matrix.mul_one, pow_succ, Matrix.mul_assoc]

theorem trace_sum_of_complex_lem (c : Fin N → aux_sym_5046 N ℂ) (E : aux_sym_5046 N ℂ) (i j : Fin N) :
    ((∑ a, E a i • c a) * (∑ a, E a j • c a)).trace =
      (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem trace_complex_eq_of_det_lem (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (c : Fin N → aux_sym_5046 N ℂ) (C : Fin N → aux_sym_5046 N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ)) (i j : Fin N) :
    ((((C i * C j).trace : ℤ)) : ℂ) = (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  obtain ⟨h1, h2⟩ := eq_of_det_complex_lem_10 E hE
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← trace_sum_of_complex_lem]
  have : (((C i * C j).trace : ℤ) : ℂ) = ((C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ)).trace := by
    have hm : (C i * C j).map (Int.cast : ℤ → ℂ) = (C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    rw [← hm]
    simp [Matrix.trace, Matrix.diag]
  rw [this, hconj i, hconj j]
  calc (E⁻¹ * (∑ a, E a i • c a) * E * (E⁻¹ * (∑ a, E a j • c a) * E)).trace
      = (E⁻¹ * ((∑ a, E a i • c a) * (∑ a, E a j • c a) * E)).trace := by
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

end

section
variable {N : ℕ}
theorem sum_of_complex_lem_9 (c : Fin N → aux_sym_5046 N ℂ) (x y : aux_sym_3583 N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ i, ∑ j, (x i * y j) • (c i * c j - c j * c i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem sum_eq_of_complex_lem_34 (c : Fin N → aux_sym_5046 N ℂ) (x y : aux_sym_3583 N ℂ) :
    (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) = ∑ i, ∑ j, (x i * y j) • ∑ k, c i k j • c k := by
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  calc _ = ∑ j, ∑ k, ∑ i, (x i * c i k j * y j) • c k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (x i * c i k j * y j) • c k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring_nf

theorem sum_of_complex_lem_11 (c : Fin N → aux_sym_5046 N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (x y : aux_sym_3583 N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k := by
  rw [sum_of_complex_lem_9, sum_eq_of_complex_lem_34]; simp only [hj]

theorem sum_eq_of_complex_lem_39 (c : Fin N → aux_sym_5046 N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x y : aux_sym_3583 N ℂ) :
    (∑ i, x i • c i) *ᵥ y = -((∑ i, y i • c i) *ᵥ x) := by
  funext k
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.neg_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha j i k]; ring

theorem sum_eq_of_complex_lem_36 (c : Fin N → aux_sym_5046 N ℂ) (E : aux_sym_5046 N ℂ) (y : aux_sym_3583 N ℂ) :
    (∑ k, (E *ᵥ y) k • c k) = ∑ i, y i • ∑ k, E k i • c k := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
end

section
variable {N : ℕ}
theorem submodule_mem_lem_38 (C : aux_sym_5046 N ℤ) (j : Fin N) (h : ∀ k, k ≠ j → C k j = 0) :
    C *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨C j j, ?_⟩
  funext k
  rw [aux_eq_lem_2591]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, h k hk]

theorem aux_eq_lem_289 (M : aux_sym_5046 N ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp

theorem of_det_complex_lem_4 (E : aux_sym_5046 N ℂ) (hE : IsUnit E.det) : IsUnit E⁻¹ :=
  (Matrix.isUnit_nonsing_inv_iff).mpr ((Matrix.isUnit_iff_isUnit_det E).mpr hE)

theorem eq_zero_of_det_complex_lem_4 (E A : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (C : aux_sym_5046 N ℤ) (hA : C.map (Int.cast : ℤ → ℂ) = E⁻¹ * A * E)
    (h3 : A ^ 3 = 0) : C ^ 3 = 0 := by
  obtain ⟨h1, h2⟩ := eq_of_det_complex_lem_10 E hE
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℂ)) Int.cast_injective
  have hp : (C ^ 3).map (Int.cast : ℤ → ℂ) = (C.map (Int.cast : ℤ → ℂ)) ^ 3 :=
    map_pow (Int.castRingHom ℂ).mapMatrix C 3
  simp only
  rw [hp, hA, eq_of_complex_lem_630 E _ h1 h2, h3]
  simp

theorem det_ne_zero_of_complex_lem (E K : aux_sym_5046 N ℂ) (hE : IsUnit E.det) (hK : K.det ≠ 0) (M : aux_sym_5046 N ℚ)
    (hM : M.map (Rat.cast : ℚ → ℂ) = Eᵀ * K * E) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Rat.castHom ℂ) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at this
  change (M.map (Rat.cast : ℚ → ℂ)).det = 0 at this
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  have h_step_4308 : E.det ≠ 0 := hE.ne_zero
  exact hK (by simpa [h_step_4308] using this)
end

section
variable {N : ℕ}
theorem sum_eq_of_complex_lem_80 (c : Fin N → aux_sym_5046 N ℂ) (x y z : aux_sym_3583 N ℂ) :
    (∑ i, (x i + y i) • c i) *ᵥ z = (∑ i, x i • c i) *ᵥ z + (∑ i, y i • c i) *ᵥ z := by
  simp only [add_smul, Finset.sum_add_distrib]; rw [Matrix.add_mulVec]

theorem sum_eq_zero_of_complex_lem_6 (c : Fin N → aux_sym_5046 N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x : aux_sym_3583 N ℂ) :
    (∑ i, x i • c i) *ᵥ x = 0 := by
  have e := sum_eq_of_complex_lem_39 c ha x x
  have : (2 : ℂ) • ((∑ i, x i • c i) *ᵥ x) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem sum_of_complex_lem_26 (c : Fin N → aux_sym_5046 N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (x y z : aux_sym_3583 N ℂ) : (∑ i, x i • c i) *ᵥ ((∑ i, y i • c i) *ᵥ z) =
      (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) *ᵥ z + (∑ i, y i • c i) *ᵥ ((∑ i, x i • c i) *ᵥ z) := by
  rw [← sum_of_complex_lem_11 c hj, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

theorem sum_eq_of_complex_lem_61 (c : Fin N → aux_sym_5046 N ℂ) (t : ℂ) (x y : aux_sym_3583 N ℂ) :
    (∑ i, x i • c i) *ᵥ (t • y) = t • ((∑ i, x i • c i) *ᵥ y) := Matrix.mulVec_smul _ _ _

def complexDef_475 (_c : Fin N → aux_sym_5046 N ℂ) : Type := Fin N → ℂ

variable (c : Fin N → aux_sym_5046 N ℂ)
instance complexDef_475.h_step_29180 : AddCommGroup (complexDef_475 c) := inferInstanceAs (AddCommGroup (Fin N → ℂ))
instance complexDef_475.aux_lem_87 : Module ℂ (complexDef_475 c) := inferInstanceAs (Module ℂ (Fin N → ℂ))
instance complexDef_475.aux_decl_204 : FiniteDimensional ℂ (complexDef_475 c) := inferInstanceAs (FiniteDimensional ℂ (Fin N → ℂ))

variable {c}
@[reducible] def matrixSumDef_16 (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) : LieRing (complexDef_475 c) where
  bracket x y := (∑ i, x i • c i) *ᵥ y
  add_lie x y z := sum_eq_of_complex_lem_80 c x y z
  lie_add _ _ _ := Matrix.mulVec_add _ _ _
  lie_self x := sum_eq_zero_of_complex_lem_6 c ha x
  leibniz_lie x y z := sum_of_complex_lem_26 c hj x y z

@[reducible] def complexSumDef_46 (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) :
    @LieAlgebra ℂ (complexDef_475 c) _ (matrixSumDef_16 ha hj) :=
  @LieAlgebra.mk ℂ (complexDef_475 c) _ (matrixSumDef_16 ha hj) (complexDef_475.aux_lem_87 c) (fun t x y => sum_eq_of_complex_lem_61 c t x y)
end

section
variable {N : ℕ} {c : Fin N → aux_sym_5046 N ℂ}
theorem trace_sum_eq_of_complex_lem_2 (c : Fin N → aux_sym_5046 N ℂ) (x y : aux_sym_3583 N ℂ) :
    ((∑ a, x a • c a) * (∑ b, y b • c b)).trace = x ⬝ᵥ ((of fun a b => (c a * c b).trace) *ᵥ y) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, dotProduct, mulVec, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem eq_zero_of_det_complex_lem_3 (K : aux_sym_5046 N ℂ) (hu : IsUnit K.det) (x : aux_sym_3583 N ℂ) (h : K *ᵥ x = 0) : x = 0 := by
  have : x = (K⁻¹ * K) *ᵥ x := by rw [nonsing_inv_mul K hu, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem eq_zero_of_complex_lem_39 (v : aux_sym_3583 N ℂ) (h : ∀ k, (Pi.single k 1 : aux_sym_3583 N ℂ) ⬝ᵥ v = 0) : v = 0 := by
  funext k; simpa [dotProduct, Pi.single_apply] using h k

theorem complex_of_det_trace_lem (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (hK : (of fun i j => (c i * c j).trace).det ≠ 0) :
    @LieAlgebra.IsKilling ℂ (complexDef_475 c) _ (matrixSumDef_16 ha hj) (complexSumDef_46 ha hj) := by
  let _ := matrixSumDef_16 ha hj
  let _ := complexSumDef_46 ha hj
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  set K : aux_sym_5046 N ℂ := of fun a b => (c a * c b).trace with h_step_23840
  have hkf : ∀ y : complexDef_475 c, killingForm ℂ (complexDef_475 c) y x = (y : Fin N → ℂ) ⬝ᵥ (K *ᵥ (x : Fin N → ℂ)) := by
    intro y
    rw [killingForm_apply_apply]
    have aux_sym_5060 : (LieAlgebra.ad ℂ (complexDef_475 c) y ∘ₗ LieAlgebra.ad ℂ (complexDef_475 c) x) =
        (show complexDef_475 c →ₗ[ℂ] complexDef_475 c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) := by
      refine LinearMap.ext fun z => ?_
      exact Matrix.mulVec_mulVec (m := Fin N) (n := Fin N) (o := Fin N) (show Fin N → ℂ from z)
        (∑ a, y a • c a) (∑ a, x a • c a)
    rw [aux_sym_5060]
    have ht : LinearMap.trace ℂ (complexDef_475 c) (show complexDef_475 c →ₗ[ℂ] complexDef_475 c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) =
        LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' ((∑ a, y a • c a) * (∑ a, x a • c a))) := rfl
    rw [ht, Matrix.trace_toLin'_eq]
    exact trace_sum_eq_of_complex_lem_2 c y x
  have hKx : K *ᵥ (x : Fin N → ℂ) = 0 :=
    eq_zero_of_complex_lem_39 _ fun k => (hkf (Pi.single k 1 : Fin N → ℂ)).symm.trans (hx _ (LieSubmodule.mem_top _))
  rw [LieSubmodule.mem_bot]
  exact eq_zero_of_det_complex_lem_3 K (isUnit_iff_ne_zero.mpr hK) x hKx
end

section
variable {N : ℕ}
theorem aux_lt_lem_889 {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem complex_sum_iff_lem_3 (c : Fin N → aux_sym_5046 N ℂ) (E : aux_sym_5046 N ℂ) (aux_sym_2031 : Fin N → aux_sym_5046 N ℚ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (aux_sym_2031 i).map (Rat.cast : ℚ → ℂ)) :
    ∃ (D : ℕ) (aux_sym_3535 : Fin N → aux_sym_5046 N ℤ), 0 < D ∧ (∀ i k j, aux_sym_3535 i k j = 0 ↔ aux_sym_2031 i k j = 0) ∧
      ∀ i, (∑ a, ((D : ℂ) • E) a i • c a) * ((D : ℂ) • E) = ((D : ℂ) • E) * (aux_sym_3535 i).map (Int.cast : ℤ → ℂ) := by
  obtain ⟨D, hD, hz⟩ := aux_lt_lem_889 (fun t : Fin N × Fin N × Fin N => aux_sym_2031 t.1 t.2.1 t.2.2)
  choose z hz using hz
  refine ⟨D, fun i => Matrix.of fun k j => z (i, k, j), hD, fun i k j => ?_, fun i => ?_⟩
  · have e := hz (i, k, j)
    simp only at e
    simp only [Matrix.of_apply]
    constructor
    · intro h0; rw [h0] at e; simp at e
      rcases e with e | e
      · exact absurd e (by exact_mod_cast hD.ne')
      · exact e
    · intro h0; rw [h0] at e; simp at e; exact_mod_cast e.symm
  · have aux_sym_5060 : (Matrix.of fun k j => z (i, k, j)).map (Int.cast : ℤ → ℂ) = (D : ℂ) • (aux_sym_2031 i).map (Rat.cast : ℚ → ℂ) := by
      ext k j
      have e := congrArg (Rat.cast : ℚ → ℂ) (hz (i, k, j))
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at e
      simp [e]
    rw [aux_sym_5060]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, hb i]
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
theorem complex_iff_lem_71 (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) (y : L) :
    y ∈ LieSubalgebra.engel ℂ h ↔ ⁅h, y⁆ = 0 := by
  rw [LieSubalgebra.mem_engel_iff]
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n : ℕ, ∀ y : L, (LieAlgebra.ad ℂ L h ^ (n + 1)) y = 0 → ⁅h, y⁆ = 0 := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        have : (LieAlgebra.ad ℂ L h ^ (n + 1)) ⁅h, y⁆ = 0 := by
          rw [pow_succ, Module.End.mul_apply] at hy
          simpa using hy
        exact hs y (ih _ this)
    cases n with
    | zero => simp at hn; subst hn; simp
    | succ n => exact key n y hn
  · intro hy; exact ⟨1, by simpa using hy⟩

theorem complex_mem_lem_20 (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ h ∈ H := by
  set Z := LieSubalgebra.engel ℂ h with h_step_28647
  have aux_sym_5944 : ∀ y, y ∈ Z ↔ ⁅h, y⁆ = 0 := complex_iff_lem_71 h hs
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ Z
  set H' : LieSubalgebra ℂ Z := LieSubalgebra.engel ℂ x with h_step_47210
  have hinj : Function.Injective (Z.incl : Z →ₗ⁅ℂ⁆ L) := Subtype.val_injective
  set H : LieSubalgebra ℂ L := H'.map Z.incl with h_step_41540
  have h_step_34674 : ∀ w : L, w ∈ H ↔ ∃ hw : w ∈ Z, (⟨w, hw⟩ : Z) ∈ H' := by
    intro w
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨v, aux_sym_6589, rfl⟩; exact ⟨v.2, aux_sym_6589⟩
    · rintro ⟨hw, hw'⟩; exact ⟨⟨w, hw⟩, hw', rfl⟩
  have h_step_53240 : h ∈ Z := LieSubalgebra.self_mem_engel ℂ h
  have h_step_30534 : (⟨h, h_step_53240⟩ : Z) ∈ H' := by
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w _
    have : ⁅(⟨h, h_step_53240⟩ : Z), w⁆ = 0 := by
      apply Subtype.ext
      exact (aux_sym_5944 w.1).mp w.2
    rw [this]; exact H'.zero_mem
  refine ⟨H, ⟨?_, ?_⟩, (h_step_34674 h).mpr ⟨h_step_53240, h_step_30534⟩⟩
  · exact (LieEquiv.nilpotent_iff_equiv_nilpotent (LieSubalgebra.equivMapOfInjective _ H' hinj)).mp hx.nilpotent
  · refine le_antisymm ?_ (LieSubalgebra.le_normalizer H)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hyh : ⁅y, h⁆ ∈ H := hy h ((h_step_34674 h).mpr ⟨h_step_53240, h_step_30534⟩)
    obtain ⟨h_step_880, _⟩ := (h_step_34674 _).mp hyh
    have h_step_38787 : y ∈ Z := by
      rw [aux_sym_5944]
      apply hs
      have := (aux_sym_5944 _).mp h_step_880
      rw [← lie_skew y h, lie_neg, neg_eq_zero] at this
      exact this
    rw [h_step_34674]
    refine ⟨h_step_38787, ?_⟩
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w hw
    have aux_sym_5848 : (w : L) ∈ H := (h_step_34674 w).mpr ⟨w.2, hw⟩
    obtain ⟨hb, hb'⟩ := (h_step_34674 _).mp (hy w aux_sym_5848)
    exact hb'
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem aux_sym_9329 {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieAlgebra.IsKilling ℂ L]
    (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (α : LieModule.Weight ℂ H L) : α h = 0 ∨ α h = 1 ∨ α h = -1 := by
  obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
  have hx' : x ∈ LieAlgebra.rootSpace H α := hx
  have e1 : ∀ k : H, ⁅(k : L), x⁆ = α k • x := fun k => by
    have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx' k
    simpa using this
  have e := h3 x
  simp only [e1 h, lie_smul, smul_smul] at e
  have : (α h * α h * α h - α h) • x = 0 := by rw [sub_smul, e, sub_self]
  have hc : α h * α h * α h - α h = 0 := (smul_eq_zero.mp this).resolve_right hx0
  have : α h * (α h - 1) * (α h + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
end

section
variable {N : ℕ} {c : Fin N → aux_sym_5046 N ℂ}
theorem eq_zero_of_complex_lem_140 (A : aux_sym_5046 N ℂ) (hA : A ^ 3 = A) (y : aux_sym_3583 N ℂ) (hy : A *ᵥ (A *ᵥ y) = 0) : A *ᵥ y = 0 := by
  rw [← hA, pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem complex_mem_of_sum_lem_2 (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (h : aux_sym_3583 N ℂ)
    (h3 : (∑ i, h i • c i) ^ 3 = ∑ i, h i • c i) :
    ∃ H : @LieSubalgebra ℂ (complexDef_475 c) _ (matrixSumDef_16 ha hj) (complexSumDef_46 ha hj),
      @LieSubalgebra.IsCartanSubalgebra ℂ (complexDef_475 c) _ (matrixSumDef_16 ha hj) (complexSumDef_46 ha hj) H ∧
      (show complexDef_475 c from h) ∈ H := by
  let _ := matrixSumDef_16 ha hj
  let _ := complexSumDef_46 ha hj
  exact complex_mem_lem_20 (L := complexDef_475 c) h fun y hy => eq_zero_of_complex_lem_140 _ h3 y hy
end

section
variable {N : ℕ}
theorem matrix_complex_of_sum_lem {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → aux_sym_3583 N ℂ) (A : aux_sym_5046 N ℂ) (C : ι → ι → ℚ)
    (aux_sym_6589 : ∀ j, A *ᵥ v j = ∑ k, ((C k j : ℚ) : ℂ) • v k) :
    A * (Matrix.of fun r a => v (e a) r) =
      (Matrix.of fun r a => v (e a) r) * (Matrix.of fun k j => C (e k) (e j)).map (Rat.cast : ℚ → ℂ) := by
  ext r j
  have := congrFun (aux_sym_6589 (e j)) r
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  rw [this, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matrix_det_of_lin_indep_lem {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → aux_sym_3583 N ℂ) (aux_sym_6589 : LinearIndependent ℂ v) :
    IsUnit (Matrix.of fun r a => v (e a) r).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact aux_sym_6589.comp e e.injective
end

section
variable {N : ℕ}
theorem matrix_eq_of_complex_lem_22 {ι : Type} (e : Fin N ≃ ι) (v : ι → aux_sym_3583 N ℂ) (A : aux_sym_5046 N ℂ) (d : ι → ℂ)
    (aux_sym_6589 : ∀ i, A *ᵥ v i = d i • v i) :
    A * (Matrix.of fun r a => v (e a) r) = (Matrix.of fun r a => v (e a) r) * diagonal (fun a => d (e a)) := by
  ext r a
  have := congrFun (aux_sym_6589 (e a)) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, this]
  ring

theorem finset_card_eq_lem_42 {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun a₁ _ a₂ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, by simp⟩
end

section
variable {ι K M N' : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N'] [Module K N']
  {P : RootPairing ι K M N'} (b : P.Base)

theorem eq_of_sum_lem_32 (f g : b.support → ℤ)
    (h : ∑ j : b.support, f j • P.root j = ∑ j : b.support, g j • P.root j) : f = g := by
  have hli : LinearIndependent K (fun j : b.support => P.root j) := b.linearIndepOn_root
  have := Fintype.linearIndependent_iff.mp hli (fun j => ((f j - g j : ℤ) : K)) (by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    rw [h, sub_self])
  funext j
  have hj := this j
  exact_mod_cast sub_eq_zero.mp (by exact_mod_cast hj)

noncomputable def auxDef_2430 (i : ι) : b.support → ℤ := fun j => (b.exists_root_eq_sum_int i).choose j

theorem sum_eq_lem_734 (i : ι) : P.root i = ∑ j : b.support, auxDef_2430 b i j • P.root j := by
  obtain ⟨-, -, h⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rw [h]
  exact (Finset.sum_coe_sort b.support (fun j => (b.exists_root_eq_sum_int i).choose j • P.root j)).symm

theorem aux_sym_2131 (i : ι) : (∀ j, 0 ≤ auxDef_2430 b i j) ∨ (∀ j, auxDef_2430 b i j ≤ 0) := by
  obtain ⟨-, h, -⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rcases h with h | h
  · exact Or.inl fun j => h.le j
  · exact Or.inr fun j => h.le j

theorem aux_eq_lem_14570 {i j k : ι} (h : P.root k = P.root i + P.root j) :
    auxDef_2430 b k = auxDef_2430 b i + auxDef_2430 b j := by
  apply eq_of_sum_lem_32 b
  rw [← sum_eq_lem_734, h, sum_eq_lem_734 b i, sum_eq_lem_734 b j, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem aux_eq_lem_10062 [DecidableEq ι] (i : b.support) : auxDef_2430 b i = Pi.single i 1 := by
  apply eq_of_sum_lem_32 b
  rw [← sum_eq_lem_734]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem aux_eq_lem_14242 {i j : ι} (h : auxDef_2430 b i = auxDef_2430 b j) : i = j := by
  apply P.root.injective
  rw [sum_eq_lem_734 b i, sum_eq_lem_734 b j, h]

theorem aux_ne_zero_lem_186 (i : ι) [NeZero (2 : K)] : auxDef_2430 b i ≠ 0 := by
  intro h0
  have := sum_eq_lem_734 b i
  rw [h0] at this
  simp at this
  exact P.ne_zero i this
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

abbrev auxDef_4420 : Type := ↥(LieSubalgebra.root (H := H))

variable {H} (b : (LieAlgebra.IsKilling.rootSystem H).Base)

def complexDef_351 : (b.support ⊕ auxDef_4420 H) → (H → ℂ) := Sum.elim (fun _ => 0) (fun α => (α.1 : H → ℂ))

theorem complex_eq_lem_60 (α : auxDef_4420 H) (x : H) :
    (LieAlgebra.IsKilling.rootSystem H).root α x = (α.1 : H → ℂ) x := by
  rw [LieAlgebra.IsKilling.rootSystem_root_apply]; rfl

theorem eq_of_complex_lem_704 {α β : auxDef_4420 H} (h : (β.1 : H → ℂ) = -(α.1 : H → ℂ)) :
    auxDef_2430 b β = -auxDef_2430 b α := by
  apply eq_of_sum_lem_32 b
  rw [← sum_eq_lem_734]
  have e : (LieAlgebra.IsKilling.rootSystem H).root β = -(LieAlgebra.IsKilling.rootSystem H).root α := by
    ext x; rw [complex_eq_lem_60, LinearMap.neg_apply, complex_eq_lem_60, h]; rfl
  rw [e, sum_eq_lem_734 b α, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_smul]

theorem eq_of_complex_lem_83 {α β γ : auxDef_4420 H} (h : (γ.1 : H → ℂ) = (α.1 : H → ℂ) + (β.1 : H → ℂ)) :
    auxDef_2430 b γ = auxDef_2430 b α + auxDef_2430 b β := by
  apply aux_eq_lem_14570 b
  ext x; rw [complex_eq_lem_60, LinearMap.add_apply, complex_eq_lem_60, complex_eq_lem_60, h]; rfl

theorem aux_sym_10517 {α β : auxDef_4420 H} (h : (α.1 : H → ℂ) = (β.1 : H → ℂ)) : α = β := by
  apply Subtype.ext
  exact LieModule.Weight.ext fun x => congrFun h x

theorem complex_ne_zero_lem_75 (α : auxDef_4420 H) : (α.1 : H → ℂ) ≠ 0 := by
  intro h0
  have := (Finset.mem_filter.mp α.2).2
  exact this h0
def auxDef_11983 : (b.support ⊕ auxDef_4420 H) → b.support → ℤ := Sum.elim (fun _ => 0) (auxDef_2430 b)

variable (v : Module.Basis (b.support ⊕ auxDef_4420 H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (aux_sym_3543 : ∀ α : auxDef_4420 H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 aux_sym_3543

theorem aux_mem_lem_1103 (x) : v x ∈ genWeightSpace L (complexDef_351 b x) := by
  rcases x with i | α
  · rw [hv1]
    change _ ∈ LieAlgebra.rootSpace H 0
    rw [LieAlgebra.rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  · exact aux_sym_3543 α

omit hv1 aux_sym_3543 in
theorem eq_zero_of_complex_sum_lem (a : (b.support ⊕ auxDef_4420 H) → ℂ) (y) (c : ℂ)
    (h : ∑ z, a z • v z = c • v y) : ∀ z, z ≠ y → a z = 0 := by
  classical
  have := Fintype.linearIndependent_iff.mp v.linearIndependent (fun z => a z - if z = y then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, h, sub_self])
  intro z hz
  simpa [hz] using this z

theorem ne_zero_of_complex_sum_lem (χ : H → ℂ) (a : (b.support ⊕ auxDef_4420 H) → ℂ) (hu : ∑ z, a z • v z ∈ genWeightSpace L χ) :
    ∀ z, a z ≠ 0 → complexDef_351 b z = χ := by
  classical
  set T := ∑ z, (if complexDef_351 b z = χ then 0 else a z) • v z with hT
  set S := ∑ z, (if complexDef_351 b z = χ then a z else 0) • v z with hS
  have hST : ∑ z, a z • v z = S + T := by
    rw [hS, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have h_step_50624 : S ∈ genWeightSpace L χ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · rw [← hz]; exact SMulMemClass.smul_mem _ (aux_mem_lem_1103 b v hv1 aux_sym_3543 z)
    · simp
  have aux_sym_9572 : T ∈ genWeightSpace L χ := by
    have : T = ∑ z, a z • v z - S := by rw [hST]; abel
    rw [this]; exact sub_mem hu h_step_50624
  have aux_sym_10464 : T ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · simp
    · exact LieSubmodule.mem_iSup_of_mem (complexDef_351 b z) (LieSubmodule.mem_iSup_of_mem hz
        (SMulMemClass.smul_mem _ (aux_mem_lem_1103 b v hv1 aux_sym_3543 z)))
  have aux_sym_4786 : T = 0 := by
    have hd := LieModule.iSupIndep_genWeightSpace ℂ H L χ
    have : T ∈ genWeightSpace L χ ⊓ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := ⟨aux_sym_9572, aux_sym_10464⟩
    exact (LieSubmodule.mem_bot _).mp (hd.le_bot this)
  have hz := Fintype.linearIndependent_iff.mp v.linearIndependent _ (hT.symm.trans aux_sym_4786)
  intro z h_step_18726
  by_contra aux_sym_8036
  have := hz z
  simp [aux_sym_8036] at this
  exact h_step_18726 this

theorem aux_sym_6557 (C : (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (aux_sym_8036 : C x z y ≠ 0) :
    auxDef_11983 b z = auxDef_11983 b x + auxDef_11983 b y := by
  have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace (aux_mem_lem_1103 b v hv1 aux_sym_3543 x) (aux_mem_lem_1103 b v hv1 aux_sym_3543 y)
  rw [hC] at hm
  have e := ne_zero_of_complex_sum_lem b v hv1 aux_sym_3543 _ _ hm z (by exact_mod_cast aux_sym_8036)
  rcases x with i | α <;> rcases y with j | β <;> rcases z with k | γ <;>
    simp only [complexDef_351, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero] at e <;>
    simp only [auxDef_11983, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero]
  · exact absurd e (complex_ne_zero_lem_75 γ)
  · exact absurd e.symm (complex_ne_zero_lem_75 β)
  · rw [aux_sym_10517 e]
  · exact absurd e.symm (complex_ne_zero_lem_75 α)
  · rw [aux_sym_10517 e]
  · have : (β.1 : H → ℂ) = -(α.1 : H → ℂ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [eq_of_complex_lem_704 b this]; simp
  · exact eq_of_complex_lem_83 b e
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base)

theorem aux_eq_lem_4747 (x) (h : auxDef_11983 b x = 0) : ∃ i, x = Sum.inl i := by
  rcases x with i | α
  · exact ⟨i, rfl⟩
  · exact absurd h (aux_ne_zero_lem_186 b α)

theorem aux_eq_lem_14571 (x y) (h : auxDef_11983 b x = auxDef_11983 b y) (h0 : auxDef_11983 b x ≠ 0) : x = y := by
  rcases x with i | α <;> rcases y with j | β
  · exact absurd rfl h0
  · exact absurd h.symm (aux_ne_zero_lem_186 b β)
  · exact absurd h (aux_ne_zero_lem_186 b α)
  · rw [aux_eq_lem_14242 b h]

theorem aux_sym_1802 (x) : 0 ≤ auxDef_11983 b x ∨ auxDef_11983 b x ≤ 0 := by
  rcases x with i | α
  · exact Or.inl le_rfl
  · rcases aux_sym_2131 b α with h | h
    · exact Or.inl fun j => h j
    · exact Or.inr fun j => h j

open Classical in
theorem aux_eq_lem_12506 (k : b.support) : auxDef_11983 b (Sum.inr k.1) = Pi.single k 1 := aux_eq_lem_10062 b k

theorem finset_card_eq_zero_lem_12 [DecidablePred fun x : b.support ⊕ auxDef_4420 H => auxDef_11983 b x = 0] :
    (Finset.univ.filter fun x : b.support ⊕ auxDef_4420 H => auxDef_11983 b x = 0).card = Fintype.card b.support := by
  have : (Finset.univ.filter fun x : b.support ⊕ auxDef_4420 H => auxDef_11983 b x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with i | α
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq]
      exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact aux_ne_zero_lem_186 b α
  rw [this, Finset.card_map, Finset.card_univ]

theorem aux_eq_zero_lem_1180 (i j : b.support) :
    ⁅(((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L), (((LieAlgebra.IsKilling.rootSystem H).coroot j : H) : L)⁆ = 0 := by
  rw [← LieSubalgebra.coe_bracket, trivial_lie_zero]; rfl

variable (v : Module.Basis (b.support ⊕ auxDef_4420 H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (aux_sym_3543 : ∀ α : auxDef_4420 H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 aux_sym_3543

theorem aux_eq_lem_15425 (k : H) (y) : ⁅(k : L), v y⁆ = complexDef_351 b y k • v y := by
  rcases y with j | β
  · simp only [complexDef_351, Sum.elim_inl, zero_smul]
    rw [hv1, ← LieSubalgebra.coe_bracket, trivial_lie_zero]
    simp
  · have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (aux_sym_3543 β) k
    simpa [complexDef_351] using this

theorem eq_zero_of_complex_sum_lem_3 (C : (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (hx : auxDef_11983 b x = 0) (hzy : z ≠ y) :
    C x z y = 0 := by
  obtain ⟨i, rfl⟩ := aux_eq_lem_4747 b x hx
  have key := aux_eq_lem_15425 b v hv1 aux_sym_3543 ((LieAlgebra.IsKilling.rootSystem H).coroot i) y
  rw [← hv1, hC] at key
  have := eq_zero_of_complex_sum_lem b v (fun z => ((C (Sum.inl i) z y : ℚ) : ℂ)) y _ key z hzy
  exact_mod_cast this

theorem complex_eq_lem_590 (k : H) (n : b.support → ℤ) (hn : ∀ j : b.support, ((j.1).1 : H → ℂ) k = n j) (x) :
    ⁅(k : L), v x⁆ = (((-(auxDef_11983 b x ⬝ᵥ (-n))) : ℤ) : ℂ) • v x := by
  rw [aux_eq_lem_15425 b v hv1 aux_sym_3543]
  congr 1
  rcases x with i | α
  · simp [complexDef_351, auxDef_11983]
  · simp only [complexDef_351, Sum.elim_inr, auxDef_11983]
    have e : (α.1 : H → ℂ) k = (∑ j : b.support, auxDef_2430 b α j • (LieAlgebra.IsKilling.rootSystem H).root j) k := by
      rw [← complex_eq_lem_60, ← sum_eq_lem_734]
    rw [e, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, complex_eq_lem_60, hn, zsmul_eq_mul, dotProduct, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_neg, Int.cast_sum, Int.cast_mul]
end

section
variable {N : ℕ}
theorem eq_of_complex_lem_673 (A : aux_sym_5046 N ℂ) (hA : A ^ 3 = A) (y : aux_sym_3583 N ℂ) : A *ᵥ (A *ᵥ (A *ᵥ y)) = A *ᵥ y := by
  have : A * A * A = A := by rw [← pow_two, ← pow_succ, hA]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]

theorem eq_zero_of_complex_lem_139 (M : aux_sym_5046 N ℂ) (h : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [eq_of_complex_lem_202] at this
  simpa using this

theorem eq_zero_of_complex_lem_7 (A : aux_sym_5046 N ℂ) (h : ∀ y, A *ᵥ (A *ᵥ (A *ᵥ y)) = 0) : A ^ 3 = 0 := by
  apply eq_zero_of_complex_lem_139
  intro y
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact h y
end

def complexSumDef_25 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base),
  ∃ (v : Module.Basis (b.support ⊕ auxDef_4420 H) ℂ L)
    (C : (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → (b.support ⊕ auxDef_4420 H) → ℚ),
    (∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L)) ∧
    (∀ α : auxDef_4420 H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ)) ∧
    ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z

def complexDef_38 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ (α : auxDef_4420 H) (x : L), x ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ) → ∀ y : L, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0

section
variable {N : ℕ}
theorem aux_eq_lem_4469 (L : MatrixSumStruct N) (R : Type) [CommRing R] (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  unfold ad
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h
end

theorem aux_lem_28004 (h_step_20283 : detTraceComplexDef_2) : detTraceComplexDef_3 := by
  intro N c h hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, aux_sym_3753, h_step_6688, h_step_32201, hbase, hrank, hh⟩ := h_step_20283 N c h hc hK h3 hz
  obtain ⟨h1, h2⟩ := eq_of_det_complex_lem_10 E hE
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ) := hb
  have hanti : ∀ i j, (∑ a, E a i • c a) *ᵥ (fun r => E r j) = -((∑ a, E a j • c a) *ᵥ (fun r => E r i)) :=
    fun i j => sum_eq_of_complex_lem_39 c hc.1 _ _
  have halt := eq_of_det_complex_lem_5 E hE (fun i => ∑ a, E a i • c a) C hb' hanti
  have h_step_4656 := sum_eq_of_det_complex_lem E hE c C hb' (sum_of_complex_lem_11 c hc.2)
  let L : MatrixSumStruct N := ⟨C, halt, h_step_4656⟩
  have h_step_47782 : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
    intro i j hi
    rw [aux_eq_lem_4469, aux_eq_lem_289]
    exact submodule_mem_lem_38 (C i) j fun k hk => h_step_6688 i j k hi hk
  let H : aux_sym_7836.AuxNs4060 N l := ⟨L, wt, hgr, aux_sym_3753, h_step_47782⟩
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb' i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have aux_sym_5150 : ∀ y, ad H.L ℂ y = E⁻¹ * aux_decl_296 c (E *ᵥ y) * E := by
    intro y
    show (∑ i, y i • (C i).map (Int.cast : ℤ → ℂ)) = E⁻¹ * (∑ k, (E *ᵥ y) k • c k) * E
    rw [sum_eq_of_complex_lem_36]
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨l, H, μ, E⁻¹, ⟨?_, ?_, hbase, hrank⟩, of_det_complex_lem_4 E hE, ?_, ?_⟩
  · refine det_ne_zero_of_complex_lem E _ hE hK _ ?_
    ext i j
    rw [← trace_complex_eq_of_det_lem E hE c C hb' i j]
    simp [aux_sym_9261]
    rfl
  · intro i hi
    rw [aux_eq_lem_4469, aux_eq_lem_289]
    exact eq_zero_of_det_complex_lem_4 E (∑ a, E a i • c a) hE (C i) (hconj i) (h_step_32201 i hi)
  · intro x
    rw [aux_sym_5150, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mul_assoc (E⁻¹ * aux_decl_296 c x) E E⁻¹, h2,
      Matrix.mul_one]
  · have := congrArg (fun M => E⁻¹ * M * E⁻¹) hh
    rw [← Matrix.mul_assoc E⁻¹ E, h1, Matrix.one_mul] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem aux_lem_26588 (hq : detTraceComplexDef) : detTraceComplexDef_2 := by
  intro N c h0 hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, aux_sym_3753, h_step_6688, h_step_32201, hbase, hrank, hh⟩ := hq N c h0 hc hK h3 hz
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Rat.cast : ℚ → ℂ) := hb
  obtain ⟨D, aux_sym_3535, hD, aux_sym_6647, hbz⟩ := complex_sum_iff_lem_3 c E C hb'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨l, (D : ℂ) • E, aux_sym_3535, wt, μ, ?_, hbz, ?_, aux_sym_3753, ?_, ?_, hbase, hrank, ?_⟩
  · rw [Matrix.det_smul]; exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD0)) hE
  · intro i j k h1; exact hgr i j k (fun h2 => h1 ((aux_sym_6647 i k j).mpr h2))
  · intro i j k hi hk; exact (aux_sym_6647 i k j).mpr (h_step_6688 i j k hi hk)
  · intro i hi
    have e : (∑ a, ((D : ℂ) • E) a i • c a) = (D : ℂ) • ∑ a, E a i • c a := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    have h_step_54981 : (∑ a, E a i • c a) ^ 3 = 0 := h_step_32201 i hi
    show (∑ a, ((D : ℂ) • E) a i • c a) ^ 3 = 0
    rw [e, smul_pow, h_step_54981, smul_zero]
  · rw [Matrix.mul_smul, hh, Matrix.smul_mul]

theorem aux_lem_32924 (hq : detTraceComplexDef) : detTraceComplexDef_3 := aux_lem_28004 (aux_lem_26588 hq)

theorem aux_lem_2840 (hI : detTraceLinIndepDef) : detTraceComplexDef := by
  intro N c h0 hc hK h3 hz
  obtain ⟨ι, _, l, v, C, wt, μ, hli, hcard, aux_sym_6589, hgr, aux_sym_3753, h_step_6688, h_step_32201, hbase, hrank, hh⟩ :=
    hI N c h0 hc hK h3 hz
  classical
  let e : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hcol : ∀ a, (fun r => (Matrix.of fun r a => v (e a) r) r a) = v (e a) := fun a => rfl
  refine ⟨l, Matrix.of fun r a => v (e a) r, fun a => Matrix.of fun k j => C (e a) (e k) (e j),
    fun a => wt (e a), μ, matrix_det_of_lin_indep_lem e v hli, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [hcol]
    exact matrix_complex_of_sum_lem e v (aux_decl_296 c (v (e a))) (C (e a)) (aux_sym_6589 (e a))
  · intro a j k h1; exact hgr (e a) (e j) (e k) h1
  · intro a b h1 h2; exact e.injective (aux_sym_3753 _ _ h1 h2)
  · intro a j k hi hk; exact h_step_6688 (e a) (e j) (e k) hi (fun h => hk (e.injective h))
  · intro a hi; rw [hcol]; exact h_step_32201 (e a) hi
  · intro k; obtain ⟨i, hi⟩ := hbase.1 k; exact ⟨e.symm i, by simpa using hi⟩
  · intro a; exact hbase.2 (e a)
  · convert (finset_card_eq_lem_42 e (fun i => wt i = 0)).trans hrank
  · exact matrix_eq_of_complex_lem_22 e v (aux_decl_296 c h0) (fun i => (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ)) hh

theorem aux_lem_4840 (hI : detTraceLinIndepDef) : detTraceComplexDef_3 := aux_lem_32924 (aux_lem_2840 hI)

set_option maxHeartbeats 1000000 in
theorem aux_lem_29242 (hA : complexSumDef_25) (hB : complexDef_38) : detTraceLinIndepDef := by
  intro N c h0 hc hK h3 hz
  letI := matrixSumDef_16 hc.1 hc.2
  letI := complexSumDef_46 hc.1 hc.2
  haveI := complex_of_det_trace_lem hc.1 hc.2 hK
  have h_step_54981 : (∑ i, h0 i • c i) ^ 3 = ∑ i, h0 i • c i := h3
  obtain ⟨H, hH, aux_sym_4586⟩ := complex_mem_of_sum_lem_2 hc.1 hc.2 h0 h_step_54981
  haveI := hH
  obtain ⟨b⟩ := RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  obtain ⟨v, C, hv1, aux_sym_3543, hC⟩ := hA (complexDef_475 c) H b
  let aux_sym_5270 : H := ⟨h0, aux_sym_4586⟩
  have h_step_6521 : ∀ y : complexDef_475 c, ⁅(aux_sym_5270 : complexDef_475 c), ⁅(aux_sym_5270 : complexDef_475 c), ⁅(aux_sym_5270 : complexDef_475 c), y⁆⁆⁆ = ⁅(aux_sym_5270 : complexDef_475 c), y⁆ :=
    fun y => eq_of_complex_lem_673 _ h_step_54981 y
  have aux_sym_1515 : ∀ j : b.support, ∃ n : ℤ, ((j.1).1 : H → ℂ) aux_sym_5270 = n := by
    intro j
    rcases aux_sym_9329 aux_sym_5270 h_step_6521 j.1.1 with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose n hn using aux_sym_1515
  have hinj : ∀ z : complexDef_475 c, (∀ y : complexDef_475 c, ⁅z, ⁅(aux_sym_5270 : complexDef_475 c), y⁆⁆ = 0) → z = 0 := by
    intro z hzy
    apply hz z
    apply eq_zero_of_complex_lem_139
    intro y
    rw [← Matrix.mulVec_mulVec]
    exact hzy y
  let s : Fin (Fintype.card b.support) ≃ b.support := (Fintype.equivFin b.support).symm
  have hwt : ∀ x y : b.support ⊕ auxDef_4420 H, (fun k => auxDef_11983 b x (s k)) = (fun k => auxDef_11983 b y (s k)) →
      auxDef_11983 b x = auxDef_11983 b y := by
    intro x y h; funext j; have := congrFun h (s.symm j); simpa using this
  refine ⟨b.support ⊕ auxDef_4420 H, inferInstance, Fintype.card b.support, fun x => v x, C,
    fun x k => auxDef_11983 b x (s k), fun k => -n (s k), v.linearIndependent, ?_, fun x y => hC x y, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Module.finrank_eq_card_basis v]; exact Module.finrank_fin_fun ℂ
  · intro x y z aux_sym_8036; funext k; simp [aux_sym_6557 b v hv1 aux_sym_3543 C hC x y z aux_sym_8036]
  · intro x y h1 h2
    apply aux_eq_lem_14571 b x y (hwt x y h1)
    intro h_step_51736; apply h2; funext k; simp [h_step_51736]
  · intro x y z hx hzy
    apply eq_zero_of_complex_sum_lem_3 b v hv1 aux_sym_3543 C hC x y z _ hzy
    funext j; have := congrFun hx (s.symm j); simpa using this
  · intro x hx
    rcases x with i | α
    · exact absurd (by funext k; rfl) hx
    · apply eq_zero_of_complex_lem_7
      intro y
      exact hB (complexDef_475 c) H aux_sym_5270 h_step_6521 hinj α (v (Sum.inr α)) (aux_sym_3543 α) y
  · intro k
    refine ⟨Sum.inr (s k).1, ?_⟩
    funext k'
    classical
    show auxDef_11983 b (Sum.inr (s k).1) (s k') = _
    rw [aux_eq_lem_12506 b (s k)]
    simp [Pi.single_apply, s.injective.eq_iff]
  · intro x
    rcases aux_sym_1802 b x with h | h
    · exact Or.inl fun k => by simpa using h (s k)
    · exact Or.inr fun k => by simpa using h (s k)
  · have : (Finset.univ.filter fun x : b.support ⊕ auxDef_4420 H => (fun k => auxDef_11983 b x (s k)) = 0) =
        (Finset.univ.filter fun x : b.support ⊕ auxDef_4420 H => auxDef_11983 b x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; funext j; have := congrFun h (s.symm j); simpa using this
      · intro h; funext k; simp [h]
    rw [this]
    convert finset_card_eq_zero_lem_12 b
  · intro x
    have e := complex_eq_lem_590 b v hv1 aux_sym_3543 aux_sym_5270 n hn x
    have hd : ((fun k => auxDef_11983 b x (s k)) ⬝ᵥ fun k => -n (s k)) = auxDef_11983 b x ⬝ᵥ (-n) := by
      simp only [dotProduct, Pi.neg_apply]
      exact Equiv.sum_comp s (fun j => auxDef_11983 b x j * -n j)
    rw [hd]
    exact e

theorem aux_lem_24489 (hA : complexSumDef_25) (hB : complexDef_38) : detTraceComplexDef_3 := aux_lem_4840 (aux_lem_29242 hA hB)

section
open LieAlgebra LieModule LieAlgebra.IsKilling

def complexDef_373 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ α β : Weight ℂ H L, α.IsNonZero → chainLength α β ≤ 2

theorem aux_lem_28239 (hG : complexDef_373) : complexDef_38 := by
  intro L _ _ _ _ H _ h h3 hinj α x hx y
  have hα : (α.1).IsNonZero := (Finset.mem_filter.mp α.2).2
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0 := by
    intro χ y hy
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hx
      (lie_mem_genWeightSpace_of_mem_genWeightSpace hx (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy))
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let β : Weight ℂ H L := ⟨χ, hχ⟩
    by_contra aux_sym_8036
    have aux_sym_2720 : rootSpace H ((3 : ℤ) • (α.1 : H → ℂ) + β) ≠ ⊥ := by
      intro h0
      have e : (α.1 : H → ℂ) + ((α.1 : H → ℂ) + ((α.1 : H → ℂ) + χ)) = (3 : ℤ) • (α.1 : H → ℂ) + β := by
        change _ = (3 : ℤ) • (α.1 : H → ℂ) + χ
        funext k; simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]; push_cast
        simp only [Pi.mul_apply, Pi.ofNat_apply]; ring
      rw [e] at hm
      change _ ∈ rootSpace H _ at hm
      rw [h0] at hm
      exact aux_sym_8036 ((LieSubmodule.mem_bot _).mp hm)
    rw [rootSpace_zsmul_add_ne_bot_iff α.1 β hα 3] at aux_sym_2720
    have h1 := chainTopCoeff_add_chainBotCoeff α.1 β
    have h2 := hG L H h h3 hinj α.1 β hα
    omega
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, lie_add, h₁, h₂, add_zero]
end

theorem aux_lem_12039 (hA : complexSumDef_25) (hG : complexDef_373) : detTraceComplexDef_3 := aux_lem_24489 hA (aux_lem_28239 hG)


section
open LieAlgebra LieModule LieAlgebra.IsKilling

def complexDef_575 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra], ∃ e : auxDef_4420 H → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : auxDef_4420 H, (γ.1 : H → ℂ) = α.1 + β.1 → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : auxDef_4420 H, (β.1 : H → ℂ) = -(α.1 : H → ℂ) → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem complex_sum_eq_lem_6 {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → L) (z0 : ι) (c : ℚ) :
    ∑ z, (((Pi.single z0 c : ι → ℚ) z : ℚ) : ℂ) • w z = (c : ℂ) • w z0 := by
  rw [Finset.sum_eq_single z0]
  · simp
  · intro z _ hz; simp [Pi.single_apply, hz]
  · simp

theorem complex_sum_exists_lem_10 (b : (LieAlgebra.IsKilling.rootSystem H).Base) (α : auxDef_4420 H) :
    ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) =
      ((coroot α.1 : H) : L) := by
  have h1 := b.coroot_mem_span_int α
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [← rootSystem_coroot_apply, ← hc]
  simp [Int.cast_smul_eq_zsmul]
end

section
open LieAlgebra LieModule LieAlgebra.IsKilling

theorem aux_lem_4858 (hq : complexDef_575) : complexSumDef_25 := by
  intro L _ _ _ _ H _ b
  classical
  obtain ⟨e, he, aux_sym_1264, hneg⟩ := hq L H
  set cr : b.support → L := fun i => (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) with h_step_36781
  set w : b.support ⊕ auxDef_4420 H → L := Sum.elim cr e with hw
  have hind : iSupIndep fun χ : H → ℂ => (genWeightSpace L χ : Submodule ℂ L) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
  have h_step_14271 : ∀ i, cr i ∈ (genWeightSpace L (0 : H → ℂ) : Submodule ℂ L) := by
    intro i
    change cr i ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L)
    rw [rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  have h_step_3260 : LinearIndependent ℂ cr := by
    have h0 : LinearIndependent ℂ (fun i : b.support => ((LieAlgebra.IsKilling.rootSystem H).coroot i : H)) :=
      b.linearIndepOn_coroot
    exact h0.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  have h_step_25569 : Function.Injective (fun α : auxDef_4420 H => (α.1 : H → ℂ)) := by
    intro α β h; exact aux_sym_10517 h
  have h_step_55727 : LinearIndependent ℂ e :=
    (hind.comp h_step_25569).linearIndependent _ (fun α => (he α).1) (fun α => (he α).2)
  have hdis : Disjoint (Submodule.span ℂ (Set.range cr)) (Submodule.span ℂ (Set.range e)) := by
    refine (hind (0 : H → ℂ)).mono ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h_step_14271 i
    · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
      exact Submodule.mem_iSup_of_mem (α.1 : H → ℂ) (Submodule.mem_iSup_of_mem (complex_ne_zero_lem_75 α) (he α).1)
  have hli : LinearIndependent ℂ w := h_step_3260.sum_type h_step_55727 hdis
  have aux_sym_3246 : Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) = ⊤ := by
    have hr : (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) =
        (LieAlgebra.IsKilling.rootSystem H).coroot '' (b.support : Set (auxDef_4420 H)) := by
      ext x; simp
    rw [hr, b.span_coroot_support]
    exact RootPairing.IsRootSystem.span_coroot_eq_top
  have aux_sym_2720 : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    have h_step_32622 : (⨆ χ : H → ℂ, (genWeightSpace L χ : Submodule ℂ L)) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top, LieSubmodule.top_toSubmodule]
    rw [← h_step_32622, iSup_le_iff]
    intro χ
    by_cases h_step_30991 : χ = 0
    · subst h_step_30991
      intro x hx
      change x ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L) at hx
      rw [rootSpace_zero_eq] at hx
      have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) := by
        rw [aux_sym_3246]; exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
      rw [← Submodule.span_image, ← Set.range_comp] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
    · by_cases hbot : genWeightSpace L χ = ⊥
      · rw [hbot]; simp
      · let β : Weight ℂ H L := ⟨χ, hbot⟩
        have hβ : β.IsNonZero := fun h0 => h_step_30991 h0
        let α : auxDef_4420 H := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
        intro x hx
        have h1 := finrank_rootSpace_eq_one β hβ
        have hex : e α ∈ rootSpace H (β : H → ℂ) := (he α).1
        have aux_sym_8036 : (⟨e α, hex⟩ : rootSpace H (β : H → ℂ)) ≠ 0 := by
          intro h0; apply (he α).2; exact congrArg Subtype.val h0
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ aux_sym_8036).mp h1 ⟨x, hx⟩
        have hx' : x = c • e α := by
          have := congrArg Subtype.val hc; simpa using this.symm
        rw [hx']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
  have aux_sym_8683 : ∀ x y, ∃ q : (b.support ⊕ auxDef_4420 H) → ℚ, ⁅w x, w y⁆ = ∑ z, ((q z : ℚ) : ℂ) • w z := by
    rintro (i | α) (j | β)
    · refine ⟨0, ?_⟩
      simp only [hw, Sum.elim_inl, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero]
      exact aux_eq_zero_lem_1180 b i j
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he β).1 ((LieAlgebra.IsKilling.rootSystem H).coroot i)
      have hn := apply_coroot_eq_cast (i.1.1) β.1
      refine ⟨Pi.single (Sum.inr β) (((chainBotCoeff (i.1.1 : H → ℂ) β.1 : ℤ) - (chainTopCoeff (i.1.1 : H → ℂ) β.1 : ℤ) : ℤ) : ℚ), ?_⟩
      rw [complex_sum_eq_lem_6]
      simp only [hw, h_step_36781, Sum.elim_inl, Sum.elim_inr]
      rw [← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rfl
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he α).1 ((LieAlgebra.IsKilling.rootSystem H).coroot j)
      have hn := apply_coroot_eq_cast (j.1.1) α.1
      refine ⟨Pi.single (Sum.inr α) (-(((chainBotCoeff (j.1.1 : H → ℂ) α.1 : ℤ) - (chainTopCoeff (j.1.1 : H → ℂ) α.1 : ℤ) : ℤ) : ℚ)), ?_⟩
      rw [complex_sum_eq_lem_6]
      simp only [hw, h_step_36781, Sum.elim_inl, Sum.elim_inr]
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rw [neg_smul]
    · by_cases hz : (β.1 : H → ℂ) = -(α.1 : H → ℂ)
      · obtain ⟨q0, aux_sym_2439⟩ := hneg α β hz
        obtain ⟨c, hc⟩ := complex_sum_exists_lem_10 b α
        refine ⟨Sum.elim (fun i => q0 * c i) 0, ?_⟩
        simp only [hw, Sum.elim_inr]
        rw [aux_sym_2439, ← hc, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero,
          add_zero, Finset.smul_sum, smul_smul, Rat.cast_mul, Rat.cast_intCast, h_step_36781]
      · by_cases hγ : ∃ γ : auxDef_4420 H, (γ.1 : H → ℂ) = α.1 + β.1
        · obtain ⟨γ, hγ⟩ := hγ
          obtain ⟨q0, aux_sym_2439⟩ := aux_sym_1264 α β γ hγ
          refine ⟨Pi.single (Sum.inr γ) q0, ?_⟩
          rw [complex_sum_eq_lem_6]; exact aux_sym_2439
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero, hw, Sum.elim_inr]
          have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α).1 (he β).1
          by_cases hbot : genWeightSpace L ((α.1 : H → ℂ) + (β.1 : H → ℂ)) = ⊥
          · rw [hbot] at hm; exact (LieSubmodule.mem_bot _).mp hm
          · exfalso
            let δ : Weight ℂ H L := ⟨_, hbot⟩
            have hδ : δ.IsNonZero := by
              intro h0
              apply hz
              have h_step_51736 : (α.1 : H → ℂ) + (β.1 : H → ℂ) = 0 := h0
              funext k
              have := congrFun h_step_51736 k
              simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.neg_apply]
              linear_combination this
            exact hγ ⟨⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩⟩, rfl⟩
  choose C hC using aux_sym_8683
  refine ⟨Module.Basis.mk hli aux_sym_2720, fun x z y => C x y z, ?_, ?_, ?_⟩
  · intro i; rw [Module.Basis.mk_apply]; rfl
  · intro α; rw [Module.Basis.mk_apply]; exact (he α).1
  · intro x y; simp only [Module.Basis.mk_apply]; exact hC x y
end

theorem aux_lem_19529 (hq : complexDef_575) (hG : complexDef_373) : detTraceComplexDef_3 := aux_lem_12039 (aux_lem_4858 hq) hG

end aux_sym_6671.aux_sym_7961
