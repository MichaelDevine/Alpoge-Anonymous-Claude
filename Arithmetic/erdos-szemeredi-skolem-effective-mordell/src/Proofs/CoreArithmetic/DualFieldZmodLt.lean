module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace CoreArithmeticFieldNs20
open Matrix Complex

variable {g M : ℕ}

def IsZmodLtPred (a : CoreArithmeticNs172 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zmod_eq_lem_464 (hM : 0 < M) (a : CoreArithmeticNs172 g M) (j : Fin g ⊕ Fin g) :
    ((IsZmodLtPred a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [IsZmodLtPred]

theorem zmod_eq_lem_874 (hM : 0 < M) (a : CoreArithmeticNs172 g M) :
    (fun j => ((IsZmodLtPred a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (zmod_eq_lem_464 hM a)

theorem core_arithmetic_dvd_lem_36 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ IsZmodLtPred (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [zmod_eq_lem_464 hM]
  simp

theorem core_arithmetic_dvd_lem_126 (hM : 0 < M) (a b : CoreArithmeticNs172 g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ IsZmodLtPred (a + b) j - (IsZmodLtPred a j + IsZmodLtPred b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [zmod_eq_lem_464 hM]

theorem matrix_eq_lem_798 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    convex_measure_exists_lem_240 τ (q + q') = convex_measure_exists_lem_240 τ q + convex_measure_exists_lem_240 τ q' := by
  unfold convex_measure_exists_lem_240
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem matrix_linear_eq_of_matrix_lem_232 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    convex_measure_exists_lem_240 τ (q - q') = convex_measure_exists_lem_240 τ q - convex_measure_exists_lem_240 τ q' := by
  unfold convex_measure_exists_lem_240
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem core_arithmetic_eq_of_matrix_lem_510 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    convex_measure_exists_lem_240 τ (-q) = -convex_measure_exists_lem_240 τ q := by
  unfold convex_measure_exists_lem_240
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem core_arithmetic_eq_of_matrix_lem_286 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    MatrixLinearNs2484 τ M (convex_measure_exists_lem_240 τ (fun j => (a j : ℚ) / M) - convex_measure_exists_lem_240 τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← matrix_linear_eq_of_matrix_lem_232]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem core_arithmetic_eq_lem_4038 (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    abelianHeightsDef_832 hM n = abelianHeightsDef_832 hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [abelianHeightsDef_832, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem core_arithmetic_eq_lem_16142 (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    abelianHeightsDef_832 hM n = IsMatrixLinearLtPred38 hM := by
  rw [core_arithmetic_eq_lem_4038 hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [abelianHeightsDef_832, IsMatrixLinearLtPred38, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem core_arithmetic_eq_lem_18380 (a b : Fin g ⊕ Fin g → ℚ) : derivDef_2 a b = -derivDef_2 b a := by
  simp only [derivDef_2, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem core_arithmetic_eq_lem_23766 (a b : Fin g ⊕ Fin g → ℤ) :
    derivDef_2 (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -derivDef_2 (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [derivDef_2, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem core_arithmetic_eq_lem_23862 (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, derivDef_2 v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [derivDef_2] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [derivDef_2] at hk
    push_cast
    linarith

theorem core_arithmetic_eq_lem_10406 [Algebra ArtinGaloisStruct462 ℂ] (q : ℚ) :
    ∃ ζ : ArtinGaloisStruct462, algebraMap ArtinGaloisStruct462 ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : ArtinGaloisStruct462) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den ArtinGaloisStruct462)
    (Polynomial.degree_cyclotomic_pos q.den ArtinGaloisStruct462 q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap ArtinGaloisStruct462 ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def matrixMatrixDef_12 (g M : ℕ) : AddSubgroup (CoreArithmeticNs172 g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem zmod_iff_lem_82 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ matrixMatrixDef_12 g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra ArtinGaloisStruct462 ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra ArtinGaloisStruct462 E]
  {x : CoreArithmeticNs3768 g M → E}

def artin_galois_eq_lem_56 (hM : 0 < M) (x : CoreArithmeticNs3768 g M → E) (a : CoreArithmeticNs172 g M) : E :=
  x (abelianHeightsDef_832 hM (IsZmodLtPred a))

theorem core_arithmetic_ne_zero_lem_250 (hM : 0 < M) (hx : x (IsMatrixLinearLtPred38 hM) = 1) {z : Fin g → ℂ}
    (hθ : matrixDef_362 M τ z ≠ 0) {ev : E →ₐ[ArtinGaloisStruct462] ℂ} (h : CombinatoricsGraphAnalyticNs τ x z ev) :
    matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) ≠ 0 ∧
      ∀ c, matrixDef_362 M τ z c = matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, matrixDef_362 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem core_arithmetic_prop_lem_3986 {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ matrix_linear_ne_zero_of_mvpoly_poly_lem_16, CombinatoricsGraphAnalyticNs τ x z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 → matrix_linear_ne_zero_of_mvpoly_poly_lem_16 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    {s s' : E ≃ₐ[ArtinGaloisStruct462] E} {p p' : Fin g → ℂ}
    (hs : CombinatoricsGraphAnalyticNs τ x (z₀ + p) (h_step_hyp_7790.comp (s : E →ₐ[ArtinGaloisStruct462] E)))
    (hs' : CombinatoricsGraphAnalyticNs τ x (z₀ + p') (h_step_hyp_7790.comp (s' : E →ₐ[ArtinGaloisStruct462] E))) (hp : MatrixLinearNs2484 τ M (p - p')) : s = s' := by
  have h1 : CombinatoricsGraphAnalyticNs τ x (z₀ + p') (h_step_hyp_7790.comp (s : E →ₐ[ArtinGaloisStruct462] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[ArtinGaloisStruct462] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (h_step_hyp_7790.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[ArtinGaloisStruct462] E)

def IsCoreArithmeticIffPred66 (a : CoreArithmeticNs172 g M) : E ≃ₐ[ArtinGaloisStruct462] E := t fun j => (IsZmodLtPred a j : ℚ) / M

theorem core_arithmetic_eq_lem_4144 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[ArtinGaloisStruct462] ℂ} (h : CombinatoricsGraphAnalyticNs τ x z ev) :
    CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ fun j => n j / M)
      (ev.comp (IsCoreArithmeticIffPred66 t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[ArtinGaloisStruct462] E)) := by
  have h1 := ht (fun j => (IsZmodLtPred (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact core_arithmetic_eq_of_matrix_lem_286 hM τ (core_arithmetic_dvd_lem_36 hM n)

theorem core_arithmetic_prop_lem_2830 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ matrix_linear_ne_zero_of_mvpoly_poly_lem_16, CombinatoricsGraphAnalyticNs τ x z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 → matrix_linear_ne_zero_of_mvpoly_poly_lem_16 = ev)
    {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ} (h₀ : CombinatoricsGraphAnalyticNs τ x z₀ h_step_hyp_7790) (a b : CoreArithmeticNs172 g M) (y : E) :
    IsCoreArithmeticIffPred66 t (a + b) y = IsCoreArithmeticIffPred66 t a (IsCoreArithmeticIffPred66 t b y) := by
  set matrix_linear_prop_lem_860 : Fin g ⊕ Fin g → ℚ := fun j => (IsZmodLtPred a j : ℚ) / M
  set artin_galois_exists_lem_488 : Fin g ⊕ Fin g → ℚ := fun j => (IsZmodLtPred b j : ℚ) / M
  have key : IsCoreArithmeticIffPred66 t (a + b) = (IsCoreArithmeticIffPred66 t b).trans (IsCoreArithmeticIffPred66 t a) := by
    have h1 := ht artin_galois_exists_lem_488 _ _ (ht matrix_linear_prop_lem_860 z₀ h_step_hyp_7790 h₀)
    have e : h_step_hyp_7790.comp ((IsCoreArithmeticIffPred66 t b).trans (IsCoreArithmeticIffPred66 t a) : E →ₐ[ArtinGaloisStruct462] E) =
        (h_step_hyp_7790.comp (t matrix_linear_prop_lem_860 : E →ₐ[ArtinGaloisStruct462] E)).comp (t artin_galois_exists_lem_488 : E →ₐ[ArtinGaloisStruct462] E) := by
      ext y
      rfl
    refine core_arithmetic_prop_lem_3986 huniq hper (ht (fun j => (IsZmodLtPred (a + b) j : ℚ) / M) z₀ h_step_hyp_7790 h₀)
      (p' := convex_measure_exists_lem_240 τ matrix_linear_prop_lem_860 + convex_measure_exists_lem_240 τ artin_galois_exists_lem_488) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : matrix_linear_prop_lem_860 + artin_galois_exists_lem_488 = fun j => ((IsZmodLtPred a j + IsZmodLtPred b j : ℤ) : ℚ) / M := by
      funext j
      simp only [matrix_linear_prop_lem_860, artin_galois_exists_lem_488, Pi.add_apply]
      push_cast
      ring
    rw [← matrix_eq_lem_798, e2]
    exact core_arithmetic_eq_of_matrix_lem_286 hM τ (core_arithmetic_dvd_lem_126 hM a b)
  rw [key]
  rfl

theorem core_arithmetic_prop_lem_1482 (hM : 0 < M) (hτ : Siegel τ) (hx : x (IsMatrixLinearLtPred38 hM) = 1)
    (hθ : ∀ z, matrixDef_362 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    (hshift : CoreArithmeticNs3964) {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ} (h₀ : CombinatoricsGraphAnalyticNs τ x z₀ h_step_hyp_7790)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : ArtinGaloisStruct462), algebraMap ArtinGaloisStruct462 ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (abelianHeightsDef_832 hM n') * IsCoreArithmeticIffPred66 t (fun j => (n' j : ZMod (M ^ 2))) (x (abelianHeightsDef_832 hM n)) =
        algebraMap ArtinGaloisStruct462 E ζ * x (abelianHeightsDef_832 hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = derivDef_2 (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := core_arithmetic_eq_lem_10406 q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := core_arithmetic_ne_zero_lem_250 hM hx (hθ z₀) h₀
  have v₂ := core_arithmetic_ne_zero_lem_250 hM hx (hθ _) (core_arithmetic_eq_lem_4144 t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply h_step_hyp_7790.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (abelianHeightsDef_832 hM n), v₁.2 (abelianHeightsDef_832 hM n'), v₁.2 (abelianHeightsDef_832 hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem core_arithmetic_prop_of_cont_lem_14 (hM : 0 < M) (hx : x (IsMatrixLinearLtPred38 hM) = 1)
    (hθ : ∀ z, matrixDef_362 M τ z ≠ 0) (h_cont_eq_hyp : DenseRange (convex_measure_exists_lem_240 τ))
    (hcont : ∀ c, Continuous fun z => matrixDef_362 M τ z c) (hsupp : ∀ c, ∃ z, matrixDef_362 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ} (h₀ : CombinatoricsGraphAnalyticNs τ x z₀ h_step_hyp_7790) (c : CoreArithmeticNs3768 g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | matrixDef_362 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := h_cont_eq_hyp.exists_mem_open hU ⟨z₁ - z₀, by
    show matrixDef_362 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := core_arithmetic_ne_zero_lem_250 hM hx (hθ _) (ht q z₀ h_step_hyp_7790 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem core_arithmetic_prop_lem_3296 (hM : 0 < M) (hτ : Siegel τ) (hx : x (IsMatrixLinearLtPred38 hM) = 1)
    (hθ : ∀ z, matrixDef_362 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    (hshift : CoreArithmeticNs3964) {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ} (h₀ : CombinatoricsGraphAnalyticNs τ x z₀ h_step_hyp_7790)
    (coeff_ne_zero_of_val_lem : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    IsCoreArithmeticIffPred66 t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (abelianHeightsDef_832 hM n)) = x (abelianHeightsDef_832 hM n) ↔
      ∃ k : ℤ, derivDef_2 (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, coreArithmeticDef_2274, hq⟩ := core_arithmetic_prop_lem_1482 t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [core_arithmetic_eq_lem_16142 hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    core_arithmetic_eq_lem_4038 hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at coreArithmeticDef_2274
  rw [coreArithmeticDef_2274]
  have e1 : algebraMap ArtinGaloisStruct462 E ζ * x (abelianHeightsDef_832 hM n) = x (abelianHeightsDef_832 hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap ArtinGaloisStruct462 E ζ - 1) * x (abelianHeightsDef_832 hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (coeff_ne_zero_of_val_lem _)
      exact (algebraMap ArtinGaloisStruct462 E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap ArtinGaloisStruct462 ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem core_arithmetic_prop_of_cont_inj_lem (hM : 0 < M) (hτ : Siegel τ) (hx : x (IsMatrixLinearLtPred38 hM) = 1)
    (hθ : ∀ z, matrixDef_362 M τ z ≠ 0) (hinj : Function.Injective (convex_measure_exists_lem_240 τ)) (h_cont_eq_hyp : DenseRange (convex_measure_exists_lem_240 τ))
    (hcont : ∀ c, Continuous fun z => matrixDef_362 M τ z c) (hsupp : ∀ c, ∃ z, matrixDef_362 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {h_step_hyp_7790 : E →ₐ[ArtinGaloisStruct462] ℂ} (h₀ : CombinatoricsGraphAnalyticNs τ x z₀ h_step_hyp_7790)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ matrix_linear_ne_zero_of_mvpoly_poly_lem_16, CombinatoricsGraphAnalyticNs τ x z matrix_linear_ne_zero_of_mvpoly_poly_lem_16 → matrix_linear_ne_zero_of_mvpoly_poly_lem_16 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → ∀ w, CombinatoricsGraphAnalyticNs τ x w ev ↔ MatrixLinearNs2484 τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev →
      CombinatoricsGraphAnalyticNs τ x (z + convex_measure_exists_lem_240 τ q) (ev.comp (t q : E →ₐ[ArtinGaloisStruct462] E)))
    (hshift : CoreArithmeticNs3964) : ∃ Θ : CoreArithmeticNs2220 E (CoreArithmeticNs172 g M), MatrixStruct84 τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have coeff_ne_zero_of_val_lem := core_arithmetic_prop_of_cont_lem_14 t hM hx hθ h_cont_eq_hyp hcont hsupp ht h₀
  have hfix := core_arithmetic_prop_lem_3296 t hM hτ hx hθ ht hper hshift h₀ coeff_ne_zero_of_val_lem
  have h_le_hyp_6800 : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, artin_galois_eq_lem_56 hM x (fun j => (n j : ZMod (M ^ 2))) = x (abelianHeightsDef_832 hM n) :=
    fun n => congrArg x (core_arithmetic_eq_lem_4038 hM fun j => h_le_hyp_6800.trans (core_arithmetic_dvd_lem_36 hM n j))
  have log_height_le_lem_26 : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, derivDef_2 (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v core_arithmetic_eq_lem_15176 j
    obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_23862 _ core_arithmetic_eq_lem_15176 j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ matrixMatrixDef_12 g M, ∀ j, (M : ℤ) ∣ IsZmodLtPred a j := fun a ha =>
    (zmod_iff_lem_82 hM _).1 (by rw [zmod_eq_lem_874 hM a]; exact ha)
  refine ⟨⟨IsCoreArithmeticIffPred66 t, matrixMatrixDef_12 g M, artin_galois_eq_lem_56 hM x, core_arithmetic_prop_lem_2830 t hM ht hper huniq h₀, ?_, fun m => coeff_ne_zero_of_val_lem _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => core_arithmetic_eq_lem_4144 t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (IsZmodLtPred a j : ℚ) / M) z₀ h_step_hyp_7790 h₀
    have e : h_step_hyp_7790.comp (t (fun j => (IsZmodLtPred a j : ℚ) / M) : E →ₐ[ArtinGaloisStruct462] E) = h_step_hyp_7790 := by
      ext y
      exact congrArg h_step_hyp_7790 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ h_step_hyp_7790 h₀ _).1 h1
    rw [sub_add_cancel_left, ← core_arithmetic_eq_of_matrix_lem_510] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (IsZmodLtPred a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : IsZmodLtPred a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← zmod_eq_lem_464 hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, coreArithmeticDef_2274, -⟩ :=
      core_arithmetic_prop_lem_1482 t hM hτ hx hθ ht hper hshift h₀ (IsZmodLtPred m) (IsZmodLtPred m')
    rw [zmod_eq_lem_874 hM m'] at coreArithmeticDef_2274
    have prop_fld_972 : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (abelianHeightsDef_832 hM (IsZmodLtPred (m + m'))) =
      ζ⁻¹ • (x (abelianHeightsDef_832 hM (IsZmodLtPred m')) * IsCoreArithmeticIffPred66 t m' (x (abelianHeightsDef_832 hM (IsZmodLtPred m))))
    rw [coreArithmeticDef_2274, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ prop_fld_972, map_one, one_mul]
    exact congrArg x (core_arithmetic_eq_lem_4038 hM fun j => h_le_hyp_6800.trans (core_arithmetic_dvd_lem_126 hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap ArtinGaloisStruct462 E 1 = x (abelianHeightsDef_832 hM (IsZmodLtPred l))
    rw [core_arithmetic_eq_lem_16142 hM (hrep l hl), hx, map_one]
  ·
    intro l hl h_step_hyp_21804
    have hl₁ : ∀ j, ∃ c, IsZmodLtPred l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, zmod_eq_lem_464 hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := log_height_le_lem_26 u fun e => by
      have h1 := h_step_hyp_21804 (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [core_arithmetic_eq_lem_23766] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← zmod_eq_lem_874 hM m]
    refine (zmod_iff_lem_82 hM _).2 (log_height_le_lem_26 _ fun e => (hfix (IsZmodLtPred m) e).1 ?_)
    have h1 := hm _ ((zmod_iff_lem_82 hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (zmod_iff_lem_82 hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (zmod_iff_lem_82 hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show IsCoreArithmeticIffPred66 t _ (artin_galois_eq_lem_56 hM x _) = artin_galois_eq_lem_56 hM x _ ↔ _
    rw [hr n, hfix n l, core_arithmetic_eq_lem_18380]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end CoreArithmeticFieldNs20

open CoreArithmeticFieldNs20 in
public theorem core_arithmetic_eq_lem_25056 : IsCoreArithmeticEqPred88 := by
  intro h_step_hyp_15638 h_step_hyp_20206 h_subset_hyp_122 h_ne_zero_hyp_1558 hTS
  unfold CoreArithmeticFieldNs20 IsMatrixPropPred24 IsMatrixMatrixLtPred
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, h_cont_eq_hyp, hinj, h_eq_hyp_9734⟩ := h_step_hyp_15638 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := h_step_hyp_20206 g M hM τ hE hτ E x hx
  obtain ⟨z, ev, core_arithmetic_eq_lem_15176, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have h_eq_hyp_6762 := h_subset_hyp_122 g M hM τ hE hτ E x hx
  choose t ht using h_ne_zero_hyp_1558 g M hM τ hE hτ E x hx
  exact core_arithmetic_prop_of_cont_inj_lem t hM hτ.1 hx.2.1 hθ hinj h_cont_eq_hyp (fun c => (h_eq_hyp_9734 c).1.continuous) (fun c => (h_eq_hyp_9734 c).2)
    (core_arithmetic_eq_lem_15176 ()) (fun z ev h => (h_eq_hyp_6762 z ev h).1) (fun z ev h => (h_eq_hyp_6762 z ev h).2.2.1) ht hTS

end Arithmetic2.AbelianHeights.Dual
