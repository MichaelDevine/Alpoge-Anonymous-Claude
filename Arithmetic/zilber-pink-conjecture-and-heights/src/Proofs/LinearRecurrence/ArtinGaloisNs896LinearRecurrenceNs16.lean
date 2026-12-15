import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix LieModule LieAlgebra PureShimura.L
open CoreArithmeticNs2568 (CoreArithmeticNs3798 MatrixLinearNs932)
open PolynomialRingsNs606 (CoreArithmeticNs2466 matrix_linear_prop_lem_2132)
open LieAlgebra.IsKilling

section h_step_hyp_12688
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

def LinearRecurrenceNs16 (_L : MatrixMatrixSumStruct n) : Type := Fin n → ℂ
instance LinearRecurrenceNs16.val_fld_3578 : AddCommGroup (LinearRecurrenceNs16 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance LinearRecurrenceNs16.computable_eq_lem_4 : Module ℂ (LinearRecurrenceNs16 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance LinearRecurrenceNs16.deriv_eq_lem_6 : FiniteDimensional ℂ (LinearRecurrenceNs16 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def LinearRecurrenceNs16.v : LinearRecurrenceNs16 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance LinearRecurrenceNs16.primeDef_224 : LieRing (LinearRecurrenceNs16 L) :=
  { LinearRecurrenceNs16.val_fld_3578 L with
    bracket := fun x y => (LinearRecurrenceNs16.v L).symm (ad L ℂ (LinearRecurrenceNs16.v L x) *ᵥ LinearRecurrenceNs16.v L y)
    add_lie := fun x y z => by
      apply (LinearRecurrenceNs16.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, matrix_linear_eq_lem_7480, add_mulVec]
    lie_add := fun x y z => by
      apply (LinearRecurrenceNs16.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (LinearRecurrenceNs16.v L).injective
      simp only [map_zero, matrix_linear_eq_zero_lem_986]
    leibniz_lie := fun x y z => by
      apply (LinearRecurrenceNs16.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact matrix_linear_eq_lem_128 (L := L) _ _ _ }
instance LinearRecurrenceNs16.la : LieAlgebra ℂ (LinearRecurrenceNs16 L) :=
  { LinearRecurrenceNs16.computable_eq_lem_4 L with
    lie_smul := fun c x y => by
      apply (LinearRecurrenceNs16.v L).injective
      show LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (ad L ℂ (LinearRecurrenceNs16.v L x) *ᵥ LinearRecurrenceNs16.v L (c • y))) =
        LinearRecurrenceNs16.v L (c • (LinearRecurrenceNs16.v L).symm (ad L ℂ (LinearRecurrenceNs16.v L x) *ᵥ LinearRecurrenceNs16.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2 (x y : LinearRecurrenceNs16 L) : LinearRecurrenceNs16.v L ⁅x, y⁆ = ad L ℂ (LinearRecurrenceNs16.v L x) *ᵥ LinearRecurrenceNs16.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def LinearRecurrenceNs116 (e : CoreArithmeticNs1920 n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (LinearRecurrenceNs16 L) where
  carrier := {x | e *ᵥ LinearRecurrenceNs16.v L x = LinearRecurrenceNs16.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ LinearRecurrenceNs16.v L (a + b) = LinearRecurrenceNs16.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ LinearRecurrenceNs16.v L 0 = LinearRecurrenceNs16.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ LinearRecurrenceNs16.v L (c • x) = LinearRecurrenceNs16.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ LinearRecurrenceNs16.v L ⁅a, b⁆ = LinearRecurrenceNs16.v L ⁅a, b⁆
    rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem LinearRecurrenceNs116.convex_measure_mem_lem_12 {e : CoreArithmeticNs1920 n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : LinearRecurrenceNs16 L) :
    x ∈ LinearRecurrenceNs116 e he ↔ e *ᵥ LinearRecurrenceNs16.v L x = LinearRecurrenceNs16.v L x := Iff.rfl

theorem MatrixLinearNs126.linear_recurrence_eq_lem_488 {e : CoreArithmeticNs1920 n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem MatrixLinearNs126.linear_recurrence_mem_lem_44 {e : CoreArithmeticNs1920 n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem LinearRecurrenceNs116.poly_deriv_ne_zero_lem {e : CoreArithmeticNs1920 n ℂ} (hs : CoreArithmeticNs3798 L e) : LieAlgebra.IsSimple ℂ (LinearRecurrenceNs116 e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (LinearRecurrenceNs116 e h3)).map ((LinearRecurrenceNs16.v L).toLinearMap ∘ₗ (LinearRecurrenceNs116 e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact MatrixLinearNs126.linear_recurrence_mem_lem_44 x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (LinearRecurrenceNs16.v L).symm (e *ᵥ b) ∈ LinearRecurrenceNs116 e h3 := by
        show e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (e *ᵥ b)) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : LinearRecurrenceNs116 e h3), x⁆, I.lie_mem hx, ?_⟩
      show LinearRecurrenceNs16.v L ⁅(LinearRecurrenceNs16.v L).symm (e *ᵥ b), (x : LinearRecurrenceNs16 L)⁆ = _
      rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : LinearRecurrenceNs16.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((LinearRecurrenceNs16.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : LinearRecurrenceNs16.v L x.1 ∈ V := by rw [h]; exact MatrixLinearNs126.linear_recurrence_mem_lem_44 x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((LinearRecurrenceNs16.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (LinearRecurrenceNs16.v L).symm (e *ᵥ a) ∈ LinearRecurrenceNs116 e h3 := by
        show e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (LinearRecurrenceNs16.v L).symm (e *ᵥ u) ∈ LinearRecurrenceNs116 e h3 := by
        show e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : LinearRecurrenceNs116 e h3 => LinearRecurrenceNs16.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem MatrixLinearNs126.matrixLinearDef_1370 {A : CoreArithmeticNs1920 n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end h_step_hyp_12688

section h_step_hyp_34430
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e : CoreArithmeticNs1920 n ℂ} {𝔰 : CoreArithmeticNs2466 n ℂ}

abbrev linearRecurrenceDef_142 (hs : CoreArithmeticNs3798 L e) : LieSubalgebra ℂ (LinearRecurrenceNs16 L) := LinearRecurrenceNs116 e hs.2.2.1

theorem MatrixLinearNs126.linear_recurrence_eq_lem_242 (hc : CombinatoricsGraphAlgNs L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def LinearRecurrenceNs58 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : LieSubalgebra ℂ (linearRecurrenceDef_142 hs) where
  carrier := {x | LinearRecurrenceNs16.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change LinearRecurrenceNs16.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change LinearRecurrenceNs16.v L (0 : LinearRecurrenceNs16 L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change LinearRecurrenceNs16.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change LinearRecurrenceNs16.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem LinearRecurrenceNs58.convex_measure_mem_lem_12 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) (x : linearRecurrenceDef_142 hs) : x ∈ LinearRecurrenceNs58 hs hc ↔ LinearRecurrenceNs16.v L x.1 ∈ 𝔰 := Iff.rfl

instance LinearRecurrenceNs58.matrixLinearDef_184 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : IsLieAbelian (LinearRecurrenceNs58 hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : LinearRecurrenceNs16 L)
    apply (LinearRecurrenceNs16.v L).injective
    rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, ((hc.1 _).1 (show LinearRecurrenceNs16.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show LinearRecurrenceNs16.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem LinearRecurrenceNs58.matrix_linear_eq_lem_7380 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : (LinearRecurrenceNs58 hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change LinearRecurrenceNs16.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ LinearRecurrenceNs16.v L x.1 = LinearRecurrenceNs16.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : e *ᵥ s = s := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc hs'
  let y : linearRecurrenceDef_142 hs := ⟨(LinearRecurrenceNs16.v L).symm s, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm s) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩
  have hy : y ∈ LinearRecurrenceNs58 hs hc := by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ LinearRecurrenceNs16.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change LinearRecurrenceNs16.v L ⁅x.1, (LinearRecurrenceNs16.v L).symm s⁆ ∈ 𝔰 at this
    rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, LinearEquiv.apply_symm_apply, matrix_eq_lem_1910] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ LinearRecurrenceNs16.v L x.1) = 0 := by
    rw [hA, hA, hxf, MatrixLinearNs126.linear_recurrence_eq_lem_242 hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := MatrixLinearNs126.matrixLinearDef_1370 (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem MatrixLinearNs126.norm_le_of_matrix_abs_lem_2 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) (h : LinearRecurrenceNs58 hs hc) (z : ℂ) (W : linearRecurrenceDef_142 hs) (hW : W ≠ 0)
    (hz : ⁅(h : linearRecurrenceDef_142 hs), W⁆ = z • W) : ∃ χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs), χ h = z := by
  haveI := LinearRecurrenceNs116.poly_deriv_ne_zero_lem hs
  haveI := LinearRecurrenceNs58.matrix_linear_eq_lem_7380 hs hc
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hmem : W ∈ genWeightSpaceOf (linearRecurrenceDef_142 hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (linearRecurrenceDef_142 hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (linearRecurrenceDef_142 hs) h χ)
      (le_iSup₂_of_le (χ h) (coeff_ne_zero_of_val_lem χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := LinearRecurrenceNs58 hs hc) (M := linearRecurrenceDef_142 hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem MatrixLinearNs126.linear_recurrence_mem_lem_94 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) [LieAlgebra.IsSimple ℂ (linearRecurrenceDef_142 hs)] [(LinearRecurrenceNs58 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) :
    LinearRecurrenceNs16.v L ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).1 ∈ cont_measurable_norm_eq_lem L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ LinearRecurrenceNs16.v L ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).1 = LinearRecurrenceNs16.v L ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).1 :=
    ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).2
  set c := LinearRecurrenceNs16.v L ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).1 with h_step_hyp_53444
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases h_step_hyp_21172 : z = 0
  · exact ⟨0, by simp [h_step_hyp_21172]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ h_step_hyp_21172, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : linearRecurrenceDef_142 hs := ⟨(LinearRecurrenceNs16.v L).symm w, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm w) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : linearRecurrenceDef_142 hs => LinearRecurrenceNs16.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (LinearRecurrenceNs16.v L).injective
    change LinearRecurrenceNs16.v L ⁅((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs).1, (LinearRecurrenceNs16.v L).symm w⁆ = LinearRecurrenceNs16.v L (z • (LinearRecurrenceNs16.v L).symm w)
    rw [LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2, map_smul, LinearEquiv.apply_symm_apply, ← h_step_hyp_53444, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := MatrixLinearNs126.norm_le_of_matrix_abs_lem_2 hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem MatrixLinearNs126.submodule_abs_le_of_matrix_lem (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (cont_measurable_norm_eq_lem L e 𝔰) := by
  haveI := LinearRecurrenceNs116.poly_deriv_ne_zero_lem hs
  haveI := LinearRecurrenceNs58.matrix_linear_eq_lem_7380 hs hc
  intro t ht
  have htf : e *ᵥ t = t := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc ht
  let t' : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm t, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (LinearRecurrenceNs58 hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : LinearRecurrenceNs58 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (LinearRecurrenceNs16.v L).toLinearMap ∘ₗ (linearRecurrenceDef_142 hs).toSubmodule.subtype ∘ₗ (LinearRecurrenceNs58 hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact MatrixLinearNs126.linear_recurrence_mem_lem_94 hs hc α.1

end h_step_hyp_34430

section h_step_hyp_16884
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e : CoreArithmeticNs1920 n ℂ} {𝔰 : CoreArithmeticNs2466 n ℂ}

def LinearRecurrenceNs104 (L : MatrixMatrixSumStruct n) (e g : CoreArithmeticNs1920 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem LinearRecurrenceNs104.linear_recurrence_eq_lem_126 {g : CoreArithmeticNs1920 n ℂ} (hg : IsArtinGaloisEqPred2136 L e g) : LinearRecurrenceNs104 L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem LinearRecurrenceNs104.mvpoly_poly_eq_lem : LinearRecurrenceNs104 L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem LinearRecurrenceNs104.mul {g g' : CoreArithmeticNs1920 n ℂ} (h : LinearRecurrenceNs104 L e g) (h' : LinearRecurrenceNs104 L e g') : LinearRecurrenceNs104 L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem LinearRecurrenceNs104.abs_eq_lem_158 {g : CoreArithmeticNs1920 n ℂ} (hg : g ∈ MatrixLinearNs974 L e) : LinearRecurrenceNs104 L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact LinearRecurrenceNs104.linear_recurrence_eq_lem_126 hx.1
  | one => exact LinearRecurrenceNs104.mvpoly_poly_eq_lem
  | mul x y _ _ hx hy => exact hx.mul hy

theorem LinearRecurrenceNs104.core_arithmetic_eq_lem_90 {g : CoreArithmeticNs1920 n ℂ} (h : LinearRecurrenceNs104 L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem MatrixLinearNs126.sum_eq_lem_20 {g : CoreArithmeticNs1920 n ℂ} (hp : LinearRecurrenceNs104 L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.core_arithmetic_eq_lem_90
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def MatrixLinearNs126.artinGaloisDef_8 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) (ω : CoreArithmeticNs1920 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : LinearRecurrenceNs58 hs hc) : LinearRecurrenceNs58 hs hc :=
  ⟨⟨(LinearRecurrenceNs16.v L).symm (ω *ᵥ LinearRecurrenceNs16.v L h.1.1), by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (ω *ᵥ LinearRecurrenceNs16.v L h.1.1)) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (ω *ᵥ LinearRecurrenceNs16.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact MatrixLinearNs126.linear_recurrence_eq_lem_242 hc (hω _ h.2)⟩, by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (ω *ᵥ LinearRecurrenceNs16.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem MatrixLinearNs126.linear_recurrence_eq_lem_970 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) (ω : CoreArithmeticNs1920 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : LinearRecurrenceNs58 hs hc) :
    LinearRecurrenceNs16.v L (MatrixLinearNs126.artinGaloisDef_8 hs hc ω hω h).1.1 = ω *ᵥ LinearRecurrenceNs16.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def MatrixLinearNs126.artinGaloisDef_58 (hs : CoreArithmeticNs3798 L e) (g : CoreArithmeticNs1920 n ℂ) (hg : g * e = e * g) : linearRecurrenceDef_142 hs →ₗ[ℂ] linearRecurrenceDef_142 hs where
  toFun x := ⟨(LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L x.1), by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L x.1)) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ LinearRecurrenceNs16.v L x.1 = LinearRecurrenceNs16.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L (x.1 + y.1)) =
      (LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L x.1) + (LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L (c • x.1)) = c • (LinearRecurrenceNs16.v L).symm (g *ᵥ LinearRecurrenceNs16.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem MatrixLinearNs126.linear_recurrence_eq_lem_244 (hs : CoreArithmeticNs3798 L e) (g : CoreArithmeticNs1920 n ℂ) (hg : g * e = e * g) (x : linearRecurrenceDef_142 hs) :
    LinearRecurrenceNs16.v L (MatrixLinearNs126.artinGaloisDef_58 hs g hg x).1 = g *ᵥ LinearRecurrenceNs16.v L x.1 := LinearEquiv.apply_symm_apply _ _

def MatrixLinearNs126.matrix_linear_mem_lem_2754 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) [(LinearRecurrenceNs58 hs hc).IsCartanSubalgebra] (g : CoreArithmeticNs1920 n ℂ) (hp : LinearRecurrenceNs104 L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) where
  toFun h := χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.core_arithmetic_eq_lem_90
    intro hbot
    have hmem : MatrixLinearNs126.artinGaloisDef_58 hs g⁻¹ h3 v ∈ genWeightSpace (linearRecurrenceDef_142 hs) (fun h => χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 core_arithmetic_eq_lem_15176 (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) h - χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h) • 1) ∘ₗ MatrixLinearNs126.artinGaloisDef_58 hs g⁻¹ h3 =
          MatrixLinearNs126.artinGaloisDef_58 hs g⁻¹ h3 ∘ₗ (toEnd ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h) - χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (LinearRecurrenceNs16.v L h.1.1) *ᵥ (g⁻¹ *ᵥ LinearRecurrenceNs16.v L x.1) - χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h) • (g⁻¹ *ᵥ LinearRecurrenceNs16.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ LinearRecurrenceNs16.v L h.1.1) *ᵥ LinearRecurrenceNs16.v L x.1 - χ (MatrixLinearNs126.artinGaloisDef_8 hs hc g hω h) • LinearRecurrenceNs16.v L x.1)
        rw [mulVec_sub, mulVec_smul, MatrixLinearNs126.sum_eq_lem_20 hp (show e *ᵥ LinearRecurrenceNs16.v L h.1.1 = LinearRecurrenceNs16.v L h.1.1 from h.1.2)
          (show e *ᵥ LinearRecurrenceNs16.v L x.1 = LinearRecurrenceNs16.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply abs_sum_le_lem_246
    have hh : g *ᵥ LinearRecurrenceNs16.v L (MatrixLinearNs126.artinGaloisDef_58 hs g⁻¹ h3 v).1 = g *ᵥ LinearRecurrenceNs16.v L (0 : linearRecurrenceDef_142 hs).1 := by rw [hmem]
    rw [MatrixLinearNs126.linear_recurrence_eq_lem_244, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (LinearRecurrenceNs16.v L).injective
    rw [hh]
    change g *ᵥ LinearRecurrenceNs16.v L (0 : LinearRecurrenceNs16 L) = LinearRecurrenceNs16.v L (0 : LinearRecurrenceNs16 L)
    rw [map_zero, mulVec_zero]

theorem MatrixLinearNs126.det (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) [LieAlgebra.IsSimple ℂ (linearRecurrenceDef_142 hs)] [(LinearRecurrenceNs58 hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : CoreArithmeticNs1920 n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) (t : LinearRecurrenceNs58 hs hc), χ (MatrixLinearNs126.artinGaloisDef_8 hs hc ω₁ h₁ t) = χ (MatrixLinearNs126.artinGaloisDef_8 hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc hb
  let t : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm b, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm b) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have core_arithmetic_eq_lem_7230 : ∀ f : Module.Dual ℂ (LinearRecurrenceNs58 hs hc), f (MatrixLinearNs126.artinGaloisDef_8 hs hc ω₁ h₁ t - MatrixLinearNs126.artinGaloisDef_8 hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 core_arithmetic_eq_lem_7230
  have := congrArg (fun x : LinearRecurrenceNs58 hs hc => LinearRecurrenceNs16.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [MatrixLinearNs126.linear_recurrence_eq_lem_970] at this
  rwa [show LinearRecurrenceNs16.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem MatrixLinearNs126.card_abs_le_lem_98 {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem MatrixLinearNs126.card (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) [LieAlgebra.IsSimple ℂ (linearRecurrenceDef_142 hs)] [(LinearRecurrenceNs58 hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) =>
      (genWeightSpace (linearRecurrenceDef_142 hs) χ : Submodule ℂ (linearRecurrenceDef_142 hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) ≤
      Fintype.card {χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) // (genWeightSpace (linearRecurrenceDef_142 hs) χ : Submodule ℂ (linearRecurrenceDef_142 hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (linearRecurrenceDef_142 hs) ≤ n :=
    calc Module.finrank ℂ (linearRecurrenceDef_142 hs) ≤ Module.finrank ℂ (LinearRecurrenceNs16 L) := Submodule.finrank_le (linearRecurrenceDef_142 hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem MatrixLinearNs126.fin (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : ∃ s : Finset (CoreArithmeticNs1920 n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ CombinatoricsGraphNs300 L e 𝔰 ∧
    ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := LinearRecurrenceNs116.poly_deriv_ne_zero_lem hs
  haveI := LinearRecurrenceNs58.matrix_linear_eq_lem_7380 hs hc
  have hmaps : ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ CombinatoricsGraphNs300 L e 𝔰} → (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) → Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) := fun ω =>
    MatrixLinearNs126.matrix_linear_mem_lem_2754 hs hc ω.1 (LinearRecurrenceNs104.abs_eq_lem_158 ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) → Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) → CoreArithmeticNs1920 n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : CoreArithmeticNs1920 n ℂ) ∈ CombinatoricsGraphNs300 L e 𝔰 := ⟨(MatrixLinearNs974 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have h_mem_hyp_3572 : ∀ τ, pick τ ∈ CombinatoricsGraphNs300 L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs) → Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) ^ Fintype.card (Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := MatrixLinearNs126.card_abs_le_lem_98 (MatrixLinearNs126.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact h_mem_hyp_3572 τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact MatrixLinearNs126.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) t) hR).symm)

end h_step_hyp_16884

section h_step_hyp_5616
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e : CoreArithmeticNs1920 n ℂ}

instance LinearRecurrenceNs16.matrix_linear_prop_of_mvpoly_poly_lem_80 (L : MatrixMatrixSumStruct n) : Module ℚ (LinearRecurrenceNs16 L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance LinearRecurrenceNs16.tow (L : MatrixMatrixSumStruct n) : IsScalarTower ℚ ℂ (LinearRecurrenceNs16 L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem MatrixLinearNs126.sum_mem_lem_1824 {N : CoreArithmeticNs1920 n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_zero, smul_zero]

theorem MatrixLinearNs126.deriv_eq_lem_334 {N : CoreArithmeticNs1920 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [MatrixLinearNs126.sum_mem_lem_1824 hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, core_arithmetic_eq_lem_15176])]
  simp [Finset.sum_range_succ]

theorem MatrixLinearNs126.det_eq_lem_278 (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem MatrixLinearNs126.combinatorics_graph_eq_lem_6236 {N : CoreArithmeticNs1920 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (core_arithmetic_eq_lem_15176 : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [MatrixLinearNs126.sum_mem_lem_1824 hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_15176])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← MatrixLinearNs126.det_eq_lem_278]
  norm_num [Nat.factorial]

theorem MatrixLinearNs126.matrix_linear_exists_lem_704 {N : CoreArithmeticNs1920 n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem MatrixLinearNs126.linear_recurrence_mem_lem_34 {N : CoreArithmeticNs1920 n ℂ} (hN : IsNilpotent N) : PolynomialRingsStruct214 (IsNilpotent.exp N) := by
  have mvpoly_poly_submodule_exists_lem_6 : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (CoreArithmeticNs1920 n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (CoreArithmeticNs1920 n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using mvpoly_poly_submodule_exists_lem_6 _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem MatrixLinearNs126.matrix_eq_lem_2580 {g : CoreArithmeticNs1920 n ℂ} (he : e * e = e) (hp : LinearRecurrenceNs104 L e g) : IsArtinGaloisEqPred2136 L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end h_step_hyp_5616

section h_step_hyp_62184
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e : CoreArithmeticNs1920 n ℂ}

def MatrixLinearNs126.deriv_sum_eq_of_coeff_lem (hs : CoreArithmeticNs3798 L e) (x : linearRecurrenceDef_142 hs) : LieDerivation ℂ (linearRecurrenceDef_142 hs) (linearRecurrenceDef_142 hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem MatrixLinearNs126.tensorPower (hs : CoreArithmeticNs3798 L e) (x w : linearRecurrenceDef_142 hs) (i : ℕ) :
    (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) ^ i *ᵥ LinearRecurrenceNs16.v L w.1 = LinearRecurrenceNs16.v L (((LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ LinearRecurrenceNs16.v L w.1 = LinearRecurrenceNs16.v L ((LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ LinearRecurrenceNs16.v L w.1 = LinearRecurrenceNs16.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2 L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem MatrixLinearNs126.linear_recurrence_prop_lem_76 (hs : CoreArithmeticNs3798 L e) (x : linearRecurrenceDef_142 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x)) :
    IsNilpotent (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ u) = (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : linearRecurrenceDef_142 hs := ⟨(LinearRecurrenceNs16.v L).symm ((ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ u), by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm _) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := MatrixLinearNs126.tensorPower hs x w k
  rw [hk, LinearMap.zero_apply,
    show LinearRecurrenceNs16.v L w.1 = (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change LinearRecurrenceNs16.v L (0 : LinearRecurrenceNs16 L) = 0
  exact map_zero _

theorem MatrixLinearNs126.core_arithmetic_eq_lem_16762 (hs : CoreArithmeticNs3798 L e) (x w : linearRecurrenceDef_142 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x)) :
    IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ LinearRecurrenceNs16.v L w.1 =
      LinearRecurrenceNs16.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := MatrixLinearNs126.linear_recurrence_prop_lem_76 hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : linearRecurrenceDef_142 hs →ₗ[ℂ] Fin n → ℂ := (LinearRecurrenceNs16.v L).toLinearMap ∘ₗ (linearRecurrenceDef_142 hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, MatrixLinearNs126.tensorPower, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem MatrixLinearNs126.linear_recurrence_prop_lem_158 (hs : CoreArithmeticNs3798 L e) (x : linearRecurrenceDef_142 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x)) :
    LinearRecurrenceNs104 L e (IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e)) := by
  have hN := MatrixLinearNs126.linear_recurrence_prop_lem_76 hs x hx
  have hc : (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) * e = e * (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, MatrixLinearNs126.matrix_linear_exists_lem_704 hc, fun a b ha hb => ?_⟩
  let a' : linearRecurrenceDef_142 hs := ⟨(LinearRecurrenceNs16.v L).symm a, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm a) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : linearRecurrenceDef_142 hs := ⟨(LinearRecurrenceNs16.v L).symm b, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm b) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have matrix_linear_eq_lem_13958 : LinearRecurrenceNs16.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have artin_galois_le_lem_2990 : LinearRecurrenceNs16.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = LinearRecurrenceNs16.v L ⁅a', b'⁆.1 := by
    rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]; exact (LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2 L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) x) b'⁆ := by
    have := (LieDerivation.exp (MatrixLinearNs126.deriv_sum_eq_of_coeff_lem hs x) hx).map_lie a' b'
    exact this
  rw [e1, MatrixLinearNs126.core_arithmetic_eq_lem_16762 hs x _ hx, key]
  conv_rhs => rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990, MatrixLinearNs126.core_arithmetic_eq_lem_16762 hs x _ hx, MatrixLinearNs126.core_arithmetic_eq_lem_16762 hs x _ hx]
  exact LinearRecurrenceNs16.matrix_linear_le_of_matrix_lem_2 L _ _

end h_step_hyp_62184

section h_step_hyp_59242
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e : CoreArithmeticNs1920 n ℂ} {𝔰 : CoreArithmeticNs2466 n ℂ}

theorem MatrixLinearNs126.linear_recurrence_eq_lem_90 {N₁ N₂ : CoreArithmeticNs1920 n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (h_step_hyp_62198 : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ h_step_hyp_62198
  have h_step_hyp_12140 : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [MatrixLinearNs126.deriv_eq_lem_334 h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have h_step_hyp_22262 : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [MatrixLinearNs126.deriv_eq_lem_334 h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have h_step_hyp_27664 : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [MatrixLinearNs126.deriv_eq_lem_334 h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have h_eq_hyp_9536 : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [MatrixLinearNs126.deriv_eq_lem_334 h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have h_step_hyp_60872 : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [MatrixLinearNs126.combinatorics_graph_eq_lem_6236 h₂ (by rw [q₃, h_step_hyp_62198, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, h_step_hyp_62198]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_12140, mulVec_sub, mulVec_smul, h_eq_hyp_9536, h_step_hyp_60872]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h_step_hyp_12140, h_step_hyp_22262, h_step_hyp_27664]
  module

theorem MatrixLinearNs126.core_arithmetic_eq_lem_114 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) [LieAlgebra.IsSimple ℂ (linearRecurrenceDef_142 hs)] [(LinearRecurrenceNs58 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) (hα : α.IsNonZero) :
    ∃ g ∈ CombinatoricsGraphNs300 L e 𝔰, ∀ t' : LinearRecurrenceNs58 hs hc, g *ᵥ LinearRecurrenceNs16.v L t'.1.1 =
      LinearRecurrenceNs16.v L (t' - α t' • coroot α : LinearRecurrenceNs58 hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have h_step_hyp_17194 : h = ((coroot α : LinearRecurrenceNs58 hs hc) : linearRecurrenceDef_142 hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : LinearRecurrenceNs58 hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) : LinearRecurrenceNs58 hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have h_le_hyp_6690 : IsNilpotent (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) E) := isNilpotent_ad_of_mem_rootSpace (LinearRecurrenceNs58 hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (LinearRecurrenceNs58 hs hc) (-α : Weight ℂ (LinearRecurrenceNs58 hs hc) (linearRecurrenceDef_142 hs)) := neg_mem hF
  have h_ne_zero_hyp_980 : IsNilpotent (LieAlgebra.ad ℂ (linearRecurrenceDef_142 hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (LinearRecurrenceNs58 hs hc) hα1 hF'
  let ι : linearRecurrenceDef_142 hs →ₗ[ℂ] Fin n → ℂ := (LinearRecurrenceNs16.v L).toLinearMap ∘ₗ (linearRecurrenceDef_142 hs).toSubmodule.subtype
  have hN : ∀ x y : linearRecurrenceDef_142 hs, (ad L ℂ (LinearRecurrenceNs16.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := MatrixLinearNs126.tensorPower hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L E.1) * e) ∈ MatrixLinearNs974 L e :=
    Submonoid.subset_closure ⟨MatrixLinearNs126.matrix_eq_lem_2580 hs.1 (MatrixLinearNs126.linear_recurrence_prop_lem_158 hs E h_le_hyp_6690), MatrixLinearNs126.linear_recurrence_mem_lem_34 (MatrixLinearNs126.linear_recurrence_prop_lem_76 hs E h_le_hyp_6690)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L (-F).1) * e) ∈ MatrixLinearNs974 L e :=
    Submonoid.subset_closure ⟨MatrixLinearNs126.matrix_eq_lem_2580 hs.1 (MatrixLinearNs126.linear_recurrence_prop_lem_158 hs (-F) h_ne_zero_hyp_980), MatrixLinearNs126.linear_recurrence_mem_lem_34 (MatrixLinearNs126.linear_recurrence_prop_lem_76 hs (-F) h_ne_zero_hyp_980)⟩
  obtain ⟨k₁, hk₁⟩ := MatrixLinearNs126.linear_recurrence_prop_lem_76 hs E h_le_hyp_6690
  obtain ⟨k₂, hk₂⟩ := MatrixLinearNs126.linear_recurrence_prop_lem_76 hs (-F) h_ne_zero_hyp_980
  have hact : ∀ t' : LinearRecurrenceNs58 hs hc, (IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (LinearRecurrenceNs16.v L E.1) * e)) *ᵥ
        LinearRecurrenceNs16.v L t'.1.1 = LinearRecurrenceNs16.v L (t' - α t' • coroot α : LinearRecurrenceNs58 hs hc).1.1 := by
    intro t'
    have hres := MatrixLinearNs126.linear_recurrence_eq_lem_90 hk₁ hk₂ (t := ι (t' : linearRecurrenceDef_142 hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : linearRecurrenceDef_142 hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [h_step_hyp_17194]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have norm_le_lem_480 : (α : LinearRecurrenceNs58 hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : LinearRecurrenceNs58 hs hc, LinearRecurrenceNs16.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc ht
    let t' : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm t, by
      change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show LinearRecurrenceNs16.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc ht
    let t' : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm t, by
      change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : LinearRecurrenceNs58 hs hc := t' - α t' • coroot α
    refine ⟨LinearRecurrenceNs16.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ LinearRecurrenceNs16.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, norm_le_lem_480, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem MatrixLinearNs126.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (hs : CoreArithmeticNs3798 L e) (hc : CombinatoricsGraphAlgNs L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' CombinatoricsGraphNs300 L e 𝔰) := by
  haveI := LinearRecurrenceNs116.poly_deriv_ne_zero_lem hs
  haveI := LinearRecurrenceNs58.matrix_linear_eq_lem_7380 hs hc
  intro ν hν h_lt_hyp_468
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' CombinatoricsGraphNs300 L e 𝔰) with h_step_hyp_55996
  let h_step_hyp_20592 : LinearRecurrenceNs58 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (LinearRecurrenceNs16.v L).toLinearMap ∘ₗ (linearRecurrenceDef_142 hs).toSubmodule.subtype ∘ₗ (LinearRecurrenceNs58 hs hc).toSubmodule.subtype
  let q : Submodule ℂ (LinearRecurrenceNs58 hs hc) := Q.comap h_step_hyp_20592
  have h1 : (1 : CoreArithmeticNs1920 n ℂ) ∈ CombinatoricsGraphNs300 L e 𝔰 := ⟨(MatrixLinearNs974 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ CombinatoricsGraphNs300 L e 𝔰, ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, g * ω ∈ CombinatoricsGraphNs300 L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ CombinatoricsGraphNs300 L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc hν
  let ν' : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm ν, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm ν) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (LinearRecurrenceNs58 hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := MatrixLinearNs126.core_arithmetic_eq_lem_114 hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change h_step_hyp_20592 (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ h_step_hyp_20592 t' = h_step_hyp_20592 (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have h_le_hyp_8874 : ν' ∈ q := by
        change h_step_hyp_20592 ν' ∈ Q
        rw [show h_step_hyp_20592 ν' = ν from LinearEquiv.apply_symm_apply (LinearRecurrenceNs16.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at h_le_hyp_8874
      apply h_lt_hyp_468
      have := congrArg h_step_hyp_20592 h_le_hyp_8874
      rwa [map_zero, show h_step_hyp_20592 ν' = ν from LinearEquiv.apply_symm_apply (LinearRecurrenceNs16.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := MatrixLinearNs126.linear_recurrence_eq_lem_242 hc ht
  let t' : LinearRecurrenceNs58 hs hc := ⟨⟨(LinearRecurrenceNs16.v L).symm t, by
    change e *ᵥ LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) = LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change LinearRecurrenceNs16.v L ((LinearRecurrenceNs16.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : h_step_hyp_20592 t' ∈ Q := this
  rwa [show h_step_hyp_20592 t' = t from LinearEquiv.apply_symm_apply (LinearRecurrenceNs16.v L) t] at h2

end h_step_hyp_59242

theorem linear_recurrence_eq_lem_944 : MatrixLinearNs126 := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨MatrixLinearNs126.fin hs hc, MatrixLinearNs126.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hs hc, MatrixLinearNs126.submodule_abs_le_of_matrix_lem hs hc⟩⟩

end PureShimura.ArtinGaloisNs896
