import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix PureShimura.L Module
open PureShimura.PolynomialRingsNs606 (CoreArithmeticNs2466 matrix_linear_prop_lem_2132 PolynomialRingsNs1070 MatrixLinearNs120)

section
variable {n : ℕ}

theorem linear_recurrence_eq_lem_478 {L : MatrixMatrixSumStruct n} (K : Type) [Field K] [CharZero K] :
    matrix_linear_mem_lem_2370 L K = (matrix_linear_mem_lem_2370 L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [matrix_linear_mem_lem_2370]

theorem det_ne_zero_lem_72 (D : PolynomialRingsNs280) (K : Type) [Field K] [CharZero K] : (matrix_linear_mem_lem_2370 D.L K).det ≠ 0 := by
  have hR : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (matrix_linear_mem_lem_2370 D.L ℝ).det = 0 := by
      rw [linear_recurrence_eq_lem_478 (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [linear_recurrence_eq_lem_478 (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem linear_recurrence_eq_zero_lem_34 (D : PolynomialRingsNs280) {K : Type} [Field K] [CharZero K] (u : IsPolynomialRingsEqPred490 D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have core_arithmetic_eq_lem_15176 : u ᵥ* matrix_linear_mem_lem_2370 D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← matrix_linear_eq_lem_12614, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_72 D K) core_arithmetic_eq_lem_15176

theorem linear_recurrence_eq_lem_124 {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (μ : CoreArithmeticNs1920 n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : IsPolynomialRingsEqPred490 n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [matrix_eq_lem_1910, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 x z, mulVec_neg]

theorem linear_recurrence_eq_lem_286 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) (hc : D.cen 𝔱 = 𝔱) (hδ : Lie.MatrixLinearNs34 D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : CoreArithmeticNs1920 D.n ℚ) (hω : ω ∈ W.IsMvpolyPolyExistsPred54 D) : δ * ω = ω * δ := by
  have h_mem_hyp_2060 : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [PolynomialRingsNs280.cen, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : MatrixLinearNs2814 D.L δ := hδ.2
  have hm' : MatrixLinearNs2814 D.L δ' := hm.core_arithmetic_eq_lem_90 e
  have h_step_hyp_25444 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have val_fld_852 : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, h_step_hyp_25444, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, h_step_hyp_25444]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (h_mem_hyp_2060 _).2 fun x hx => by
      rw [mulVec_mulVec, ← h_step_hyp_25444, ← mulVec_mulVec, (h_mem_hyp_2060 t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (h_mem_hyp_2060 _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← val_fld_852, ← mulVec_mulVec, matrix_eq_lem_1910, mulVec_neg, mulVec_mulVec, val_fld_852, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply linear_recurrence_eq_zero_lem_34 D
    intro y
    rw [linear_recurrence_eq_lem_124 μ val_fld_852, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, val_fld_852, mul_assoc, val_fld_852, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have core_arithmetic_ne_zero_lem_264 : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ core_arithmetic_ne_zero_lem_264)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def LinearRecurrenceStruct28 {n : ℕ} (_L : MatrixMatrixSumStruct n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem linear_recurrence_eq_lem_992 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [matrix_linear_eq_lem_13338, map_add, add_mulVec]
  rfl

theorem linear_recurrence_eq_lem_1014 (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance h_step_hyp_49398 : AddCommGroup (LinearRecurrenceStruct28 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance h_step_hyp_17912 : LieRing (LinearRecurrenceStruct28 L) :=
  { (inferInstance : AddCommGroup (LinearRecurrenceStruct28 L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => linear_recurrence_eq_lem_992 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => matrix_linear_eq_zero_lem_986 (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => linear_recurrence_eq_lem_1014 L x y z }
instance h_step_hyp_59846 : Module ℂ (LinearRecurrenceStruct28 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance h_step_hyp_12424 : LieAlgebra ℂ (LinearRecurrenceStruct28 L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance h_finite_hyp_164 : FiniteDimensional ℂ (LinearRecurrenceStruct28 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def linearRecurrenceDef_172 : (Fin n → ℂ) ≃ₗ[ℂ] LinearRecurrenceStruct28 L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem linear_recurrence_eq_lem_114 (x y : Fin n → ℂ) : ⁅linearRecurrenceDef_172 L x, linearRecurrenceDef_172 L y⁆ = linearRecurrenceDef_172 L (ad L ℂ x *ᵥ y) := rfl

theorem linear_recurrence_eq_lem_356 (x y : Fin n → ℂ) :
    killingForm ℂ (LinearRecurrenceStruct28 L) (linearRecurrenceDef_172 L x) (linearRecurrenceDef_172 L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (linearRecurrenceDef_172 L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [linear_recurrence_eq_lem_114, linear_recurrence_eq_lem_114, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem ideal_submodule_eq_zero_lem_10 (D : PolynomialRingsNs280) : LieAlgebra.IsKilling ℂ (LinearRecurrenceStruct28 D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (linearRecurrenceDef_172 D.L).symm x = 0 := by
    apply linear_recurrence_eq_zero_lem_34 D (K := ℂ)
    intro y
    have := hx (linearRecurrenceDef_172 D.L y) (LieSubmodule.mem_top _)
    rw [← (linearRecurrenceDef_172 D.L).apply_symm_apply x, linear_recurrence_eq_lem_356, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (linearRecurrenceDef_172 D.L) h0

instance h_step_hyp_42040 (D : PolynomialRingsNs280) : LieAlgebra.IsKilling ℂ (LinearRecurrenceStruct28 D.L) := ideal_submodule_eq_zero_lem_10 D

section
variable (D : PolynomialRingsNs280)
local notation "𝕍" => LinearRecurrenceStruct28 D.L

def idealAbsDef_14 : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem linear_recurrence_eq_lem_520 : (idealAbsDef_14 D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem ideal_submodule_eq_lem_12 : sSup (idealAbsDef_14 D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem ideal_submodule_eq_lem (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def idealSubmoduleIdealDef (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (ideal_submodule_eq_lem D I)

variable {D}

theorem ideal_submodule_eq_zero_lem_4 {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : idealSubmoduleIdealDef D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem ideal_submodule_eq_zero_lem {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : idealSubmoduleIdealDef D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem ideal_submodule_mem_lem_8 (I : LieIdeal ℂ 𝕍) (x : 𝕍) : idealSubmoduleIdealDef D I x ∈ I := Submodule.projection_apply_mem _ x

theorem ideal_submodule_mem_lem (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - idealSubmoduleIdealDef D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem linear_recurrence_eq_of_ideal_lem_6 (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : idealSubmoduleIdealDef D I ⁅a, x⁆ = ⁅a, idealSubmoduleIdealDef D I x⁆ := by
  have e : x = idealSubmoduleIdealDef D I x + (x - idealSubmoduleIdealDef D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [ideal_submodule_eq_zero_lem_4 (I.lie_mem (ideal_submodule_mem_lem_8 I x)), ideal_submodule_eq_zero_lem (I.killingCompl.lie_mem (ideal_submodule_mem_lem I x)), add_zero]

theorem ideal_eq_zero_lem_6 {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem linear_recurrence_le_of_ideal_lem {I J : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) (matrix_eq_zero_lem_168 : J ∈ idealAbsDef_14 D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI matrix_eq_zero_lem_168 h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have sqrtNormIntegralDef : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨sqrtNormIntegralDef, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem submodule_le_lem_8 {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ idealAbsDef_14 D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← ideal_submodule_eq_lem_12 D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem ideal_sum_eq_zero_lem_2 : ∑ I ∈ (linear_recurrence_eq_lem_520 D).toFinset, idealSubmoduleIdealDef D I = LinearMap.id := by
  apply submodule_le_lem_8
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, ideal_submodule_eq_zero_lem_4 hx, LinearMap.id_apply]
  · intro I hI hIK
    exact ideal_submodule_eq_zero_lem (linear_recurrence_le_of_ideal_lem ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((linear_recurrence_eq_lem_520 D).mem_toFinset.2 hK) h

theorem linear_recurrence_eq_zero_of_ideal_lem {I J : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) (matrix_eq_zero_lem_168 : J ∈ idealAbsDef_14 D) (h : I ≠ J) :
    idealSubmoduleIdealDef D I ∘ₗ idealSubmoduleIdealDef D J = 0 :=
  LinearMap.ext fun x => ideal_submodule_eq_zero_lem (linear_recurrence_le_of_ideal_lem hI matrix_eq_zero_lem_168 h (ideal_submodule_mem_lem_8 J x))
end

section
variable {D : PolynomialRingsNs280}
local notation "𝕍" => LinearRecurrenceStruct28 D.L
local notation "𝕛" => linearRecurrenceDef_172 D.L

theorem matrix_eq_lem_2356 {A B : CoreArithmeticNs1920 D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem ideal_eq_lem_214 (a : IsPolynomialRingsEqPred490 D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def idealMatrixIdealDef (I : LieIdeal ℂ 𝕍) : CoreArithmeticNs1920 D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ idealSubmoduleIdealDef D I ∘ₗ (𝕛).toLinearMap)

theorem ideal_matrix_eq_lem_2 (I : LieIdeal ℂ 𝕍) (x : IsPolynomialRingsEqPred490 D.n ℂ) : idealMatrixIdealDef I *ᵥ x = (𝕛).symm (idealSubmoduleIdealDef D I (𝕛 x)) := by
  rw [idealMatrixIdealDef, LinearMap.toMatrix'_mulVec]
  rfl

def IsIdealSubmoduleIdealIffPred (I : LieIdeal ℂ 𝕍) : CoreArithmeticNs2466 D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem linear_recurrence_iff_of_ideal_lem_6 {I : LieIdeal ℂ 𝕍} {x : IsPolynomialRingsEqPred490 D.n ℂ} : x ∈ IsIdealSubmoduleIdealIffPred I ↔ 𝕛 x ∈ I := Iff.rfl

theorem ideal_submodule_matrix_iff_lem (W : CoreArithmeticNs2466 D.n ℂ) : matrix_linear_prop_lem_2132 D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem ideal_mem_lem_106 (I : LieIdeal ℂ 𝕍) : matrix_linear_prop_lem_2132 D.L (IsIdealSubmoduleIdealIffPred I) = ⊤ := by
  rw [ideal_submodule_matrix_iff_lem]
  intro b hb x
  rw [linear_recurrence_iff_of_ideal_lem_6]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def idealDef_288 (W : CoreArithmeticNs2466 D.n ℂ) (hW : matrix_linear_prop_lem_2132 D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [matrix_eq_lem_1910]
      exact W.neg_mem ((ideal_submodule_matrix_iff_lem W).1 hW w hw _) }

theorem linear_recurrence_iff_lem_56 {W : CoreArithmeticNs2466 D.n ℂ} {hW : matrix_linear_prop_lem_2132 D.L W = ⊤} {v : 𝕍} : v ∈ idealDef_288 W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem ideal_iff_lem_50 (W : CoreArithmeticNs2466 D.n ℂ) (hW : matrix_linear_prop_lem_2132 D.L W = ⊤) : IsIdealSubmoduleIdealIffPred (idealDef_288 W hW) = W := by
  ext x
  rw [linear_recurrence_iff_of_ideal_lem_6, linear_recurrence_iff_lem_56, LinearEquiv.symm_apply_apply]

theorem linear_recurrence_iff_of_ideal_lem_4 {I : LieIdeal ℂ 𝕍} : IsIdealSubmoduleIdealIffPred I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v core_arithmetic_eq_lem_15176
    have : (𝕛).symm v ∈ IsIdealSubmoduleIdealIffPred I := by rw [linear_recurrence_iff_of_ideal_lem_6, LinearEquiv.apply_symm_apply]; exact core_arithmetic_eq_lem_15176
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [linear_recurrence_iff_of_ideal_lem_6]

theorem linear_recurrence_iff_of_ideal_lem_2 {I J : LieIdeal ℂ 𝕍} : IsIdealSubmoduleIdealIffPred I ≤ IsIdealSubmoduleIdealIffPred J ↔ I ≤ J := by
  constructor
  · intro h v core_arithmetic_eq_lem_15176
    have := h (show (𝕛).symm v ∈ IsIdealSubmoduleIdealIffPred I by rw [linear_recurrence_iff_of_ideal_lem_6, LinearEquiv.apply_symm_apply]; exact core_arithmetic_eq_lem_15176)
    rwa [linear_recurrence_iff_of_ideal_lem_6, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem linear_recurrence_iff_of_ideal_lem (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ matrix_linear_prop_lem_2132 D.L W = ⊤) (IsIdealSubmoduleIdealIffPred I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (linear_recurrence_iff_of_ideal_lem_4.1 h), ideal_mem_lem_106 I⟩, fun W hW hle => ?_⟩
    have matrix_eq_zero_lem_168 : idealDef_288 W hW.2 ≤ I := by rw [← linear_recurrence_iff_of_ideal_lem_2, ideal_iff_lem_50]; exact hle
    rcases hI.le_iff.1 matrix_eq_zero_lem_168 with h | h
    · exact absurd (by rw [← ideal_iff_lem_50 W hW.2, h, linear_recurrence_iff_of_ideal_lem_4]) hW.1
    · rw [← h, ideal_iff_lem_50]
  · intro hm
    refine ⟨fun h => hm.1.1 (linear_recurrence_iff_of_ideal_lem_4.2 h), fun J matrix_eq_zero_lem_168 => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (linear_recurrence_iff_of_ideal_lem_4.1 h'), ideal_mem_lem_106 J⟩ (linear_recurrence_iff_of_ideal_lem_2.2 matrix_eq_zero_lem_168.le)
    exact matrix_eq_zero_lem_168.not_ge (linear_recurrence_iff_of_ideal_lem_2.1 this)

theorem matrix_eq_of_ideal_lem_4 (I : LieIdeal ℂ 𝕍) : LinearMap.range (idealMatrixIdealDef I).mulVecLin = IsIdealSubmoduleIdealIffPred I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, ideal_matrix_eq_lem_2, linear_recurrence_iff_of_ideal_lem_6, LinearEquiv.apply_symm_apply]
    exact ideal_submodule_mem_lem_8 I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, ideal_matrix_eq_lem_2, ideal_submodule_eq_zero_lem_4 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem linear_recurrence_eq_of_ideal_lem_10 {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) : MatrixLinearNs120 D (idealMatrixIdealDef I) := by
  refine ⟨matrix_eq_lem_2356 fun x => ?_, fun a => matrix_eq_lem_2356 fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, ideal_matrix_eq_lem_2, ideal_matrix_eq_lem_2, LinearEquiv.apply_symm_apply, ideal_submodule_eq_zero_lem_4 (ideal_submodule_mem_lem_8 I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ideal_matrix_eq_lem_2, ideal_matrix_eq_lem_2, ← ideal_eq_lem_214]
    congr 1
    rw [← linear_recurrence_eq_of_ideal_lem_6]
    rfl
  · rw [PolynomialRingsNs1070, matrix_eq_of_ideal_lem_4]
    exact (linear_recurrence_iff_of_ideal_lem I).1 hI
end

section
variable {D : PolynomialRingsNs280}
local notation "𝕍" => LinearRecurrenceStruct28 D.L
local notation "𝕛" => linearRecurrenceDef_172 D.L

theorem linear_recurrence_exists_lem_30 {ε : CoreArithmeticNs1920 D.n ℂ} (h : MatrixLinearNs120 D ε) : ∃ I ∈ idealAbsDef_14 D, ε = idealMatrixIdealDef I := by
  obtain ⟨coreArithmeticDef_2274, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ matrix_linear_prop_lem_2132 D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : matrix_linear_prop_lem_2132 D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : idealDef_288 _ hW ∈ idealAbsDef_14 D := (linear_recurrence_iff_of_ideal_lem _).2 (by rw [ideal_iff_lem_50]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have integralDef_28 : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have h_step_hyp_35278 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have h_eq_hyp_2504 : ∀ v, f v ∈ idealDef_288 _ hW := fun v => by
    rw [linear_recurrence_iff_lem_56, integralDef_28, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have artin_galois_prop_of_ideal_lem_22 : ∀ v, f (f v) = f v := fun v => by
    rw [integralDef_28, integralDef_28, LinearEquiv.symm_apply_apply, mulVec_mulVec, coreArithmeticDef_2274]
  have fix : ∀ v ∈ idealDef_288 _ hW, f v = v := by
    intro v core_arithmetic_eq_lem_15176
    rw [linear_recurrence_iff_lem_56] at core_arithmetic_eq_lem_15176
    obtain ⟨w, hw⟩ := core_arithmetic_eq_lem_15176
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [integralDef_28, e1, mulVec_mulVec, coreArithmeticDef_2274, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = idealSubmoduleIdealDef D (idealDef_288 _ hW) := by
    apply submodule_le_lem_8
    intro K hK x hx
    by_cases hKI : K = idealDef_288 _ hW
    · subst hKI
      rw [fix x hx, ideal_submodule_eq_zero_lem_4 hx]
    · rw [ideal_submodule_eq_zero_lem (linear_recurrence_le_of_ideal_lem hI hK (Ne.symm hKI) hx)]
      apply ideal_eq_zero_lem_6
      intro z
      have complexAnalyticDef_58 : z = f z + (z - f z) := by abel
      rw [complexAnalyticDef_58, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← h_step_hyp_35278]
        have m : ⁅x, f z⁆ ∈ K ⊓ idealDef_288 _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (idealDef_288 _ hW).lie_mem (h_eq_hyp_2504 z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← h_step_hyp_35278, fb, map_sub, artin_galois_prop_of_ideal_lem_22, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply matrix_eq_lem_2356
  intro x
  rw [ideal_matrix_eq_lem_2, ← key, integralDef_28, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem linear_recurrence_eq_of_ideal_lem_14 {I J : LieIdeal ℂ 𝕍} (h : idealMatrixIdealDef I = idealMatrixIdealDef J) : I = J := by
  have := congrArg (fun A : CoreArithmeticNs1920 D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [matrix_eq_of_ideal_lem_4] at this
  exact le_antisymm (linear_recurrence_iff_of_ideal_lem_2.1 this.le) (linear_recurrence_iff_of_ideal_lem_2.1 this.ge)

theorem ideal_matrix_sum_eq_zero_lem : ∑ I ∈ (linear_recurrence_eq_lem_520 D).toFinset, idealMatrixIdealDef I = 1 := by
  apply matrix_eq_lem_2356
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, ideal_matrix_eq_lem_2]
  rw [← map_sum, ← LinearMap.sum_apply, ideal_sum_eq_zero_lem_2, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem linear_recurrence_eq_zero_of_ideal_lem_4 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) (matrix_eq_zero_lem_168 : J ∈ idealAbsDef_14 D) (h : I ≠ J) :
    idealMatrixIdealDef I * idealMatrixIdealDef J = 0 := by
  apply matrix_eq_lem_2356
  intro x
  rw [← mulVec_mulVec, ideal_matrix_eq_lem_2, ideal_matrix_eq_lem_2, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (linear_recurrence_eq_zero_of_ideal_lem hI matrix_eq_zero_lem_168 h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : PolynomialRingsNs280}
local notation "𝕍" => LinearRecurrenceStruct28 D.L
local notation "𝕛" => linearRecurrenceDef_172 D.L

theorem linear_recurrence_eq_lem_630 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem linear_recurrence_eq_lem_388 {ω : CoreArithmeticNs1920 D.n ℚ} (hω : ω ∈ W.IsMvpolyPolyExistsPred54 D) (a : IsPolynomialRingsEqPred490 D.n ℂ) :
    CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω * ad D.L ℂ a = ad D.L ℂ a * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω := by
  have hb : ∀ z : IsPolynomialRingsEqPred490 D.n ℚ, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [linear_recurrence_eq_lem_630]; rfl
    have em : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [matrix_linear_eq_lem_13338, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, matrix_linear_eq_lem_13338] at this
  exact this

def matrixDef_768 (X : CoreArithmeticNs1920 D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem linear_recurrence_eq_lem_534 (X : CoreArithmeticNs1920 D.n ℂ) (v : 𝕍) : matrixDef_768 X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem linear_recurrence_eq_lem_596 {X : CoreArithmeticNs1920 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    matrixDef_768 X ⁅a, v⁆ = ⁅a, matrixDef_768 X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem linear_recurrence_eq_lem_650 {X : CoreArithmeticNs1920 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    matrixDef_768 X ⁅u, v⁆ = ⁅matrixDef_768 X u, v⁆ := by
  rw [← lie_skew, map_neg, linear_recurrence_eq_lem_596 hX, lie_skew]

theorem linear_recurrence_eq_zero_of_ideal_lem_2 {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : idealSubmoduleIdealDef D K u = 0 := by
  apply ideal_eq_zero_lem_6
  intro z
  have complexAnalyticDef_58 : z = idealSubmoduleIdealDef D K z + (z - idealSubmoduleIdealDef D K z) := by abel
  rw [complexAnalyticDef_58, lie_add]
  have h1 : ⁅idealSubmoduleIdealDef D K u, idealSubmoduleIdealDef D K z⁆ = 0 := by
    have norm_sum_le_lem_4 : idealSubmoduleIdealDef D K u = u - (u - idealSubmoduleIdealDef D K u) := by abel
    rw [norm_sum_le_lem_4, sub_lie, h _ (ideal_submodule_mem_lem_8 K z)]
    have m : ⁅u - idealSubmoduleIdealDef D K u, idealSubmoduleIdealDef D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (ideal_submodule_mem_lem_8 K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (ideal_submodule_mem_lem K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅idealSubmoduleIdealDef D K u, z - idealSubmoduleIdealDef D K z⁆ = 0 := by
    have m : ⁅idealSubmoduleIdealDef D K u, z - idealSubmoduleIdealDef D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (ideal_submodule_mem_lem_8 K u)), K.killingCompl.lie_mem (ideal_submodule_mem_lem K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem linear_recurrence_mem_of_ideal_lem {X : CoreArithmeticNs1920 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D)
    {x : 𝕍} (hx : x ∈ I) : matrixDef_768 X x ∈ I := by
  have e : matrixDef_768 X x = ∑ K ∈ (linear_recurrence_eq_lem_520 D).toFinset, idealSubmoduleIdealDef D K (matrixDef_768 X x) := by
    rw [← LinearMap.sum_apply, ideal_sum_eq_zero_lem_2, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact ideal_submodule_mem_lem_8 I _
  · intro K hK hKI
    apply linear_recurrence_eq_zero_of_ideal_lem_2
    intro w hw
    rw [← linear_recurrence_eq_lem_650 hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((linear_recurrence_eq_lem_520 D).mem_toFinset.2 hI) h

theorem linear_recurrence_mem_of_ideal_lem_2 {X : CoreArithmeticNs1920 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ idealAbsDef_14 D) : ∃ c : ℂ, ∀ x ∈ I, matrixDef_768 X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, matrixDef_768 X x ∈ LieSubmodule.toSubmodule I := fun x hx => linear_recurrence_mem_of_ideal_lem hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((matrixDef_768 X).restrict hinv)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (matrixDef_768 X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [linear_recurrence_eq_lem_596 hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have h_step_hyp_4904 : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val core_arithmetic_eq_lem_15176.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact core_arithmetic_eq_lem_15176.2 (Subtype.ext hm)
  have h_eq_hyp_6382 : E = I := (hI.le_iff.1 hE).resolve_left h_step_hyp_4904
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := h_eq_hyp_6382 ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : PolynomialRingsNs280}
local notation "𝕍" => LinearRecurrenceStruct28 D.L
local notation "𝕛" => linearRecurrenceDef_172 D.L

def IsIdealIdealExistsPred10 (I : LieIdeal ℂ 𝕍) (X : CoreArithmeticNs1920 D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ IsIdealSubmoduleIdealIffPred I, X *ᵥ x = c • x

theorem linear_recurrence_exists_of_ideal_lem_4 {X : CoreArithmeticNs1920 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ idealAbsDef_14 D) : ∃ c, IsIdealIdealExistsPred10 I X c := by
  obtain ⟨c, hc⟩ := linear_recurrence_mem_of_ideal_lem_2 hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (linear_recurrence_iff_of_ideal_lem_6.1 hx))
  rw [linear_recurrence_eq_lem_534, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem linear_recurrence_eq_lem_200 {X Y : CoreArithmeticNs1920 D.n ℂ} (h : ∀ K ∈ idealAbsDef_14 D, ∀ x ∈ IsIdealSubmoduleIdealIffPred K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : matrixDef_768 X = matrixDef_768 Y := submodule_le_lem_8 fun K hK v core_arithmetic_eq_lem_15176 => by
    rw [linear_recurrence_eq_lem_534, linear_recurrence_eq_lem_534, h K hK _ (by rw [linear_recurrence_iff_of_ideal_lem_6, LinearEquiv.apply_symm_apply]; exact core_arithmetic_eq_lem_15176)]
  apply matrix_eq_lem_2356
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [linear_recurrence_eq_lem_534, linear_recurrence_eq_lem_534, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem linear_recurrence_eq_of_ideal_lem_16 (I : LieIdeal ℂ 𝕍) : IsIdealIdealExistsPred10 I (idealMatrixIdealDef I) 1 := fun x hx => by
  rw [ideal_matrix_eq_lem_2, ideal_submodule_eq_zero_lem_4 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem sum_mem_of_ideal_lem_4 {I K : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) (hK : K ∈ idealAbsDef_14 D) (h : K ≠ I) : IsIdealIdealExistsPred10 K (idealMatrixIdealDef I) 0 :=
  fun x hx => by
    rw [ideal_matrix_eq_lem_2, ideal_submodule_eq_zero_lem (linear_recurrence_le_of_ideal_lem hI hK (Ne.symm h) (linear_recurrence_iff_of_ideal_lem_6.1 hx)), map_zero, zero_smul]

theorem sum_mem_lem_1146 {ι : Type} (s : Finset ι) (A : ι → CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem submodule_mem_lem_190 {ω : CoreArithmeticNs1920 D.n ℚ} (hω : ω ∈ W.IsMvpolyPolyExistsPred54 D) :
    CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω ∈ Submodule.span ℂ (((linear_recurrence_eq_lem_520 D).toFinset.image idealMatrixIdealDef : Finset (CoreArithmeticNs1920 D.n ℂ)) : Set (CoreArithmeticNs1920 D.n ℂ)) := by
  classical
  have hX := linear_recurrence_eq_lem_388 hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ idealAbsDef_14 D → IsIdealIdealExistsPred10 I (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) c := by
    intro I
    by_cases hI : I ∈ idealAbsDef_14 D
    · obtain ⟨c, hc⟩ := linear_recurrence_exists_of_ideal_lem_4 hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω = ∑ I ∈ (linear_recurrence_eq_lem_520 D).toFinset, c I • idealMatrixIdealDef I := by
    apply linear_recurrence_eq_lem_200
    intro K hK x hx
    rw [sum_mem_lem_1146, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, linear_recurrence_eq_of_ideal_lem_16 K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, sum_mem_of_ideal_lem_4 ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((linear_recurrence_eq_lem_520 D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem submodule_mem_lem_428 {X : CoreArithmeticNs1920 D.n ℂ}
    (hX : ∀ z : IsPolynomialRingsEqPred490 D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let MatrixLinearNs2294 : Basis.ofVectorSpaceIndex ℚ ℂ → CoreArithmeticNs1920 D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (MatrixLinearNs2294 α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, MatrixLinearNs2294, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨MatrixLinearNs2294 α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : CoreArithmeticNs1920 D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, MatrixLinearNs2294]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : PolynomialRingsNs280}
local notation "𝕍" => LinearRecurrenceStruct28 D.L
local notation "𝕛" => linearRecurrenceDef_172 D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem ideal_submodule_mem_lem_2 {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) : idealMatrixIdealDef I ∈ Submodule.span ℂ (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D) := by
  apply submodule_mem_lem_428
  intro z
  rw [linear_recurrence_eq_lem_630]
  exact (linear_recurrence_eq_of_ideal_lem_10 hI).2.1 _

theorem linear_recurrence_prop_of_ideal_lem {I : LieIdeal ℂ 𝕍} {X Y : CoreArithmeticNs1920 D.n ℂ} {c d : ℂ} (h : IsIdealIdealExistsPred10 I X c) (h' : IsIdealIdealExistsPred10 I Y d) :
    IsIdealIdealExistsPred10 I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem linear_recurrence_prop_of_ideal_lem_6 {I : LieIdeal ℂ 𝕍} {X : CoreArithmeticNs1920 D.n ℂ} {c : ℂ} (a : ℂ) (h : IsIdealIdealExistsPred10 I X c) :
    IsIdealIdealExistsPred10 I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem linear_recurrence_prop_of_ideal_lem_2 {I : LieIdeal ℂ 𝕍} {X Y : CoreArithmeticNs1920 D.n ℂ} {c d : ℂ} (h : IsIdealIdealExistsPred10 I X c) (h' : IsIdealIdealExistsPred10 I Y d) :
    IsIdealIdealExistsPred10 I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem ideal_eq_lem_46 (I : LieIdeal ℂ 𝕍) : IsIdealIdealExistsPred10 I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem ideal_eq_lem_394 (I : LieIdeal ℂ 𝕍) : IsIdealIdealExistsPred10 I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem ideal_exists_lem_32 {I : LieIdeal ℂ 𝕍} {X : CoreArithmeticNs1920 D.n ℂ} {c c' : ℂ} (h : IsIdealIdealExistsPred10 I X c) (e : c = c') : IsIdealIdealExistsPred10 I X c' :=
  e ▸ h

theorem ideal_submodule_exists_lem {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) : ∃ x ∈ IsIdealSubmoduleIdealIffPred I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (linear_recurrence_iff_of_ideal_lem_4.1 h)

theorem linear_recurrence_eq_of_ideal_lem_2 {I : LieIdeal ℂ 𝕍} {X : CoreArithmeticNs1920 D.n ℂ} {c c' : ℂ} (hI : I ∈ idealAbsDef_14 D) (h : IsIdealIdealExistsPred10 I X c)
    (h' : IsIdealIdealExistsPred10 I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := ideal_submodule_exists_lem hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem poly_eq_lem_42 {A : CoreArithmeticNs1920 D.n ℂ} {x : IsPolynomialRingsEqPred490 D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem linear_recurrence_prop_of_ideal_lem_4 {ω : CoreArithmeticNs1920 D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) {c : ℂ} (h : IsIdealIdealExistsPred10 I (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := ideal_submodule_exists_lem hI
  have hcp : Polynomial.aeval (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) ω.charpoly = 0 := by
    have e : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := poly_eq_lem_42 (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def IsLinearRecurrenceMemPred4 (X : CoreArithmeticNs1920 D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem matrix_eq_lem_394 {X Y : CoreArithmeticNs1920 D.n ℂ} (hX : IsLinearRecurrenceMemPred4 X) (hY : IsLinearRecurrenceMemPred4 Y) : IsLinearRecurrenceMemPred4 (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem matrix_mem_lem_224 {X Y : CoreArithmeticNs1920 D.n ℂ} (hX : IsLinearRecurrenceMemPred4 X) (hY : IsLinearRecurrenceMemPred4 Y) : IsLinearRecurrenceMemPred4 (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem matrix_eq_lem_2956 {X : CoreArithmeticNs1920 D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : IsLinearRecurrenceMemPred4 X) : IsLinearRecurrenceMemPred4 (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem linear_recurrence_eq_lem_532 : IsLinearRecurrenceMemPred4 (1 : CoreArithmeticNs1920 D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem ideal_exists_lem_90 (ω : CoreArithmeticNs1920 D.n ℚ) : IsLinearRecurrenceMemPred4 (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem linear_recurrence_exists_of_ideal_lem_2 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) (matrix_eq_zero_lem_168 : J ∈ idealAbsDef_14 D) (h : I ≠ J) :
    ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ c d, IsIdealIdealExistsPred10 I (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) c ∧ IsIdealIdealExistsPred10 J (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D), ∃ c, IsIdealIdealExistsPred10 I X c ∧ IsIdealIdealExistsPred10 J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := linear_recurrence_exists_of_ideal_lem_4 (linear_recurrence_eq_lem_388 hω) hI
      obtain ⟨d, hd⟩ := linear_recurrence_exists_of_ideal_lem_4 (linear_recurrence_eq_lem_388 hω) matrix_eq_zero_lem_168
      exact ⟨c, hc, ideal_exists_lem_32 hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, ideal_eq_lem_394 I, ideal_eq_lem_394 J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, linear_recurrence_prop_of_ideal_lem h1 h3, linear_recurrence_prop_of_ideal_lem h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, linear_recurrence_prop_of_ideal_lem_6 a h1, linear_recurrence_prop_of_ideal_lem_6 a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (ideal_submodule_mem_lem_2 hI)
  have e1 := linear_recurrence_eq_of_ideal_lem_2 hI h1 (linear_recurrence_eq_of_ideal_lem_16 I)
  have e2 := linear_recurrence_eq_of_ideal_lem_2 matrix_eq_zero_lem_168 h2 (sum_mem_of_ideal_lem_4 hI matrix_eq_zero_lem_168 (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem linear_recurrence_exists_of_ideal_lem {K : LieIdeal ℂ 𝕍} (l : List (CoreArithmeticNs1920 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, IsIdealIdealExistsPred10 K X c) :
    ∃ c, IsIdealIdealExistsPred10 K l.prod c := by
  induction l with
  | nil => exact ⟨1, ideal_eq_lem_46 K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, linear_recurrence_prop_of_ideal_lem_2 hc hd⟩

theorem ideal_abs_exists_lem_24 {K : LieIdeal ℂ 𝕍} (l : List (CoreArithmeticNs1920 D.n ℂ)) (h : ∀ X ∈ l, IsIdealIdealExistsPred10 K X 1) : IsIdealIdealExistsPred10 K l.prod 1 := by
  induction l with
  | nil => exact ideal_eq_lem_46 K
  | cons X l ih =>
    rw [List.prod_cons]
    exact ideal_exists_lem_32 (linear_recurrence_prop_of_ideal_lem_2 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem linear_recurrence_prop_of_ideal_lem_8 {K : LieIdeal ℂ 𝕍} (l : List (CoreArithmeticNs1920 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, IsIdealIdealExistsPred10 K X c)
    (h0 : ∃ X ∈ l, IsIdealIdealExistsPred10 K X 0) : IsIdealIdealExistsPred10 K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, h_mem_hyp_2608⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := linear_recurrence_exists_of_ideal_lem l fun Z IsConvexMeasureExistsPred82 => h Z (List.mem_cons_of_mem _ IsConvexMeasureExistsPred82)
      exact ideal_exists_lem_32 (linear_recurrence_prop_of_ideal_lem_2 h_mem_hyp_2608 hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact ideal_exists_lem_32 (linear_recurrence_prop_of_ideal_lem_2 hc (ih (fun Z IsConvexMeasureExistsPred82 => h Z (List.mem_cons_of_mem _ IsConvexMeasureExistsPred82)) ⟨Y, hY', h_mem_hyp_2608⟩)) (mul_zero c)

theorem ideal_abs_mem_lem_12 (l : List (CoreArithmeticNs1920 D.n ℂ)) (h : ∀ X ∈ l, IsLinearRecurrenceMemPred4 X) : IsLinearRecurrenceMemPred4 l.prod := by
  induction l with
  | nil => exact linear_recurrence_eq_lem_532
  | cons X l ih =>
    rw [List.prod_cons]
    exact matrix_eq_lem_394 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem ideal_exists_lem_78 {I : LieIdeal ℂ 𝕍} (hI : I ∈ idealAbsDef_14 D) : ∀ i j, IsAlgebraic ℚ (idealMatrixIdealDef I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : CoreArithmeticNs1920 D.n ℂ, J ∈ idealAbsDef_14 D → J ≠ I →
      IsIdealIdealExistsPred10 I e 1 ∧ IsIdealIdealExistsPred10 J e 0 ∧ (∀ K ∈ idealAbsDef_14 D, ∃ c, IsIdealIdealExistsPred10 K e c) ∧ IsLinearRecurrenceMemPred4 e := by
    intro J
    by_cases matrix_eq_zero_lem_168 : J ∈ idealAbsDef_14 D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := linear_recurrence_exists_of_ideal_lem_2 hI matrix_eq_zero_lem_168.1 (Ne.symm matrix_eq_zero_lem_168.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', IsIdealIdealExistsPred10 K (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) c' →
          IsIdealIdealExistsPred10 K ((c - d)⁻¹ • (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => linear_recurrence_prop_of_ideal_lem_6 _ (linear_recurrence_prop_of_ideal_lem h' (linear_recurrence_prop_of_ideal_lem_6 (-d) (ideal_eq_lem_46 K)))
      refine ⟨(c - d)⁻¹ • (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact ideal_exists_lem_32 (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact ideal_exists_lem_32 (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := linear_recurrence_exists_of_ideal_lem_4 (linear_recurrence_eq_lem_388 hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (linear_recurrence_prop_of_ideal_lem_4 hI hc)
        have core_arithmetic_le_lem_4580 : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (linear_recurrence_prop_of_ideal_lem_4 matrix_eq_zero_lem_168.1 hd)
        exact matrix_eq_lem_2956 (inv_mem (sub_mem ac core_arithmetic_le_lem_4580)) (matrix_mem_lem_224 (ideal_exists_lem_90 ω) (matrix_eq_lem_2956 (neg_mem core_arithmetic_le_lem_4580) linear_recurrence_eq_lem_532))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ matrix_eq_zero_lem_168⟩
  choose e he using ex
  have polynomial_rings_mem_lem_364 : ∀ X ∈ ((linear_recurrence_eq_lem_520 D).toFinset.erase I).toList.map e, ∃ J, J ∈ idealAbsDef_14 D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at matrix_eq_zero_lem_168
    exact ⟨J, (linear_recurrence_eq_lem_520 D).mem_toFinset.1 matrix_eq_zero_lem_168.2, matrix_eq_zero_lem_168.1, rfl⟩
  have hP : idealMatrixIdealDef I = (((linear_recurrence_eq_lem_520 D).toFinset.erase I).toList.map e).prod := by
    apply linear_recurrence_eq_lem_200
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [linear_recurrence_eq_of_ideal_lem_16 K x hx]
      refine ((ideal_abs_exists_lem_24 _ fun X hX => ?_) x hx).symm
      obtain ⟨J, matrix_eq_zero_lem_168, hJI, rfl⟩ := polynomial_rings_mem_lem_364 X hX
      exact (he J matrix_eq_zero_lem_168 hJI).1
    · rw [sum_mem_of_ideal_lem_4 hI hK hKI x hx]
      refine ((linear_recurrence_prop_of_ideal_lem_8 _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, matrix_eq_zero_lem_168, hJI, rfl⟩ := polynomial_rings_mem_lem_364 X hX
        exact (he J matrix_eq_zero_lem_168 hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (linear_recurrence_eq_lem_520 D).mem_toFinset.2 hK⟩
  have hF : IsLinearRecurrenceMemPred4 (idealMatrixIdealDef I) := by
    rw [hP]
    refine ideal_abs_mem_lem_12 _ fun X hX => ?_
    obtain ⟨J, matrix_eq_zero_lem_168, hJI, rfl⟩ := polynomial_rings_mem_lem_364 X hX
    exact (he J matrix_eq_zero_lem_168 hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem linear_recurrence_eq_lem_692 : IsSubmoduleSumIffPred4 := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => linear_recurrence_eq_lem_286 D 𝔱 δ hc hδ hf ω hω, (linear_recurrence_eq_lem_520 D).toFinset.image idealMatrixIdealDef, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact linear_recurrence_eq_of_ideal_lem_10 ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := linear_recurrence_exists_lem_30 h
      exact ⟨I, (linear_recurrence_eq_lem_520 D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => linear_recurrence_eq_of_ideal_lem_14 h]
    exact ideal_matrix_sum_eq_zero_lem
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact ideal_submodule_mem_lem_2 ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact submodule_mem_lem_190 hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨ideal_exists_lem_78 ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI), fun ε' hε' coeff_ne_zero_of_val_lem => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := hε'
    exact linear_recurrence_eq_zero_of_ideal_lem_4 ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 hI) ((linear_recurrence_eq_lem_520 D).mem_toFinset.1 matrix_eq_zero_lem_168) fun h => coeff_ne_zero_of_val_lem (h ▸ rfl)

end PureShimura.ArtinGaloisNs896
