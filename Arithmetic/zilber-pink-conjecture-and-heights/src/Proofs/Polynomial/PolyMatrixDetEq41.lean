import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix aux_sym_6671.L Module
open aux_sym_6671.aux_sym_2639 (aux_sym_6650 aux_sym_9307 AuxNs3201 AuxNs369)

section
variable {n : ℕ}

theorem aux_eq_lem_7685 {L : MatrixSumStruct n} (K : Type) [Field K] [CharZero K] :
    aux_sym_9261 L K = (aux_sym_9261 L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [aux_sym_9261]

theorem det_ne_zero_lem_24 (D : AuxStruct54) (K : Type) [Field K] [CharZero K] : (aux_sym_9261 D.L K).det ≠ 0 := by
  have hR : (aux_sym_9261 D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (aux_sym_9261 D.L ℝ).det = 0 := by
      rw [aux_eq_lem_7685 (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [aux_eq_lem_7685 (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem eq_zero_of_trace_lem_2 (D : AuxStruct54) {K : Type} [Field K] [CharZero K] (u : aux_sym_3583 D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have aux_sym_6589 : u ᵥ* aux_sym_9261 D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← trace_eq_lem_82, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_24 D K) aux_sym_6589

theorem aux_eq_lem_2270 {L : MatrixSumStruct n} {K : Type} [Field K] (μ : aux_sym_5046 n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : aux_sym_3583 n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [aux_eq_lem_10312, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 x z, mulVec_neg]

theorem aux_eq_lem_4681 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (δ : aux_sym_5046 D.n ℚ) (hc : D.aux_sym_5619 𝔱 = 𝔱) (hδ : Lie.AuxNs120 D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : aux_sym_5046 D.n ℚ) (hω : ω ∈ W.auxDef_2239 D) : δ * ω = ω * δ := by
  have h_step_26534 : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [AuxStruct54.aux_sym_5619, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : aux_sym_10576 D.L δ := hδ.2
  have hm' : aux_sym_10576 D.L δ' := hm.aux_decl_130 e
  have h_step_22505 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have aux_sym_1713 : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, h_step_22505, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, h_step_22505]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (h_step_26534 _).2 fun x hx => by
      rw [mulVec_mulVec, ← h_step_22505, ← mulVec_mulVec, (h_step_26534 t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (h_step_26534 _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← aux_sym_1713, ← mulVec_mulVec, aux_eq_lem_10312, mulVec_neg, mulVec_mulVec, aux_sym_1713, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply eq_zero_of_trace_lem_2 D
    intro y
    rw [aux_eq_lem_2270 μ aux_sym_1713, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, aux_sym_1713, mul_assoc, aux_sym_1713, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have aux_sym_3731 : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ aux_sym_3731)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def complexDef_609 {n : ℕ} (_L : MatrixSumStruct n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem complex_eq_lem_734 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [aux_eq_lem_15803, map_add, add_mulVec]
  rfl

theorem complex_eq_lem_754 (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance h_step_43728 : AddCommGroup (complexDef_609 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance h_step_15813 : LieRing (complexDef_609 L) :=
  { (inferInstance : AddCommGroup (complexDef_609 L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => complex_eq_lem_734 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => aux_sym_6513 (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => complex_eq_lem_754 L x y z }
instance h_step_52950 : Module ℂ (complexDef_609 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance h_step_10965 : LieAlgebra ℂ (complexDef_609 L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance h_step_39570 : FiniteDimensional ℂ (complexDef_609 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def linearMapComplexDef_39 : (Fin n → ℂ) ≃ₗ[ℂ] complexDef_609 L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem complex_eq_lem_104 (x y : Fin n → ℂ) : ⁅linearMapComplexDef_39 L x, linearMapComplexDef_39 L y⁆ = linearMapComplexDef_39 L (ad L ℂ x *ᵥ y) := rfl

theorem trace_complex_eq_lem_2 (x y : Fin n → ℂ) :
    killingForm ℂ (complexDef_609 L) (linearMapComplexDef_39 L x) (linearMapComplexDef_39 L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (linearMapComplexDef_39 L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [complex_eq_lem_104, complex_eq_lem_104, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem complex_lem_345 (D : AuxStruct54) : LieAlgebra.IsKilling ℂ (complexDef_609 D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (linearMapComplexDef_39 D.L).symm x = 0 := by
    apply eq_zero_of_trace_lem_2 D (K := ℂ)
    intro y
    have := hx (linearMapComplexDef_39 D.L y) (LieSubmodule.mem_top _)
    rw [← (linearMapComplexDef_39 D.L).apply_symm_apply x, trace_complex_eq_lem_2, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (linearMapComplexDef_39 D.L) h0

instance h_step_37082 (D : AuxStruct54) : LieAlgebra.IsKilling ℂ (complexDef_609 D.L) := complex_lem_345 D

section
variable (D : AuxStruct54)
local notation "𝕍" => complexDef_609 D.L

def complexDef_242 : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem aux_lem_17317 : (complexDef_242 D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem aux_eq_lem_5467 : sSup (complexDef_242 D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem submodule_complex_lem (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def submoduleLinearMapComplexDef (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (submodule_complex_lem D I)

variable {D}

theorem eq_of_complex_lem_577 {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : submoduleLinearMapComplexDef D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem eq_zero_of_complex_lem_13 {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : submoduleLinearMapComplexDef D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem mem_of_complex_lem_185 (I : LieIdeal ℂ 𝕍) (x : 𝕍) : submoduleLinearMapComplexDef D I x ∈ I := Submodule.projection_apply_mem _ x

theorem mem_of_complex_lem_19 (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - submoduleLinearMapComplexDef D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem eq_of_complex_lem_510 (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : submoduleLinearMapComplexDef D I ⁅a, x⁆ = ⁅a, submoduleLinearMapComplexDef D I x⁆ := by
  have e : x = submoduleLinearMapComplexDef D I x + (x - submoduleLinearMapComplexDef D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [eq_of_complex_lem_577 (I.lie_mem (mem_of_complex_lem_185 I x)), eq_zero_of_complex_lem_13 (I.killingCompl.lie_mem (mem_of_complex_lem_19 I x)), add_zero]

theorem aux_eq_zero_lem_102 {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem le_of_complex_lem_82 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) (aux_sym_5952 : J ∈ complexDef_242 D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI aux_sym_5952 h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have aux_sym_1247 : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨aux_sym_1247, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem eq_of_linear_map_complex_lem {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ complexDef_242 D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← aux_eq_lem_5467 D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem linear_map_sum_eq_lem_5 : ∑ I ∈ (aux_lem_17317 D).toFinset, submoduleLinearMapComplexDef D I = LinearMap.id := by
  apply eq_of_linear_map_complex_lem
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, eq_of_complex_lem_577 hx, LinearMap.id_apply]
  · intro I hI hIK
    exact eq_zero_of_complex_lem_13 (le_of_complex_lem_82 ((aux_lem_17317 D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((aux_lem_17317 D).mem_toFinset.2 hK) h

theorem eq_zero_of_complex_lem_81 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) (aux_sym_5952 : J ∈ complexDef_242 D) (h : I ≠ J) :
    submoduleLinearMapComplexDef D I ∘ₗ submoduleLinearMapComplexDef D J = 0 :=
  LinearMap.ext fun x => eq_zero_of_complex_lem_13 (le_of_complex_lem_82 hI aux_sym_5952 h (mem_of_complex_lem_185 J x))
end

section
variable {D : AuxStruct54}
local notation "𝕍" => complexDef_609 D.L
local notation "𝕛" => linearMapComplexDef_39 D.L

theorem eq_of_complex_lem_862 {A B : aux_sym_5046 D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem complex_eq_lem_331 (a : aux_sym_3583 D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def linearMapComplexDef_23 (I : LieIdeal ℂ 𝕍) : aux_sym_5046 D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ submoduleLinearMapComplexDef D I ∘ₗ (𝕛).toLinearMap)

theorem eq_of_complex_lem_861 (I : LieIdeal ℂ 𝕍) (x : aux_sym_3583 D.n ℂ) : linearMapComplexDef_23 I *ᵥ x = (𝕛).symm (submoduleLinearMapComplexDef D I (𝕛 x)) := by
  rw [linearMapComplexDef_23, LinearMap.toMatrix'_mulVec]
  rfl

def submoduleComplexComapDef (I : LieIdeal ℂ 𝕍) : aux_sym_6650 D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem iff_of_complex_lem_79 {I : LieIdeal ℂ 𝕍} {x : aux_sym_3583 D.n ℂ} : x ∈ submoduleComplexComapDef I ↔ 𝕛 x ∈ I := Iff.rfl

theorem complex_iff_lem_35 (W : aux_sym_6650 D.n ℂ) : aux_sym_9307 D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem eq_of_complex_lem_506 (I : LieIdeal ℂ 𝕍) : aux_sym_9307 D.L (submoduleComplexComapDef I) = ⊤ := by
  rw [complex_iff_lem_35]
  intro b hb x
  rw [iff_of_complex_lem_79]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def complexDef_630 (W : aux_sym_6650 D.n ℂ) (hW : aux_sym_9307 D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [aux_eq_lem_10312]
      exact W.neg_mem ((complex_iff_lem_35 W).1 hW w hw _) }

theorem iff_of_complex_lem_55 {W : aux_sym_6650 D.n ℂ} {hW : aux_sym_9307 D.L W = ⊤} {v : 𝕍} : v ∈ complexDef_630 W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem eq_of_complex_lem_389 (W : aux_sym_6650 D.n ℂ) (hW : aux_sym_9307 D.L W = ⊤) : submoduleComplexComapDef (complexDef_630 W hW) = W := by
  ext x
  rw [iff_of_complex_lem_79, iff_of_complex_lem_55, LinearEquiv.symm_apply_apply]

theorem iff_of_complex_lem_60 {I : LieIdeal ℂ 𝕍} : submoduleComplexComapDef I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v aux_sym_6589
    have : (𝕛).symm v ∈ submoduleComplexComapDef I := by rw [iff_of_complex_lem_79, LinearEquiv.apply_symm_apply]; exact aux_sym_6589
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [iff_of_complex_lem_79]

theorem iff_of_complex_lem_10 {I J : LieIdeal ℂ 𝕍} : submoduleComplexComapDef I ≤ submoduleComplexComapDef J ↔ I ≤ J := by
  constructor
  · intro h v aux_sym_6589
    have := h (show (𝕛).symm v ∈ submoduleComplexComapDef I by rw [iff_of_complex_lem_79, LinearEquiv.apply_symm_apply]; exact aux_sym_6589)
    rwa [iff_of_complex_lem_79, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem iff_of_complex_lem_2 (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ aux_sym_9307 D.L W = ⊤) (submoduleComplexComapDef I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (iff_of_complex_lem_60.1 h), eq_of_complex_lem_506 I⟩, fun W hW hle => ?_⟩
    have aux_sym_5952 : complexDef_630 W hW.2 ≤ I := by rw [← iff_of_complex_lem_10, eq_of_complex_lem_389]; exact hle
    rcases hI.le_iff.1 aux_sym_5952 with h | h
    · exact absurd (by rw [← eq_of_complex_lem_389 W hW.2, h, iff_of_complex_lem_60]) hW.1
    · rw [← h, eq_of_complex_lem_389]
  · intro hm
    refine ⟨fun h => hm.1.1 (iff_of_complex_lem_60.2 h), fun J aux_sym_5952 => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (iff_of_complex_lem_60.1 h'), eq_of_complex_lem_506 J⟩ (iff_of_complex_lem_10.2 aux_sym_5952.le)
    exact aux_sym_5952.not_ge (iff_of_complex_lem_10.1 this)

theorem linear_map_eq_of_complex_lem_2 (I : LieIdeal ℂ 𝕍) : LinearMap.range (linearMapComplexDef_23 I).mulVecLin = submoduleComplexComapDef I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, eq_of_complex_lem_861, iff_of_complex_lem_79, LinearEquiv.apply_symm_apply]
    exact mem_of_complex_lem_185 I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, eq_of_complex_lem_861, eq_of_complex_lem_577 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem of_complex_lem_509 {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) : AuxNs369 D (linearMapComplexDef_23 I) := by
  refine ⟨eq_of_complex_lem_862 fun x => ?_, fun a => eq_of_complex_lem_862 fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, eq_of_complex_lem_861, eq_of_complex_lem_861, LinearEquiv.apply_symm_apply, eq_of_complex_lem_577 (mem_of_complex_lem_185 I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_complex_lem_861, eq_of_complex_lem_861, ← complex_eq_lem_331]
    congr 1
    rw [← eq_of_complex_lem_510]
    rfl
  · rw [AuxNs3201, linear_map_eq_of_complex_lem_2]
    exact (iff_of_complex_lem_2 I).1 hI
end

section
variable {D : AuxStruct54}
local notation "𝕍" => complexDef_609 D.L
local notation "𝕛" => linearMapComplexDef_39 D.L

theorem eq_of_complex_lem_212 {ε : aux_sym_5046 D.n ℂ} (h : AuxNs369 D ε) : ∃ I ∈ complexDef_242 D, ε = linearMapComplexDef_23 I := by
  obtain ⟨aux_sym_8526, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ aux_sym_9307 D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : aux_sym_9307 D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : complexDef_630 _ hW ∈ complexDef_242 D := (iff_of_complex_lem_2 _).2 (by rw [eq_of_complex_lem_389]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have aux_sym_6865 : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have h_step_31102 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have h_step_14247 : ∀ v, f v ∈ complexDef_630 _ hW := fun v => by
    rw [iff_of_complex_lem_55, aux_sym_6865, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have aux_sym_5926 : ∀ v, f (f v) = f v := fun v => by
    rw [aux_sym_6865, aux_sym_6865, LinearEquiv.symm_apply_apply, mulVec_mulVec, aux_sym_8526]
  have fix : ∀ v ∈ complexDef_630 _ hW, f v = v := by
    intro v aux_sym_6589
    rw [iff_of_complex_lem_55] at aux_sym_6589
    obtain ⟨w, hw⟩ := aux_sym_6589
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [aux_sym_6865, e1, mulVec_mulVec, aux_sym_8526, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = submoduleLinearMapComplexDef D (complexDef_630 _ hW) := by
    apply eq_of_linear_map_complex_lem
    intro K hK x hx
    by_cases hKI : K = complexDef_630 _ hW
    · subst hKI
      rw [fix x hx, eq_of_complex_lem_577 hx]
    · rw [eq_zero_of_complex_lem_13 (le_of_complex_lem_82 hI hK (Ne.symm hKI) hx)]
      apply aux_eq_zero_lem_102
      intro z
      have aux_sym_3994 : z = f z + (z - f z) := by abel
      rw [aux_sym_3994, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← h_step_31102]
        have m : ⁅x, f z⁆ ∈ K ⊓ complexDef_630 _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (complexDef_630 _ hW).lie_mem (h_step_14247 z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← h_step_31102, fb, map_sub, aux_sym_5926, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply eq_of_complex_lem_862
  intro x
  rw [eq_of_complex_lem_861, ← key, aux_sym_6865, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem eq_of_complex_lem_937 {I J : LieIdeal ℂ 𝕍} (h : linearMapComplexDef_23 I = linearMapComplexDef_23 J) : I = J := by
  have := congrArg (fun A : aux_sym_5046 D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [linear_map_eq_of_complex_lem_2] at this
  exact le_antisymm (iff_of_complex_lem_10.1 this.le) (iff_of_complex_lem_10.1 this.ge)

theorem sum_eq_lem_927 : ∑ I ∈ (aux_lem_17317 D).toFinset, linearMapComplexDef_23 I = 1 := by
  apply eq_of_complex_lem_862
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, eq_of_complex_lem_861]
  rw [← map_sum, ← LinearMap.sum_apply, linear_map_sum_eq_lem_5, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem eq_zero_of_complex_lem_121 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) (aux_sym_5952 : J ∈ complexDef_242 D) (h : I ≠ J) :
    linearMapComplexDef_23 I * linearMapComplexDef_23 J = 0 := by
  apply eq_of_complex_lem_862
  intro x
  rw [← mulVec_mulVec, eq_of_complex_lem_861, eq_of_complex_lem_861, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (eq_zero_of_complex_lem_81 hI aux_sym_5952 h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : AuxStruct54}
local notation "𝕍" => complexDef_609 D.L
local notation "𝕛" => linearMapComplexDef_39 D.L

theorem eq_of_ring_hom_lem_281 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : aux_sym_3583 D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem complex_eq_lem_302 {ω : aux_sym_5046 D.n ℚ} (hω : ω ∈ W.auxDef_2239 D) (a : aux_sym_3583 D.n ℂ) :
    aux_sym_10278.aux_sym_9701 ω * ad D.L ℂ a = ad D.L ℂ a * aux_sym_10278.aux_sym_9701 ω := by
  have hb : ∀ z : aux_sym_3583 D.n ℚ, aux_sym_10278.aux_sym_9701 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * aux_sym_10278.aux_sym_9701 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [eq_of_ring_hom_lem_281]; rfl
    have em : aux_sym_10278.aux_sym_9701 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [aux_eq_lem_15803, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, aux_eq_lem_15803] at this
  exact this

def matrixLinearMapComplexDef_23 (X : aux_sym_5046 D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem eq_of_complex_lem_571 (X : aux_sym_5046 D.n ℂ) (v : 𝕍) : matrixLinearMapComplexDef_23 X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem eq_of_complex_lem_648 {X : aux_sym_5046 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    matrixLinearMapComplexDef_23 X ⁅a, v⁆ = ⁅a, matrixLinearMapComplexDef_23 X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem eq_of_complex_lem_695 {X : aux_sym_5046 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    matrixLinearMapComplexDef_23 X ⁅u, v⁆ = ⁅matrixLinearMapComplexDef_23 X u, v⁆ := by
  rw [← lie_skew, map_neg, eq_of_complex_lem_648 hX, lie_skew]

theorem eq_zero_of_complex_lem_89 {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : submoduleLinearMapComplexDef D K u = 0 := by
  apply aux_eq_zero_lem_102
  intro z
  have aux_sym_3994 : z = submoduleLinearMapComplexDef D K z + (z - submoduleLinearMapComplexDef D K z) := by abel
  rw [aux_sym_3994, lie_add]
  have h1 : ⁅submoduleLinearMapComplexDef D K u, submoduleLinearMapComplexDef D K z⁆ = 0 := by
    have aux_sym_538 : submoduleLinearMapComplexDef D K u = u - (u - submoduleLinearMapComplexDef D K u) := by abel
    rw [aux_sym_538, sub_lie, h _ (mem_of_complex_lem_185 K z)]
    have m : ⁅u - submoduleLinearMapComplexDef D K u, submoduleLinearMapComplexDef D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (mem_of_complex_lem_185 K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (mem_of_complex_lem_19 K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅submoduleLinearMapComplexDef D K u, z - submoduleLinearMapComplexDef D K z⁆ = 0 := by
    have m : ⁅submoduleLinearMapComplexDef D K u, z - submoduleLinearMapComplexDef D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (mem_of_complex_lem_185 K u)), K.killingCompl.lie_mem (mem_of_complex_lem_19 K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem mem_of_complex_lem_108 {X : aux_sym_5046 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D)
    {x : 𝕍} (hx : x ∈ I) : matrixLinearMapComplexDef_23 X x ∈ I := by
  have e : matrixLinearMapComplexDef_23 X x = ∑ K ∈ (aux_lem_17317 D).toFinset, submoduleLinearMapComplexDef D K (matrixLinearMapComplexDef_23 X x) := by
    rw [← LinearMap.sum_apply, linear_map_sum_eq_lem_5, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact mem_of_complex_lem_185 I _
  · intro K hK hKI
    apply eq_zero_of_complex_lem_89
    intro w hw
    rw [← eq_of_complex_lem_695 hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((aux_lem_17317 D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((aux_lem_17317 D).mem_toFinset.2 hI) h

theorem complex_eq_lem_540 {X : aux_sym_5046 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ complexDef_242 D) : ∃ c : ℂ, ∀ x ∈ I, matrixLinearMapComplexDef_23 X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, matrixLinearMapComplexDef_23 X x ∈ LieSubmodule.toSubmodule I := fun x hx => mem_of_complex_lem_108 hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((matrixLinearMapComplexDef_23 X).restrict hinv)
  obtain ⟨v, aux_sym_6589⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (matrixLinearMapComplexDef_23 X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [eq_of_complex_lem_648 hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have h_step_4308 : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val aux_sym_6589.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact aux_sym_6589.2 (Subtype.ext hm)
  have h_step_36807 : E = I := (hI.le_iff.1 hE).resolve_left h_step_4308
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := h_step_36807 ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : AuxStruct54}
local notation "𝕍" => complexDef_609 D.L
local notation "𝕛" => linearMapComplexDef_39 D.L

def complexDef_435 (I : LieIdeal ℂ 𝕍) (X : aux_sym_5046 D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ submoduleComplexComapDef I, X *ᵥ x = c • x

theorem exists_of_complex_lem_45 {X : aux_sym_5046 D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ complexDef_242 D) : ∃ c, complexDef_435 I X c := by
  obtain ⟨c, hc⟩ := complex_eq_lem_540 hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (iff_of_complex_lem_79.1 hx))
  rw [eq_of_complex_lem_571, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem eq_of_complex_lem_221 {X Y : aux_sym_5046 D.n ℂ} (h : ∀ K ∈ complexDef_242 D, ∀ x ∈ submoduleComplexComapDef K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : matrixLinearMapComplexDef_23 X = matrixLinearMapComplexDef_23 Y := eq_of_linear_map_complex_lem fun K hK v aux_sym_6589 => by
    rw [eq_of_complex_lem_571, eq_of_complex_lem_571, h K hK _ (by rw [iff_of_complex_lem_79, LinearEquiv.apply_symm_apply]; exact aux_sym_6589)]
  apply eq_of_complex_lem_862
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [eq_of_complex_lem_571, eq_of_complex_lem_571, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem of_complex_lem_895 (I : LieIdeal ℂ 𝕍) : complexDef_435 I (linearMapComplexDef_23 I) 1 := fun x hx => by
  rw [eq_of_complex_lem_861, eq_of_complex_lem_577 (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem of_complex_lem_464 {I K : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) (hK : K ∈ complexDef_242 D) (h : K ≠ I) : complexDef_435 K (linearMapComplexDef_23 I) 0 :=
  fun x hx => by
    rw [eq_of_complex_lem_861, eq_zero_of_complex_lem_13 (le_of_complex_lem_82 hI hK (Ne.symm h) (iff_of_complex_lem_79.1 hx)), map_zero, zero_smul]

theorem sum_eq_of_complex_finset_lem_11 {ι : Type} (s : Finset ι) (A : ι → aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem submodule_complex_mem_lem_5 {ω : aux_sym_5046 D.n ℚ} (hω : ω ∈ W.auxDef_2239 D) :
    aux_sym_10278.aux_sym_9701 ω ∈ Submodule.span ℂ (((aux_lem_17317 D).toFinset.image linearMapComplexDef_23 : Finset (aux_sym_5046 D.n ℂ)) : Set (aux_sym_5046 D.n ℂ)) := by
  classical
  have hX := complex_eq_lem_302 hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ complexDef_242 D → complexDef_435 I (aux_sym_10278.aux_sym_9701 ω) c := by
    intro I
    by_cases hI : I ∈ complexDef_242 D
    · obtain ⟨c, hc⟩ := exists_of_complex_lem_45 hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : aux_sym_10278.aux_sym_9701 ω = ∑ I ∈ (aux_lem_17317 D).toFinset, c I • linearMapComplexDef_23 I := by
    apply eq_of_complex_lem_221
    intro K hK x hx
    rw [sum_eq_of_complex_finset_lem_11, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, of_complex_lem_895 K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, of_complex_lem_464 ((aux_lem_17317 D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((aux_lem_17317 D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem submodule_complex_mem_lem_16 {X : aux_sym_5046 D.n ℂ}
    (hX : ∀ z : aux_sym_3583 D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (aux_sym_10278.aux_sym_9701 '' W.auxDef_2239 D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let aux_sym_8820 : Basis.ofVectorSpaceIndex ℚ ℂ → aux_sym_5046 D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • aux_sym_10278.aux_sym_9701 (aux_sym_8820 α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, aux_sym_10278.aux_sym_9701, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, aux_sym_8820, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨aux_sym_8820 α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : aux_sym_5046 D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, aux_sym_8820]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : AuxStruct54}
local notation "𝕍" => complexDef_609 D.L
local notation "𝕛" => linearMapComplexDef_39 D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem submodule_complex_mem_lem_3 {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) : linearMapComplexDef_23 I ∈ Submodule.span ℂ (aux_sym_10278.aux_sym_9701 '' W.auxDef_2239 D) := by
  apply submodule_complex_mem_lem_16
  intro z
  rw [eq_of_ring_hom_lem_281]
  exact (of_complex_lem_509 hI).2.1 _

theorem of_complex_lem_50 {I : LieIdeal ℂ 𝕍} {X Y : aux_sym_5046 D.n ℂ} {c d : ℂ} (h : complexDef_435 I X c) (h' : complexDef_435 I Y d) :
    complexDef_435 I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem of_complex_lem_329 {I : LieIdeal ℂ 𝕍} {X : aux_sym_5046 D.n ℂ} {c : ℂ} (a : ℂ) (h : complexDef_435 I X c) :
    complexDef_435 I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem of_complex_lem_139 {I : LieIdeal ℂ 𝕍} {X Y : aux_sym_5046 D.n ℂ} {c d : ℂ} (h : complexDef_435 I X c) (h' : complexDef_435 I Y d) :
    complexDef_435 I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem of_complex_lem_80 (I : LieIdeal ℂ 𝕍) : complexDef_435 I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem of_complex_lem_760 (I : LieIdeal ℂ 𝕍) : complexDef_435 I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem of_complex_lem_338 {I : LieIdeal ℂ 𝕍} {X : aux_sym_5046 D.n ℂ} {c c' : ℂ} (h : complexDef_435 I X c) (e : c = c') : complexDef_435 I X c' :=
  e ▸ h

theorem ne_zero_of_complex_lem_30 {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) : ∃ x ∈ submoduleComplexComapDef I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (iff_of_complex_lem_60.1 h)

theorem eq_of_complex_lem_361 {I : LieIdeal ℂ 𝕍} {X : aux_sym_5046 D.n ℂ} {c c' : ℂ} (hI : I ∈ complexDef_242 D) (h : complexDef_435 I X c)
    (h' : complexDef_435 I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := ne_zero_of_complex_lem_30 hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem poly_aeval_eq_of_complex_lem {A : aux_sym_5046 D.n ℂ} {x : aux_sym_3583 D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem of_complex_lem_163 {ω : aux_sym_5046 D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) {c : ℂ} (h : complexDef_435 I (aux_sym_10278.aux_sym_9701 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := ne_zero_of_complex_lem_30 hI
  have hcp : Polynomial.aeval (aux_sym_10278.aux_sym_9701 ω) ω.charpoly = 0 := by
    have e : aux_sym_10278.aux_sym_9701 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := poly_aeval_eq_of_complex_lem (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def complexDef_199 (X : aux_sym_5046 D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem of_complex_lem_100 {X Y : aux_sym_5046 D.n ℂ} (hX : complexDef_199 X) (hY : complexDef_199 Y) : complexDef_199 (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem of_complex_lem_769 {X Y : aux_sym_5046 D.n ℂ} (hX : complexDef_199 X) (hY : complexDef_199 Y) : complexDef_199 (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem of_complex_lem_942 {X : aux_sym_5046 D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : complexDef_199 X) : complexDef_199 (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem complex_lem_204 : complexDef_199 (1 : aux_sym_5046 D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem aux_lem_30052 (ω : aux_sym_5046 D.n ℚ) : complexDef_199 (aux_sym_10278.aux_sym_9701 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem ne_of_complex_lem_14 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) (aux_sym_5952 : J ∈ complexDef_242 D) (h : I ≠ J) :
    ∃ ω ∈ W.auxDef_2239 D, ∃ c d, complexDef_435 I (aux_sym_10278.aux_sym_9701 ω) c ∧ complexDef_435 J (aux_sym_10278.aux_sym_9701 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (aux_sym_10278.aux_sym_9701 '' W.auxDef_2239 D), ∃ c, complexDef_435 I X c ∧ complexDef_435 J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := exists_of_complex_lem_45 (complex_eq_lem_302 hω) hI
      obtain ⟨d, hd⟩ := exists_of_complex_lem_45 (complex_eq_lem_302 hω) aux_sym_5952
      exact ⟨c, hc, of_complex_lem_338 hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, of_complex_lem_760 I, of_complex_lem_760 J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, of_complex_lem_50 h1 h3, of_complex_lem_50 h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, of_complex_lem_329 a h1, of_complex_lem_329 a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (submodule_complex_mem_lem_3 hI)
  have e1 := eq_of_complex_lem_361 hI h1 (of_complex_lem_895 I)
  have e2 := eq_of_complex_lem_361 aux_sym_5952 h2 (of_complex_lem_464 hI aux_sym_5952 (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem prod_exists_of_complex_list_lem {K : LieIdeal ℂ 𝕍} (l : List (aux_sym_5046 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, complexDef_435 K X c) :
    ∃ c, complexDef_435 K l.prod c := by
  induction l with
  | nil => exact ⟨1, of_complex_lem_80 K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, of_complex_lem_139 hc hd⟩

theorem prod_of_complex_list_lem_3 {K : LieIdeal ℂ 𝕍} (l : List (aux_sym_5046 D.n ℂ)) (h : ∀ X ∈ l, complexDef_435 K X 1) : complexDef_435 K l.prod 1 := by
  induction l with
  | nil => exact of_complex_lem_80 K
  | cons X l ih =>
    rw [List.prod_cons]
    exact of_complex_lem_338 (of_complex_lem_139 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem prod_of_complex_list_lem_2 {K : LieIdeal ℂ 𝕍} (l : List (aux_sym_5046 D.n ℂ)) (h : ∀ X ∈ l, ∃ c, complexDef_435 K X c)
    (h0 : ∃ X ∈ l, complexDef_435 K X 0) : complexDef_435 K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, h_step_33655⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := prod_exists_of_complex_list_lem l fun Z aux_sym_5944 => h Z (List.mem_cons_of_mem _ aux_sym_5944)
      exact of_complex_lem_338 (of_complex_lem_139 h_step_33655 hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact of_complex_lem_338 (of_complex_lem_139 hc (ih (fun Z aux_sym_5944 => h Z (List.mem_cons_of_mem _ aux_sym_5944)) ⟨Y, hY', h_step_33655⟩)) (mul_zero c)

theorem prod_of_complex_list_lem_4 (l : List (aux_sym_5046 D.n ℂ)) (h : ∀ X ∈ l, complexDef_199 X) : complexDef_199 l.prod := by
  induction l with
  | nil => exact complex_lem_204
  | cons X l ih =>
    rw [List.prod_cons]
    exact of_complex_lem_100 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem of_complex_lem_797 {I : LieIdeal ℂ 𝕍} (hI : I ∈ complexDef_242 D) : ∀ i j, IsAlgebraic ℚ (linearMapComplexDef_23 I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : aux_sym_5046 D.n ℂ, J ∈ complexDef_242 D → J ≠ I →
      complexDef_435 I e 1 ∧ complexDef_435 J e 0 ∧ (∀ K ∈ complexDef_242 D, ∃ c, complexDef_435 K e c) ∧ complexDef_199 e := by
    intro J
    by_cases aux_sym_5952 : J ∈ complexDef_242 D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := ne_of_complex_lem_14 hI aux_sym_5952.1 (Ne.symm aux_sym_5952.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', complexDef_435 K (aux_sym_10278.aux_sym_9701 ω) c' →
          complexDef_435 K ((c - d)⁻¹ • (aux_sym_10278.aux_sym_9701 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => of_complex_lem_329 _ (of_complex_lem_50 h' (of_complex_lem_329 (-d) (of_complex_lem_80 K)))
      refine ⟨(c - d)⁻¹ • (aux_sym_10278.aux_sym_9701 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact of_complex_lem_338 (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact of_complex_lem_338 (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := exists_of_complex_lem_45 (complex_eq_lem_302 hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (of_complex_lem_163 hI hc)
        have aux_sym_7403 : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (of_complex_lem_163 aux_sym_5952.1 hd)
        exact of_complex_lem_942 (inv_mem (sub_mem ac aux_sym_7403)) (of_complex_lem_769 (aux_lem_30052 ω) (of_complex_lem_942 (neg_mem aux_sym_7403) complex_lem_204))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ aux_sym_5952⟩
  choose e he using ex
  have aux_sym_6271 : ∀ X ∈ ((aux_lem_17317 D).toFinset.erase I).toList.map e, ∃ J, J ∈ complexDef_242 D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, aux_sym_5952, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at aux_sym_5952
    exact ⟨J, (aux_lem_17317 D).mem_toFinset.1 aux_sym_5952.2, aux_sym_5952.1, rfl⟩
  have hP : linearMapComplexDef_23 I = (((aux_lem_17317 D).toFinset.erase I).toList.map e).prod := by
    apply eq_of_complex_lem_221
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [of_complex_lem_895 K x hx]
      refine ((prod_of_complex_list_lem_3 _ fun X hX => ?_) x hx).symm
      obtain ⟨J, aux_sym_5952, hJI, rfl⟩ := aux_sym_6271 X hX
      exact (he J aux_sym_5952 hJI).1
    · rw [of_complex_lem_464 hI hK hKI x hx]
      refine ((prod_of_complex_list_lem_2 _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, aux_sym_5952, hJI, rfl⟩ := aux_sym_6271 X hX
        exact (he J aux_sym_5952 hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (aux_lem_17317 D).mem_toFinset.2 hK⟩
  have hF : complexDef_199 (linearMapComplexDef_23 I) := by
    rw [hP]
    refine prod_of_complex_list_lem_4 _ fun X hX => ?_
    obtain ⟨J, aux_sym_5952, hJI, rfl⟩ := aux_sym_6271 X hX
    exact (he J aux_sym_5952 hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem aux_lem_22806 : submoduleComplexFinsetDef_5 := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => aux_eq_lem_4681 D 𝔱 δ hc hδ hf ω hω, (aux_lem_17317 D).toFinset.image linearMapComplexDef_23, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact of_complex_lem_509 ((aux_lem_17317 D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := eq_of_complex_lem_212 h
      exact ⟨I, (aux_lem_17317 D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => eq_of_complex_lem_937 h]
    exact sum_eq_lem_927
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact submodule_complex_mem_lem_3 ((aux_lem_17317 D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact submodule_complex_mem_lem_5 hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨of_complex_lem_797 ((aux_lem_17317 D).mem_toFinset.1 hI), fun ε' hε' aux_sym_8036 => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, aux_sym_5952, rfl⟩ := hε'
    exact eq_zero_of_complex_lem_121 ((aux_lem_17317 D).mem_toFinset.1 hI) ((aux_lem_17317 D).mem_toFinset.1 aux_sym_5952) fun h => aux_sym_8036 (h ▸ rfl)

end aux_sym_6671.aux_sym_3065
