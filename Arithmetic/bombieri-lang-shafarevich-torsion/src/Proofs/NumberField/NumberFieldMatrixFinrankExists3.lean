import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldLinearMapComputable
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero
import Proofs.Scheme.SchemeNumberFieldMvpolyNeZero
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem

namespace AuxNs4304.AuxNs98.AuxNs1812

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module CategoryTheory AlgebraicGeometry AuxNs3983 Filter MonObj
open AuxNs4536 (aux_decl_563 AuxNs6036)
open AuxNs4536.AuxNs6036

variable {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ}

theorem aux_lem_15981 [NumberField K] (A : AuxNs6036 K) : ∃ m, Nonempty (A.AuxNs6103 m) := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (aux_sym_4014 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := aux_lem_15236.2 K A.auxDef_7647.auxDef_13534 ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.aux_sym_10633.1, X.aux_sym_10633.2, X.aux_sym_10633.3, X.aux_sym_10633.4, X.aux_sym_10633.5, X.aux_sym_10633.6, X.aux_sym_10633.7, X.aux_sym_10633.8⟩⟩⟩

theorem aux_subset_lem_123 (P : A.aux_sym_309) : auxDef_164 P ⊆ aux_sym_3863 P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def aux_sym_271 (X : A.AuxNs6103 m) : AuxStruct9 A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem aux_ne_zero_lem_285 {X : A.AuxNs6103 m} {P : A.aux_sym_309} {y y' : Fin m → K}
    (hy : X.auxDef_6741 P y) (hy' : X.auxDef_6741 P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have aux_sym_5931 : (aux_sym_271 X).aux_sym_6738 P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := AuxStruct9.aux_sym_6738.aux_sym_7565 (aux_sym_271 X) aux_sym_5931 j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem aux_exists_lem_137 (X : A.AuxNs6103 m) (P : A.aux_sym_309) : ∃ y, X.auxDef_6741 P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (aux_sym_271 X).aux_sym_4273 P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem finrank_eq_of_number_field_lem_6 [NumberField K] (X : A.AuxNs6103 m) {P : A.aux_sym_309} {y : Fin m → K}
    (hy : X.auxDef_6741 P y) : X.aux_decl_136 P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.auxDef_6741 P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := aux_ne_zero_lem_285 hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [AuxNs6103.aux_decl_136, this, csInf_singleton]

theorem aux_lem_12282 : AuxNs4536.AuxNs2533 1 fun A => ∃ P : A.aux_sym_309, IsDense (auxDef_164 P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := aux_lem_31069 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end AuxNs4304.AuxNs98.AuxNs1812
