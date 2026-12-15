import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem

set_option autoImplicit false

namespace ArtinGaloisNs298
open OptimalSubvarieties

def PolynomialRingsNs256 (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, ConvexMeasureSitesNs k g M → P M
def IsPolynomialRingsEqPred918 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), TensorLiouvilleNs16 g r M 𝔲 → Prop) : Prop :=
  ∀ g, PolynomialRingsNs256 k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem PolynomialRingsNs256.core_arithmetic_eq_lem_264 (h : PolynomialRingsNs256 k g P) (h' : PolynomialRingsNs256 k g Q) : PolynomialRingsNs256 k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem PolynomialRingsNs256.mono (h : PolynomialRingsNs256 k g P) (h' : ∀ M, 0 < M → P M → Q M) : PolynomialRingsNs256 k g Q := fun M l => h' M l.1 (h M l)
theorem PolynomialRingsNs256.up (h : PolynomialRingsNs256 k g P) : PolynomialRingsNs256 (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem PolynomialRingsNs256.convex_measure_eventually_lem_2 (h : PolynomialRingsNs256 k (g + g) P) : PolynomialRingsNs256 (k + 1) g P := fun M l => h M l.convex_measure_eventually_lem_2

end ArtinGaloisNs298

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixExistsPred246 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∃ c 𝒯, CoreArithmeticNs3170 g M c 𝒯

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixMemPred8 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (TensorLiouvilleNs16 g r M 𝔲)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMvpolyPolyFinrankLePred10 (inf_place_fld_8 : ℕ) : Prop := IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 D => F.Spec (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 →
    F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) + Module.finrank ℚ 𝔲 = finrankDef_12 𝔥 T

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMvpolyPolyCoeffIffPred10 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (𝔮 𝔟 val_fld_1926 : Lie (g + r)) val_fld_1400 (a a' : ArtinGaloisNs1088 (g + r)), ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 → ConvexMeasureNs1540 𝔮 a →
  a' ∈ submoduleAbsDef 𝔟 a → ConvexMeasureNs1540 val_fld_1926 a' →
    (∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) (D₁ : TensorLiouvilleNs16 g r M val_fld_1400), subsetEqualIndicator g 𝔲 ≤ 𝔟 → IsComplexAnalyticEqPred292 F.AlgebraicNumbers (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbers) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ' ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ'.1 p') ∧ arithmeticAction γ'.1 p' ∈ submoduleAbsDef 𝔟 (arithmeticAction γ.1 p)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixExistsPred24 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (T : ℂ → ArtinGaloisNs1088 (g + r)) (c₀ : tensorLiouvilleDef_74 g r M), IsTensorLiouvilleMemPred8 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) ∧
    ∀ a b, IsMvpolyPolyMatrixExistsPred142 a (artinGaloisDef_934 T) → IsMvpolyPolyMatrixExistsPred142 b (fun t => F.linear_recurrence_le_lem (co M) c₀ (T t)) → finrankDef_12 𝔩 (T 0) + 1 ≤ a + b

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsPolynomialRingsExistsPred334 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (W : Set (ArtinGaloisNs1088 (g + r))), F.Subvariety (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W →
  ∃ (B : Set (ArtinGaloisNs1088 (g + r))) (h : ArtinGaloisNs1088 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.polynomial_rings_iff_lem_218 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) B) ∧
    (∀ T ∈ B, ArtinGaloisNs1668 𝔩 T ∧ B ⊆ submoduleAbsDef 𝔩 T ∧ ∀ h_step_hyp_27536, B ⊆ submoduleAbsDef h_step_hyp_27536 T → 𝔩 ≤ h_step_hyp_27536) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint (g + r)),
      (∀ i, γ i ∈ artin_galois_eq_lem_4852 g r M ∧ ∀ T ∈ B, arithmeticAction (γ i).1 T ∈ B) ∧ ∀ Y, IsTensorLiouvilleExistsPred10 Y →
        A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixExistsPred204 (inf_place_fld_8 : ℕ) : Prop := IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 D => ∀ V (Z : CoreArithmeticStepNs2 g r M 𝔲) (T : ℂ → ArtinGaloisNs1088 (g + r)), F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V →
  IsTensorLiouvilleMemPred8 T → T 0 ∈ Z.CoreArithmeticNs16 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) →
    IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (T 0)) (T 0)) (artinGaloisDef_934 T)) → D.CoreArithmeticNs78 V (T 0)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsPolynomialRingsMemPred4 (inf_place_fld_8 : ℕ) : Prop := IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r _ _ D => ∀ V, F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → ∀ p ∈ absDef_574 g r,
  (∀ p' ∈ absDef_574 g r, ConvexMeasureNs1122 (D.θ p) (D.θ p') → D.coreArithmeticDef_62 p' = D.coreArithmeticDef_62 p ∧ (D.CoreArithmeticNs78 V p' → D.CoreArithmeticNs78 V p)) ∧
  ∀ γ, MatrixLinearNs1276 γ → F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 (arithmeticAction γ.1 '' V) ∧ D.coreArithmeticDef_62 (arithmeticAction γ.1 p) = arithmeticAction γ.1 '' D.coreArithmeticDef_62 p ∧
    (D.CoreArithmeticNs78 (arithmeticAction γ.1 '' V) (arithmeticAction γ.1 p) → D.CoreArithmeticNs78 V p)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixExistsPred72 (inf_place_fld_8 : ℕ) : Prop := IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r _ 𝔲 D => ∀ V (T : ℂ → ArtinGaloisNs1088 (g + r)), F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 V → IsTensorLiouvilleMemPred8 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ submoduleAbsDef (subsetEqualIndicator g 𝔲) (T 0)) → D.CoreArithmeticNs78 V (T 0)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsSumProdExistsPred4 (inf_place_fld_8 : ℕ) : Prop := IsPolynomialRingsEqPred918 inf_place_fld_8 fun g r M 𝔲 D => (∀ T ∈ absDef_574 g r, ∀ (k : AlgClosureLoc10) (e : tensorLiouvilleDef_74 g r M → ℤ), hasDerivDef_8 M ∈ k →
    (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (injDef_100 S) = 0) →
      ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ absDef_574 g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (injDef_100 S) = 0

end OptimalSubvarieties.MatrixLinearNs1842
end
end

