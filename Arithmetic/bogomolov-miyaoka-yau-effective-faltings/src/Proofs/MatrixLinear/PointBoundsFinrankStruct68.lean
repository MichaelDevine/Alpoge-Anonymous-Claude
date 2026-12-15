import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.ArtinGalois.CoreArithmeticNs3662MvpolyPoly1390

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField ArtinGaloisNs2148

def FinrankStruct68 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F), IsMatrixLinearEqZeroPred32 X →
  genus k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def FinrankStruct : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def IsMatrixLinearEqPred1626 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), MatrixLinearNs2546 i.toRingHom j → ∀ X : Frame Ω' F', IsMatrixLinearEqZeroPred32 X

def PolynomialRingsNs232 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  (∀ c, algebraMap Ω F c ∈ mvpolyPolyDef_1390 Ω F ↔ c ∈ absDef_170 Ω F) ∧ Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ mvpolyPolyDef_1390 Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ absDef_170 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def CoreArithmeticNs48 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : mvpolyPolyDef_1390 Ω F →+* K),
    (∀ (c : Ω) (f : mvpolyPolyDef_1390 Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : mvpolyPolyDef_1390 Ω F, j f.1 = p f

def AbelianHeightsNs4 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∃ t ∈ mvpolyPolyDef_1390 Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def IsFinrankExistsPred168 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], WittSubspaceNs156 Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    CoreArithmeticValuesNs L t → ∀ (N : CoreArithmeticNs172 L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def IsFinrankExistsPred14 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], WittSubspaceNs156 Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure ArtinGaloisNs206 : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : LinearRecurrenceNs64
  pairing : MatrixLinearStruct8
  derive : IsDerivSumExistsPred4
  val_fld_148 : IsWittSubspaceExistsPred268
  ext : IsPolynomialRingsEqPred920
  artin_galois_prop_of_submodule_lem_10 : IsTendstoExistsPred6
  val_fld_2188 : PolynomialRingsStruct290
  core_arithmetic_exists_lem_1016 : ConvexMeasureNs1152
  square : MatrixLinearLinearNs
  val_fld_5834 : PolynomialRingsStruct26
  descend : PolynomialRingsNs920
  val_fld_2778 : PolynomialRingsStruct174

def IsMatrixLinearEqPred1654 : Prop := ArtinGaloisNs206 → FinrankStruct68
def IsMatrixLinearEqPred1166 : Prop := ArtinGaloisNs206 → FinrankStruct
def IsMatrixLinearEqPred468 : Prop := ArtinGaloisNs206 → IsMatrixLinearEqPred1626
def IsPolynomialRingsEqPred1158 : Prop := ArtinGaloisNs206 → IsMatrixLinearEqPred1626 → PolynomialRingsNs232
def IsMatrixLinearEqPred1892 : Prop := ArtinGaloisNs206 → PolynomialRingsNs232 → CoreArithmeticNs48
def IsConvexMeasureEqPred90 : Prop := ArtinGaloisNs206 → IsMatrixLinearEqPred1626 → PolynomialRingsNs232 → AbelianHeightsNs4
def IsMatrixLinearEqPred892 : Prop := ArtinGaloisNs206 → ConvexMeasureNs48 → FinrankStruct68 → FinrankStruct → IsMatrixLinearEqPred1626 → PolynomialRingsNs232 → CoreArithmeticNs48 → IsFinrankExistsPred168
def IsMatrixLinearEqPred1148 : Prop := ArtinGaloisNs206 → PolynomialRingsNs232 → AbelianHeightsNs4 → IsFinrankExistsPred14
def IsMatrixLinearEqPred1424 : Prop := ArtinGaloisNs206 → IsMatrixLinearEqPred1626 → PolynomialRingsNs232 → IsArtinGaloisIffPred38

end Arithmetic2.CoreArithmeticNs3662.PointBounds
