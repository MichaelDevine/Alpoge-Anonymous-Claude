import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.ArtinGalois.GeneralPositionCutOutIn

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 Set
def IsSurjExistsPred12 : Prop := PolynomialRingsNs2322 fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), ArtinGaloisNs k L →
  IsTranscendenceBasis k t → IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType (adjoin k (range s)) S → GeneralType Ω L
def IsArtinGaloisEqPred1672 : Prop := IsMatrixLinearExistsPred558 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → IsCoreArithmeticExistsPred514 → IsSurjExistsPred12
def IsArtinGaloisEqPred324 : Prop := IsMatrixLinearEqPred912 → IsSurjExistsPred12 → IsSurjExistsPred
def ArtinGaloisStruct382 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def IsArtinGaloisExistsPred78 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ polyIdealPrimeDef k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (val_fld_48 : ν → L'), s ∉ polyIdealPrimeDef k c' → polyIdealPrimeDef k (Sum.elim c ξ) ≤ polyIdealPrimeDef k (Sum.elim (algebraMap _ L' ∘ c') val_fld_48) →
    (∀ x : ν → k, polyIdealPrimeDef k (Sum.elim c ξ) ≤ polyIdealPrimeDef k (Sum.elim c' x) → polyIdealPrimeDef k val_fld_48 ≤ polyIdealPrimeDef k x) → GeneralType k (adjoin k (range (val_fld_48 ∘ e))) →
    GeneralType (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def IsSubmoduleExistsPred76 : Prop := PolynomialRingsNs2322 fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → PolynomialRingsNs1702 ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ polyIdealPrimeDef F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ polyIdealPrimeDef F ξ ≤ polyIdealPrimeDef F x ∧ P ∉ polyIdealPrimeDef F x) → ∀ W : IntermediateField F L, GeneralType F W → W = ⊥
def IsArtinGaloisEqPred1368 : Prop := IsMatrixLinearEqPred912 → IsSubmoduleExistsPred76 → IsArtinGaloisExistsPred78 → GeneralPosition.Uniform2
def IsNcardExistsPred4 : Prop := ArtinGaloisStruct382 fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ GeneralPosition.CutOutInWeight B Z
def IsArtinGaloisEqPred1536 : Prop := IsNcardExistsPred4 → GeneralPosition.Uniform2 → GeneralPosition.CombinatoricsGraphNs30
def IsArtinGaloisEqPred1374 : Prop := GeneralPosition.CombinatoricsGraphNs30 → GeneralPosition.Count2
def IsArtinGaloisEqPred336 : Prop := (GeneralPosition.Uniform2 → Uniform2) ∧ (GeneralPosition.CombinatoricsGraphNs30 → CombinatoricsGraphNs30) ∧ (GeneralPosition.Count2 → Count2)
def IsArtinGaloisEqPred2040 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → MatrixLinearStruct144 → IsMatrixLinearExistsPred516 → IsCardLePred120 → IsArtinGaloisExistsPred78 → IsNcardExistsPred4 → GeneralPosition.SchemesCurvesNs14
theorem artin_galois_prop_lem_214 (g : IsArtinGaloisExistsPred374 ∧ IsArtinGaloisEqPred1032) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (sub : IsMatrixLinearEqPred912) (deriv_norm_integral_le_lem_2 : MatrixLinearNs2428) (l : IsCoreArithmeticExistsPred514) (abs_exists_lem_148 : IsArtinGaloisEqPred1672) (matrix_linear_prop_lem_62 : IsArtinGaloisEqPred324) (lin_indep_exists_lem : IsSurjExistsPred12 → IsArtinGaloisExistsPred78) (abelian_heights_prop_of_ideal_prime_lem_4 : IsSubmoduleExistsPred76) (SurjStruct4 : IsArtinGaloisEqPred1368)
    (comp : IsNcardExistsPred4) (polynomial_rings_iff_lem_290 : IsArtinGaloisEqPred1536) (card_le_of_mvpoly_poly_lem_20 : IsArtinGaloisEqPred1374) (q : IsArtinGaloisEqPred336) (hyp : IsMatrixLinearEqPred12) (matrix_linear_prop_of_val_lem_8 : GT.IsPolyNatDegIffPred) : Quantitative ∧ GeneralPosition.Quantitative :=
  have k := abs_exists_lem_148 val_abs_ne_zero_lem_4 sub deriv_norm_integral_le_lem_2 l
  have u := SurjStruct4 sub abelian_heights_prop_of_ideal_prime_lem_4 (lin_indep_exists_lem k)
  have c := polynomial_rings_iff_lem_290 comp u
  ⟨⟨⟨g.1, g.2, matrix_linear_prop_lem_62 sub k⟩, q.1 u, q.2.1 c, q.2.2 (card_le_of_mvpoly_poly_lem_20 c), hyp matrix_linear_prop_of_val_lem_8 sub (q.2.2 (card_le_of_mvpoly_poly_lem_20 c))⟩, u, c, card_le_of_mvpoly_poly_lem_20 c⟩
end UniformBounds
