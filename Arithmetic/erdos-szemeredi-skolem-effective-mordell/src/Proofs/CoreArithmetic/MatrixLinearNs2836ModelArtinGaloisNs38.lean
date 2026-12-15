module
public import Proofs.WittSubspace.MatrixLinearNs2836LawsCoreArithmeticNs2822
public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

variable {k E Θ : Type} [Field k] {𝒮 : MatrixLinearNs708 k}

abbrev ArtinGaloisNs38 (𝒮 : MatrixLinearNs708 k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.PolynomialRingsNs232)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : ArtinGaloisNs80 𝒮 T)

def artinGaloisDef_450 (l : ArtinGaloisNs38 𝒮) (ω : M.schemesCurvesDef_320.forms) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.schemesCurvesDef_750.form (l.2 i) (j.elim ω fun b => M.schemesCurvesDef_320.schemesCurvesDef_20 (M.schemesCurvesDef_750.func (l.1 b)))).det

def sumDef_138 (p : ℕ) (l : ArtinGaloisNs38 𝒮) (η : Fin 𝒮.dim → M.val_fld_1912) (ϖ : Fin 𝒮.dim → M.schemesCurvesDef_320.forms) : T :=
  ∑ a, M.schemesCurvesDef_320.base (η a) ^ p * artinGaloisDef_450 M l (ϖ a)

def IsCoreArithmeticPropPred6 (p : ℕ) (η : E → Fin 𝒮.dim → M.val_fld_1912) (P₀ : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → T)
    (P : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.val_fld_1912 → T) (h_step_hyp_18264 : 𝒮.Frame → Fin 𝒮.dim → M.schemesCurvesDef_320.forms)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.schemesCurvesDef_320.forms), CoreArithmeticNs1076 p M.schemesCurvesDef_320.base 1 δ ∧
    (∀ f, M.schemesCurvesDef_320.IsSchemesCurvesPropPred106 p (M.schemesCurvesDef_726 f) δ (h_step_hyp_18264 f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = sumDef_138 M p l (η e) (h_step_hyp_18264 f) ∧ ∀ i, P l f e i = sumDef_138 M p l (η e) (ϖ f i)
end Model

def IsPrimeEqPred30 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : MatrixLinearNs708 k) (M : ArtinGaloisNs80 𝒮 T) (M' : ArtinGaloisNs80 𝒮 T')
  (φ : M.schemesCurvesDef_320.SchemesCurvesNs576 M'.schemesCurvesDef_320) (η : E → _) (η' : E → Fin 𝒮.dim → M'.val_fld_1912) (u v s : T') P₀ P δ' h_step_hyp_49572,
  IsCoreArithmeticPropPred6 M p η P₀ P → M.schemesCurvesDef_750.PolynomialRingsValuesNs M'.schemesCurvesDef_750 φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.mvpolyPolySuppDef_80 (M.schemesCurvesDef_320.base (η e i))) = fun i => s * M'.schemesCurvesDef_320.base (η' e i)) →
  CoreArithmeticNs1076 p (φ.mvpolyPolySuppDef_80.comp M.schemesCurvesDef_320.base) 1 δ' → φ.SchemesCurvesNs68 p 1 δ' h_step_hyp_49572 → ∀ l f e,
    φ.mvpolyPolySuppDef_80 (P₀ l f e) + ∑ i, φ.mvpolyPolySuppDef_80 (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.mvpolyPolySuppDef_80 (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * sumDef_138 M' p l (η' e) h_step_hyp_49572

def IsMatrixPrimeExistsPred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.forms,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.matrixLinearDef_612 c, d c z ∈ 𝒟.matrixLinearDef_612 c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.val_fld_3152 a z)) →
        𝒟.SchemesCurvesNs68 p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : MatrixLinearNs52 𝒮} {Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim}

def IsCoreArithmeticPropPred10 (η : WittSubspaceStruct260 𝒜 Λ) (p : ℕ) (P₀ : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  IsCoreArithmeticPropPred6 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, IsCoreArithmeticPropPred6 (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def IsCoreArithmeticPropPred58 (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : MatrixLinearNs708 k}
    {𝒜 : MatrixLinearNs52 𝒮} {Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim}, WittSubspaceStruct260 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : MatrixLinearNs708 k) (𝒜 : MatrixLinearNs52 𝒮) (Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim) (η : WittSubspaceStruct260 𝒜 Λ), p ≠ 2 → Q p η

def IsCoreArithmeticExistsPred316 : Prop := IsCoreArithmeticPropPred58 fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P
def IsCoreArithmeticEqPred614 : Prop := IsCoreArithmeticPropPred58 fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.val_fld_294 + (𝒮.rank + 1) * 𝒮.coreArithmeticDef_1082 = b → MatrixLinearWeightNs p b P₀ P
def MatrixLinearSlotNs : Prop := IsCoreArithmeticPropPred58 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P →
  IsSumEqPred44 Λ p P₀ P ∧ SumStruct136 𝒜 p P₀ P
def IsCoreArithmeticEqPred1476 : Prop := IsCoreArithmeticPropPred58 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P → SumStruct134 𝒜 Λ p P
def MatrixLinearNs1296 : Prop := IsCoreArithmeticPropPred58 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, IsCoreArithmeticPropPred10 η p P₀ P → LinIndepSumStruct 𝒜 Λ P₀ P

def CoreArithmeticNs3366 : Prop := IsPrimeEqPred30 → IsCoreArithmeticExistsPred316
def MatrixLinearNs964 : Prop := IsPrimeEqPred30 → IsCoreArithmeticEqPred614
def IsCoreArithmeticEqPred2384 : Prop := IsMatrixPrimeExistsPred12 → IsCoreArithmeticEqPred1476

theorem core_arithmetic_prop_lem_2832 (h₁ : IsCoreArithmeticExistsPred316) (h₂ : IsCoreArithmeticEqPred614) (h₃ : MatrixLinearSlotNs) (h₄ : IsCoreArithmeticEqPred1476)
    (h₅ : MatrixLinearNs1296) : IsPrimeExistsPred158 := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
