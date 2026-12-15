module
public import Proofs.WittSubspace.MatrixLinearNs2836WittSubspaceLaws
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear4
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyStruct84

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial MatrixLinearNs24 Matrix Arithmetic2.MatrixLinearNs88

structure CoreArithmeticNs2822 (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : MatrixLinearNs708 k}

structure MatrixMatrixDetStruct {T : Type} [CommRing T] [Algebra k T] (M : ArtinGaloisNs80 𝒮 T) (Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.val_fld_1912
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.ComplexAnalyticNs64 → M.Lift
  sub_mem : ∀ b c c', M.schemesCurvesDef_320.red (ℓ b c) - M.schemesCurvesDef_320.red (ℓ b c') ∈ M.schemesCurvesDef_320.overlap c c'
  deriv_mem_fld : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.val_fld_1912) (d : 𝒮.ComplexAnalyticNs64 → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.schemesCurvesDef_726 f).part i b)) ∧
    (∀ c, ∀ z ∈ M.schemesCurvesDef_320.matrixLinearDef_612 c, d c z ∈ M.schemesCurvesDef_320.matrixLinearDef_612 c) ∧
    (∀ c z, d c z = d M.schemesCurvesDef_320.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.schemesCurvesDef_320.val_fld_3152 a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.schemesCurvesDef_726 f).part i (algebraMap _ _ (Λ.t c))

structure WittSubspaceStruct260 (𝒜 : MatrixLinearNs52 𝒮) (Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim) where
  gen : MatrixMatrixDetStruct 𝒜.gen Λ
  loc : ∀ a, MatrixMatrixDetStruct (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).mvpolyPolySuppDef_80 ((𝒜.loc a).schemesCurvesDef_320.base ((loc a).η e i))) =
    fun i => 𝒜.gen.schemesCurvesDef_320.base (gen.η e i)
  matrixLinearDef_136 : ∀ t e, (𝒜.matrixLinearDef_136 t).matrix *ᵥ (fun i => (𝒜.matrixLinearDef_136 t).mvpolyPolySuppDef_80 (𝒜.gen.schemesCurvesDef_320.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.schemesCurvesDef_320.base (gen.η e i)

section Laws
variable (𝒜 : MatrixLinearNs52 𝒮) (Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def MatrixLinearWeightNs : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.val_fld_3806 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.val_fld_3806 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def IsSumEqPred44 : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def SumStruct136 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.CoreArithmeticNs150 x →
  CoreArithmeticNs1076 p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def SumStruct134 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.CoreArithmeticNs150 x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def LinIndepSumStruct : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.Regular2 x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def IsWittSubspaceEqPred530 : Prop := MatrixLinearWeightNs p b P₀ P ∧ IsSumEqPred44 Λ p P₀ P ∧ SumStruct136 𝒜 p P₀ P ∧ SumStruct134 𝒜 Λ p P ∧ LinIndepSumStruct 𝒜 Λ P₀ P
end Laws

def IsPrimeExistsPred158 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : MatrixLinearNs708 k) (𝒜 : MatrixLinearNs52 𝒮) (Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  WittSubspaceStruct260 𝒜 Λ → 𝒮.rank * 𝒮.val_fld_294 + (𝒮.rank + 1) * 𝒮.coreArithmeticDef_1082 = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), IsWittSubspaceEqPred530 𝒜 Λ p b P₀ P

def IsWittSubspacePropPred16 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : MatrixLinearNs1642 R K g) (ι : E → F.val_fld_2828)
    (Λ : CoreArithmeticNs2822 R E Θ g) : Prop := F.val_fld_4926 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.val_fld_466 → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ artin_galois_eq_lem_7100 (matrixLinearDef_4 K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.val_fld_3646 e ⬝ᵥ v *ᵥ F.val_fld_3646 e' ∈ matrixLinearDef_4 K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.val_fld_3646 (ι e) ⬝ᵥ v *ᵥ F.val_fld_3646 (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def PolynomialRingsNs806 : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : MatrixLinearNs1642 R K g) (ι : E → F.val_fld_2828) (Λ : CoreArithmeticNs2822 R E Θ g)
  (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k), Nonempty F.Open → IsWittSubspacePropPred16 F ι Λ → ∃ 𝒜 : MatrixLinearNs52 (F.matrixLinearDef_604 ρ),
    Nonempty (WittSubspaceStruct260 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.CoreArithmeticNs150 x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular2 x

def WittSubspaceLawsNs2.IsCardAbsSumLePred2 {𝒞 : Cone} {g g' : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : CoreArithmeticNs2822 B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def WittSubspaceLawsNs2.IsMvpolyPolyWeightedHomogExistsPred40 {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))).Separable ∧
    ∀ ω : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : MatrixLinearNs708 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (𝒜 : MatrixLinearNs52 𝒮)
      (π : 𝒞.MvpolyPolyStruct84 (𝒞.mvpolyPolyIdealDef_192 root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.val_fld_3806 = 𝒞.k₁ ∧ IsWittSubspaceEqPred530 𝒜 (𝓗.IsCardAbsSumLePred2 h π.toBase) p b P₀ P

def WittSubspaceNs1094 : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (b p₀ : ℕ), 𝓗.IsMvpolyPolyWeightedHomogExistsPred40 b p₀ → 𝓗.WittSubspaceNs788 b p₀

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
