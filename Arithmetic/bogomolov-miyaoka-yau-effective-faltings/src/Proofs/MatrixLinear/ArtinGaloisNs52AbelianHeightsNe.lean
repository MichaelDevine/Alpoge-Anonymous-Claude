import Proofs.ArtinGalois.ArtinGaloisNs52CoreArithmeticEq

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

def IsAbelianHeightsNeZeroPred70 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), ArtinGaloisNs356 F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def ZetaLSeriesNs : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def MatrixLinearStruct146 : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, ArtinGaloisNs356 F v ∧ ∀ i, v (x i) = q i

def CombinatoricsGraphNs34 : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ core_arithmetic_eq_lem_154 id S = core_arithmetic_eq_lem_154 id A + core_arithmetic_eq_lem_154 id B

def CombinatoricsGraphNs12 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), MatrixLinearNs2662 F A →
  ∃ c : ℕ, c • core_arithmetic_eq_lem_154 id A - core_arithmetic_eq_lem_154 id B ∈ EffectiveForm F

def MatrixLinearStruct246 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), ArtinGaloisStruct470 F η →
  (∀ A B S, core_arithmetic_eq_lem_154 id S = core_arithmetic_eq_lem_154 id A + core_arithmetic_eq_lem_154 id B → η S = η A + η B) ∧ ∀ A B, core_arithmetic_eq_lem_154 id B - core_arithmetic_eq_lem_154 id A ∈ EffectiveForm F → η A ≤ η B

def WittSubspaceNs960 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ PolynomialRingsNs2238 F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ PolynomialRingsNs2238 F (φ - core_arithmetic_eq_lem_154 a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def CoreArithmeticNs24 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, MatrixLinearNs2846 F (PolynomialRingsNs2238 F (φ - core_arithmetic_eq_lem_154 a s)) d →
    MatrixLinearNs2846 (adjoin F (insert y (range w))) (algebraMap M E '' PolynomialRingsNs2238 F φ) e → MatrixLinearNs2846 F (PolynomialRingsNs2238 F φ) (d + e)

def IsMatrixLinearEqPred1180 (m : ℕ) : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → AlgClosureLoc10 F (IsConvexMeasureExistsPred2 W a fun _ => s) → ∀ n : ℕ,
    MatrixLinearNs2846 F (PolynomialRingsNs2238 F (n • core_arithmetic_eq_lem_154 a s)) (deg_ne_lem F (IsConvexMeasureExistsPred2 W a fun _ => s) * (n + m).choose m)

def IsMatrixLinearLePred148 (m : ℕ) : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → AlgClosureLoc10 F (IsConvexMeasureExistsPred2 W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • core_arithmetic_eq_lem_154 a s → MatrixLinearNs2846 F (PolynomialRingsNs2238 F (φ - core_arithmetic_eq_lem_154 a s₀)) d →
      MatrixLinearNs2846 F (PolynomialRingsNs2238 F φ) (d + deg_ne_lem F (IsConvexMeasureExistsPred2 W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def IsMatrixLinearEqPred1712 : Prop := ∀ m, IsMatrixLinearEqPred1180 m → IsMatrixLinearLePred148 m

def IsMatrixLinearEqPred690 : Prop := IsMatrixLinearEqPred1180 0 ∧ ∀ m, IsMatrixLinearLePred148 m → IsMatrixLinearEqPred1180 (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), GeneralPosition M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), GeneralPosition M W → GeneralPosition M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def WittSubspaceNs896 : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def ArtinGaloisNs748 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), AlgClosureLoc10 F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), AlgClosureLoc10 F x → AlgebraicIndependent F y → AlgClosureLoc10 F y

def MatrixLinearNs1826 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), AlgClosureLoc10 F x → GeneralPosition M W →
  AlgClosureLoc10 (adjoin F (range W)) fun i => algebraMap M E (x i)

def MatrixLinearGradingNs : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), GeneralPosition M W → IsAlgebraic (adjoin F (IsConvexMeasureExistsPred2 W a A '' {.inr j}ᶜ)) (IsConvexMeasureExistsPred2 W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (IsConvexMeasureExistsPred2 W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def WittSubspaceNs64 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), AlgClosureLoc10 F x → GeneralPosition M W → (∀ j, MatrixLinearNs2662 F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => IsConvexMeasureExistsPred2 W id A (.inr j)

def Indep : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), AlgClosureLoc10 F x → GeneralPosition M W → (∀ j, MatrixLinearNs2662 F (A j)) → AlgClosureLoc10 F (IsConvexMeasureExistsPred2 W id A)

def IsMatrixLinearEqPred : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), GeneralPosition M W → deg_ne_lem F (IsConvexMeasureExistsPred2 W a (A ∘ σ)) = deg_ne_lem F (IsConvexMeasureExistsPred2 W a A)

def MatrixLinearNs1024 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → ConvexMeasureNs74 N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), ConvexMeasureNs74 N (Submodule.span N (algebraMap M E '' S) : Set E) d → ConvexMeasureNs74 F S d

def IsInjSumExistsPred6 : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def AbelianHeightsNs112 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), GeneralPosition M W →
  MatrixLinearNs2662 F A → AlgClosureLoc10 F (IsConvexMeasureExistsPred2 W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    ConvexMeasureNs74 F (PolynomialRingsNs2238 F ((n + c) • core_arithmetic_eq_lem_154 id A)) (deg_ne_lem F (IsConvexMeasureExistsPred2 W id fun _ => A) * (n + m).choose m)

def General : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    ArtinGaloisNs356 (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def IsMatrixLinearMemPred : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  AlgClosureLoc10 F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def IsMatrixLinearEqPred1042 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), AlgClosureLoc10 F x → AlgebraicIndependent F (IsConvexMeasureExistsPred2 W id A) →
    ArtinGaloisNs356 (adjoin F (IsConvexMeasureExistsPred2 W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (IsConvexMeasureExistsPred2 W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def FinrankLogStruct10 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (N : CoreArithmeticNs172 L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def FinrankStruct130 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def MatrixLinearStruct364 : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def CoreArithmeticEvalNs : Prop := IsArtinGaloisPropPred64 fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def WittSubspaceNs16 : Prop := IsArtinGaloisPropPred64 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def IsIdealExistsPred32 : Prop := IsArtinGaloisPropPred64 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → CoreArithmeticValuesNs (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def IsMvpolyPolyFinrankExistsPred92 : Prop := IsArtinGaloisPropPred64 fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), AlgClosureLoc10 F x → GeneralPosition M W → (∀ j, MatrixLinearNs2662 F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), ArtinGaloisStruct470 F η ∧ 0 < γ ∧ ∀ B, MatrixLinearNs2662 F B → (deg_ne_lem F (IsConvexMeasureExistsPred2 W id (Fin.cons B A)) : ℝ) = γ * η B

def ConvexMeasureNs62 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  AlgClosureLoc10 F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, IsLinIndepSubmoduleMatrixExistsPred4 F I

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
