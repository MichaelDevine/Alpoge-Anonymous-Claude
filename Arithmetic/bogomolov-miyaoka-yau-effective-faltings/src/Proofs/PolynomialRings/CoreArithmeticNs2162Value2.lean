import Proofs.WittSubspace.MilnorWoodMarkedDisc
import Proofs.PolynomialRings.GenusCombinatoricsGraphEq

noncomputable section

open MvPolynomial Metric Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Cone Genus

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def value_2 (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def IsWittSubspacePropPred52 (C : CoreArithmeticNs2430 R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.card_le_of_prime_lem_16, p j = 0) ∧ ∀ a b, p a * p b = value_2 p (C.f a * C.f b)

structure SchemesCurvesNs12 (R : Type) [CommRing R] (g n : ℕ) extends CoreArithmeticNs2430 R g where
  val : Fin n → ℕ → R

abbrev WittSubspaceNs16 (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def WittSubspaceNs16.mvpolyPolyIdealDef : WittSubspaceNs16 n → ℤ := Sum.elim Prod.snd fun q => q.2

def matrixLinearDef_1230 (g n : ℕ) : Finset (WittSubspaceNs16 n) := (Genus.matrixLinearDef_1230 g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def matrixLinearDef_1268 (g n : ℕ) : Finset (WittSubspaceNs16 n) := (Genus.matrixLinearDef_1268 g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace SchemesCurvesNs12
variable (M : SchemesCurvesNs12 R g n)

def wittSubspaceDef_20 : WittSubspaceNs16 n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def CoreArithmeticModelNs : Prop := M.toCoreArithmeticNs2430.CoreArithmeticModelNs ∧ ∀ i, IsWittSubspacePropPred52 M.toCoreArithmeticNs2430 (M.val i)

def map (ρ : R →+* R') : SchemesCurvesNs12 R' g n := ⟨M.toCoreArithmeticNs2430.map ρ, fun i => ρ ∘ M.val i⟩

def MatrixLinearNs62 (M' : SchemesCurvesNs12 R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.toCoreArithmeticNs2430.MatrixLinearNs62 M'.toCoreArithmeticNs2430 μ Φ ∧ ∀ i j, M.val i j = value_2 (M'.val i) (Φ (M.f j))

def CoreArithmeticNs2712 (μ : Rˣ) (M' : SchemesCurvesNs12 R g n) : Prop := M'.card_le_of_prime_lem_16 = M.card_le_of_prime_lem_16 ∧ ∀ p, M'.wittSubspaceDef_20 p = (μ ^ p.mvpolyPolyIdealDef : Rˣ) * M.wittSubspaceDef_20 p

def ArtinGaloisNs2700 : Prop := ∃ T : R⸨X⸩, CoreArithmeticEchelonNs2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, value_2 (M.val i) (T ^ j) = 0

def CoreArithmeticNs1634 : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def IsForm (S : Finset ℕ) : Prop := M.toCoreArithmeticNs2430.IsForm S ∧ M.CoreArithmeticModelNs

def CoreArithmeticNs3540 (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : SchemesCurvesNs12 R g n) : Prop := M.toCoreArithmeticNs2430.CoreArithmeticNs3540 S b M'.toCoreArithmeticNs2430 ∧
  M'.CoreArithmeticModelNs ∧ ∃ Φ, M.MatrixLinearNs62 M' 1 Φ ∧ Φ (M.polynomial_rings_eq_lem_74 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def IsPolynomialRingsExistsPred114 {ι : Type} (M' : ι → SchemesCurvesNs12 R g n) : Prop := (∀ a, ∃ b, M.CoreArithmeticNs3540 (M' a).card_le_of_prime_lem_16 b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : SchemesCurvesNs12 L g n), (M.map ρ).CoreArithmeticNs3540 S b D → ∃ a, D = (M' a).map ρ

def CoreArithmeticNs946 {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).CoreArithmeticNs1634

def mass_2 (M : SchemesCurvesNs12 ℂ g n) : ℝ := ∑ p ∈ matrixLinearDef_1230 g n with 0 < p.mvpolyPolyIdealDef, ‖M.wittSubspaceDef_20 p‖ ^ (2 * (small g / p.mvpolyPolyIdealDef.toNat))

end SchemesCurvesNs12
end

def CoreArithmeticStruct500 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g), C.CoreArithmeticModelNs →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, IsWittSubspacePropPred52 C p ∧ ∀ y, χ y = value_2 p y.1) ∧ ∀ p, IsWittSubspacePropPred52 C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = value_2 p y.1) ∧ (∀ j, value_2 p (C.f j) = p j) ∧
    (∀ p', IsWittSubspacePropPred52 C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), IsWittSubspacePropPred52 (C.map ρ) (ρ ∘ p) ∧ ∀ y, value_2 (ρ ∘ p) (y.map ρ) = ρ (value_2 p y)) ∧
    ∀ C' μ Φ, C'.CoreArithmeticModelNs → C.MatrixLinearNs62 C' μ Φ → (∃! p', IsWittSubspacePropPred52 C' p' ∧ ∀ j, p j = value_2 p' (Φ (C.f j))) ∧
      ∀ p', IsWittSubspacePropPred52 C' p' → (∀ j, p j = value_2 p' (Φ (C.f j))) → ∀ y ∈ C.ring, value_2 p y = value_2 p' (Φ y)

def PolynomialRingsStruct124 : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : SchemesCurvesNs12 R g n) (C' : ι → CoreArithmeticNs2430 R g), 0 < g →
    IsUnit (small g : R) → M.CoreArithmeticModelNs → M.toCoreArithmeticNs2430.IsPolynomialRingsExistsPred114 C' →
      ∃ p : ι → Fin n → ℕ → R, M.IsPolynomialRingsExistsPred114 fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : SchemesCurvesNs12 K g n) (M' : ι → SchemesCurvesNs12 K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.CoreArithmeticModelNs →
    M.IsPolynomialRingsExistsPred114 M' → (∃ a, ∀ p ∈ matrixLinearDef_1268 g n, (μ : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ matrixLinearDef_1268 g n, (μ : K) ^ p.mvpolyPolyIdealDef * (M' a).wittSubspaceDef_20 p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : SchemesCurvesNs12 O g n), D.CoreArithmeticModelNs ∧ (M' a).CoreArithmeticNs2712 μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).ArtinGaloisNs2700

variable {g n : ℕ}

def IsModel (M : ℂ → SchemesCurvesNs12 ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → SchemesCurvesNs12 ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).wittSubspaceDef_20 p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).card_le_of_prime_lem_16 = (M' 0).card_le_of_prime_lem_16 ∧ (M' s).CoreArithmeticModelNs) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).MatrixLinearNs62 (M' s) (s ^ e) (Φ s)

def IsCoreArithmeticExistsPred28 {X : Type} [TopologicalSpace X] {m : ℕ} (U : MatrixLinearNs626 X m) (M : X → SchemesCurvesNs12 ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → (∃ N e M', IsModel (M ∘ σ) N e M' ∧ ¬ (M' 0).ArtinGaloisNs2700 ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N) ∧
      (e = 0 → (M' 0).CoreArithmeticNs1634 → IsLogNormAbsEventuallyPred σ θ 0)) ∧ (IsLogNormAbsEventuallyPred σ θ 0 → ∃ N M', IsModel (M ∘ σ) N 0 M' ∧ (M' 0).CoreArithmeticNs1634)

def IsContExistsPred20 : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : SchemesCurvesNs12 R g n), 0 < g → M.CoreArithmeticModelNs → M.Smooth2 → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : MatrixLinearNs626 X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.IsMatrixLinearEqPred1430 → (∀ a, U.MatrixLinearNs1264 fun x => ρ x a) → IsCoreArithmeticExistsPred28 U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : TowerConstants X, A.MatrixLinearStruct6 U ψ ∧ A.IsCoreArithmeticIffPred86 U θ

structure ArtinGaloisNs138 (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → WittSubspaceNs16 n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = matrixLinearDef_1230 g n ∧ (∀ p, Q.wt p = (co p).mvpolyPolyIdealDef) ∧ ∀ p, p ∈ Q.matrix_linear_eq_lem_10600 ↔ co p ∈ matrixLinearDef_1268 g n
  matrix_linear_le_lem_2140 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | IsCardLePred18 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : SchemesCurvesNs12 L g n, M.IsForm S₀ ∧ M.wittSubspaceDef_20 ∘ co = x
  forms : ∀ (L : Type) [Field L] [CharZero L] (M : SchemesCurvesNs12 L g n), M.IsForm S₀ → ∀ z,
    z ∈ Q.forms (M.wittSubspaceDef_20 ∘ co) ↔ ∃ b D, M.CoreArithmeticNs3540 (cell z.1) b D ∧ D.wittSubspaceDef_20 ∘ co = z.2
  core_arithmetic_eq_lem_5498 : ∀ (L : Type) [Field L] [CharZero L] (M : SchemesCurvesNs12 L g n) S b, M.IsForm S₀ → Q.CoreArithmeticNs3540 (M.wittSubspaceDef_20 ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.wittSubspaceDef_20 ∘ co) b) (pderiv (Sum.inr l) (Q.IsSubmoduleMatrixMatrixIffPred S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : SchemesCurvesNs12 R g n) S, IsUnit (small g : R) → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = cell S →
    D.CoreArithmeticNs946 fun l => aeval (D.wittSubspaceDef_20 ∘ co) (Q.δ S l)

def IsWittSubmoduleMatrixLePred : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → IsCardLePred18 g S₀ →
  ∃ Q co cell, ArtinGaloisNs138 g n S₀ Q co cell ∧ Q.PolynomialRingsNs10 (G' (g + n))

def IsPolynomialRingsLtPred120 (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → ArtinGaloisNs138 g n S₀ Q co cell → P Q

def IsPolynomialRingsLtPred78 : Prop := ∀ g n S₀ Q co cell, 0 < g → ArtinGaloisNs138 g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : SchemesCurvesNs12 R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : MatrixLinearNs626 X k) (ρ : X → R →+* ℂ), M.IsForm S₀ → 0 < m → CoreArithmeticClosureNs Q (M.wittSubspaceDef_20 ∘ co) w m →
  U.IsMvpolyPolyAbsNeZeroPred2 → (∀ a, U.MatrixLinearNs1264 fun x => ρ x a) → IsCoreArithmeticExistsPred28 U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (mvpolyPolyIdealDef ρ (w 0) - mvpolyPolyIdealDef ρ (w 1))) (mvpolyPolyIdealDef ρ (w 2) - mvpolyPolyIdealDef ρ (w 3))

def IsLogSumExistsPred : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X k)
  (M : X → SchemesCurvesNs12 ℂ g n) (ψ : X → ℝ), 0 < g → U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs ψ → (∀ p, U.MatrixLinearNs1264 fun x => (M x).wittSubspaceDef_20 p) →
  (∀ x ∈ U.Ω, (M x).IsForm S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e M', IsModel (M ∘ σ) N e M' ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveForm ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).mass_2) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def IsPolynomialRingsExistsPred390 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, IsCardLePred18 g S₀ → ∃ Q co cell, ArtinGaloisNs138 g n S₀ Q co cell ∧ Q.IsSchemesCurvesPropPred96 r ε B) →
    MarkedHeightAt g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def IsPolynomialRingsEqPred664 : Prop := IsPolynomialRingsLtPred120 System.CoreArithmeticNs134 → IsNcardExistsPred6 → IsPolynomialRingsLtPred78 → IsContExistsPred20 → IsLogSumExistsPred →
  IsPolynomialRingsLtPred120 System.NcardValStruct

def IsPolynomialRingsLePred114 : Prop := ∀ G, CoreArithmeticNs3170 G → IsArtinGaloisEqPred2244 G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt g n s (1 / (s + 1)) (jump (jump G) s)

def IsPolynomialRingsEqPred1182 : Prop := IsWittSubmoduleMatrixLePred → IsPolynomialRingsLtPred120 System.CoreArithmeticNs134 → IsPolynomialRingsLtPred120 System.WittSubspaceWeightsNs4 → IsPolynomialRingsExistsPred390 → IsPolynomialRingsLePred114

def IsPolynomialRingsEqPred756 : Prop := ∀ (g r : ℕ) (ε B : ℝ), MarkedHeightAt g 0 r ε B → PointHeightAt g r ε B

theorem polynomial_rings_prop_lem_1112 (mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLtPred120 System.CoreArithmeticNs134) (core_arithmetic_prop_lem_212 : IsNcardExistsPred6) (artin_galois_prop_lem_2850 : IsPolynomialRingsLtPred78)
    (tower : IsContExistsPred20) (core_arithmetic_eq_lem_3432 : IsLogSumExistsPred) (weights : IsPolynomialRingsEqPred664) (forms : IsArtinGaloisEqPred1878)
    (h_step_hyp_25238 : IsPolynomialRingsExistsPred390) (last : IsPolynomialRingsEqPred1182) : IsPolynomialRingsLePred114 :=
  last mvpolyPolyDef_1390 witt_subspace_eq_of_mvpoly_poly_lem_350 (fun g n S Q co cell hg h => forms Q (witt_subspace_eq_of_mvpoly_poly_lem_350 g n S Q co cell hg h)
    (weights witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_prop_lem_212 artin_galois_prop_lem_2850 tower core_arithmetic_eq_lem_3432 g n S Q co cell hg h)) h_step_hyp_25238

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
