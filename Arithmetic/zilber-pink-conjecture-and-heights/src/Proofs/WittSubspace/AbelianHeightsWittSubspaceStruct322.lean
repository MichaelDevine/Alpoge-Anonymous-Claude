module
public import Proofs.WittSubspace.AbelianHeightsCone
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart2
public import Proofs.SchemesCurves.MatrixLinearNs24SchemesCurvesNs262

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

def WittSubspaceStruct322 (g : ℕ) : Type := FractionRing (combinatoricsGraphDef_64 g)

instance WittSubspaceStruct322.val_fld_2 : Field (WittSubspaceStruct322 g) := inferInstanceAs (Field (FractionRing (combinatoricsGraphDef_64 g)))

instance WittSubspaceStruct322.val_fld_6 : Algebra (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) :=
  inferInstanceAs (Algebra (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)))

instance WittSubspaceStruct322.val_fld_1262 : IsFractionRing (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) :=
  inferInstanceAs (IsFractionRing (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)))

instance WittSubspaceStruct322.val_fld_2986 : Algebra ℂ (WittSubspaceStruct322 g) :=
  ((algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (algebraMap ℂ (combinatoricsGraphDef_64 g))).toAlgebra

instance WittSubspaceStruct322.val_fld_3894 : IsScalarTower ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance WittSubspaceStruct322.val_fld_5510 : Algebra ℚ (WittSubspaceStruct322 g) :=
  ((algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp (algebraMap ℚ (combinatoricsGraphDef_64 g))).toAlgebra

instance WittSubspaceStruct322.val_fld_4808 : IsScalarTower ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def WittSubspaceNs854 (d : ℕ) (x : WittSubspaceStruct322 g) : Prop :=
  ∃ (e : ℕ) (P Q : combinatoricsGraphDef_64 g), Q ≠ 0 ∧ WittSubspaceNs1122 (d + e) P ∧ WittSubspaceNs1122 e Q ∧
    x * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) Q = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) P

namespace Cone

variable (𝒞 : Cone)

abbrev MvpolyPolyStruct298 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev zmodDef_152 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.MvpolyPolyStruct298 := Ideal.Quotient.mk 𝒞.I G

abbrev MvpolyPolyIdealStruct (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.zmodDef_152 u)

def mvpolyPolyIdealDef_128 {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev matrixDef_458 {M : ℕ} (val_fld_4770 : 𝒞.θ ≃ CoreArithmeticNs3768 g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.matrixDef_90 val_fld_4770 (fun y => value y τ) τ

end Cone

structure PolynomialRingsNs1592 (g M : ℕ) where
  cone : Cone
  val_fld_4770 : cone.θ ≃ CoreArithmeticNs3768 g M
  val_fld_2292 : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  artin_galois_lt_lem_414 : 0 < c
  k₁_eq : cone.k₁ = abelianHeightsDef_282 g
  core_arithmetic_eq_lem_5708 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    (∀ G ∈ cone.I, aeval (cone.matrixDef_458 val_fld_4770 value τ) G = 0) ∧
    (∃ α, aeval (cone.matrixDef_458 val_fld_4770 value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.matrixDef_458 val_fld_4770 value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.matrixDef_458 val_fld_4770 value τ) (cone.W f) = c * matrixDetMatrixDef_8 M τ (val_fld_2292 f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* WittSubspaceStruct322 g
  prop_fld_1078 : RingHom.ker ρ = cone.I
  prop_fld_1262 : ∀ a, ρ (X (Sum.inl a)) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixSumMatrixDef_10 M (val_fld_4770 a))
  prop_fld_1040 : ∀ f, ρ (cone.W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M (val_fld_2292 f))
  D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homog_fld_2 : ∀ E, (D E).IsWeightedHomogeneous cone.mvpolyPolyIdealDef (g + 2)
  prop_fld_230 : ∀ E, ρ (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homog_fld_4 : root.IsWeightedHomogeneous cone.mvpolyPolyIdealDef 0
  prop_fld_2170 : ρ root = algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  weighted_homog_fld : ∀ k, (ch k).IsWeightedHomogeneous cone.mvpolyPolyIdealDef (4 ^ g)
  prop_fld_122 : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ,
    (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      ρ (ch k) = ∑ σ, (n σ : WittSubspaceStruct322 g) *
        algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1
  prop_fld_1976 : ∀ k, ch k ∉ cone.I
  mvpoly_poly_exists_fld : ∀ F ∈ IsAbsMemPred30 g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F
  artin_galois_mem_of_ideal_prime_lem_22 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g),
    F ∈ IsAbsMemPred30 g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F
  mvpoly_poly_fld_14 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.mvpolyPolyIdealDef d → WittSubspaceNs854 d (ρ G)
  N₀ : ℕ
  val_fld_3970 : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.MvpolyPolyIdealStruct (C (N : ℤ) * ch k))
  abelian_heights_eq_of_sum_lem_4 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.MvpolyPolyStruct298 (cone.MvpolyPolyIdealStruct (C (N : ℤ) * ch k)) (cone.zmodDef_152 (cone.W f))) = ⊤
  submodule_eq_lem_356 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.MvpolyPolyStruct298 (cone.MvpolyPolyIdealStruct (C (N : ℤ) * ch k)) (cone.zmodDef_152 (D E))) = ⊤
  schemesCurvesDef_726 : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    MatrixLinearNs24.SchemesCurvesNs160 ℤ (fun s => algebraMap cone.MvpolyPolyStruct298 (cone.MvpolyPolyIdealStruct (C (N : ℤ) * ch k))
      (cone.zmodDef_152 (X (Sum.inl (val_fld_4770.symm (val_fld_2292 f s))))))
      (algebraMap cone.MvpolyPolyStruct298 (cone.MvpolyPolyIdealStruct (C (N : ℤ) * ch k)) (cone.zmodDef_152 (cone.W f)))
  Φ : Polynomial ℤ
  val_fld_3440 : Φ.Monic
  poly_mem_fld : Polynomial.aeval root Φ ∈ cone.I
  prime_separable_dvd_fld : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.mvpolyPolyIdealDef_128 root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.mvpolyPolyIdealDef_128 root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.mvpolyPolyIdealDef_128 root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.mvpolyPolyIdealDef_128 root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.mvpolyPolyIdealDef_128 root ω)
      [Ideal.Quotient.mk (cone.mvpolyPolyIdealDef_128 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.mvpolyPolyIdealDef_128 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  prop_fld_2070 : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  matrix_linear_iff_of_submodule_lem_22 : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def IsWittSubspaceExistsPred302 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (PolynomialRingsNs1592 g M)

theorem PolynomialRingsNs1592.witt_subspace_eq_lem_18 {M : ℕ} (T : PolynomialRingsNs1592 g M) : T.cone.CoreArithmeticNs218 g M :=
  ⟨T.k₁_eq, T.val_fld_4770, T.val_fld_2292, T.value, T.c, by exact_mod_cast T.artin_galois_lt_lem_414.ne', T.core_arithmetic_eq_lem_5708⟩

end Arithmetic2.AbelianHeights
