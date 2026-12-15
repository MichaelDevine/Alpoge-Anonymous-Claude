import Proofs.ArtinGalois.SmoothHypersurfacesMvpolyPolyExists
import Proofs.PolynomialRings.QuantitativeArtinGaloisNs2364

noncomputable section

open Polynomial IntermediateField

namespace SmoothHypersurfaces

def IsCoreArithmeticLePred428 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def ArtinGaloisNs1938 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, IsCoreArithmeticLePred428 O σ → σ y = y

def ArtinGaloisNs30 (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → ArtinGaloisNs1938 T y → y ∈ M

def absDef_272 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def ArtinGaloisStruct380 : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (h_step_hyp_54108 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), IsCoreArithmeticLePred428 h_step_hyp_54108 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = h_step_hyp_54108 ∧ IsCoreArithmeticLePred428 O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def WittSubspaceNs20 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, ArtinGaloisNs1938 T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, ArtinGaloisNs1938 T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, IsCoreArithmeticLePred428 O σ → σ = 1

def IsArtinGaloisEqPred380 : Prop := ArtinGaloisNs30 ℚ

def ArtinGaloisStruct228 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  ArtinGaloisNs30 K₀ → ArtinGaloisNs30 K

def Plane : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure AbelianHeightsNs8 (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  val_fld_5854 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def IsNatDegEqZeroPred {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def ArtinGaloisStruct408 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), AbelianHeightsNs8 k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ IsNatDegEqZeroPred x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def ConvexStruct : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), AbelianHeightsNs8 k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, IsNatDegEqZeroPred x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, IsNatDegEqZeroPred x U Φ → IsNatDegEqZeroPred x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def IsArtinGaloisExistsPred220 : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), AbelianHeightsNs8 k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def GaloisStruct : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, IsCoreArithmeticLePred428 O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ absDef_272 k Ω

def IsCardExistsPred60 : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def CoreArithmeticNs184 : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, ArtinGaloisNs1938 T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → ArtinGaloisNs1938 T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ absDef_272 k Ω

def WittSubspaceNs54 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (ArtinGaloisNs1938 T (c : Ω) → ArtinGaloisNs1938 T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def AbsStruct : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def ArtinGaloisStruct78 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], ArtinGaloisNs30 k → ArtinGaloisNs30 (RatFunc k)

def ArtinGaloisStruct560 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ArtinGaloisNs30 K

def MatrixLinearNs1664 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → ArtinGaloisNs3078 O F → ArtinGaloisNs3078 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def IsMvpolyPolyAbsLePred2 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  IsSmoothForm F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def IsMvpolyPolyExistsPred132 : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → ArtinGaloisNs30 K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → ArtinGaloisNs3078 O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure ArtinGaloisStruct680 : Prop where
  val_fld_600 : ArtinGaloisStruct380
  hull : ArtinGaloisStruct380 → WittSubspaceNs20
  val_fld_4234 : WittSubspaceNs276 → WittSubspaceNs20 → IsArtinGaloisEqPred380
  val_fld_6716 : ArtinGaloisStruct228
  CombinatoricsGraphNs350 : Plane
  val_fld_6704 : ArtinGaloisStruct408
  val_fld_668 : ArtinGaloisStruct408 → ConvexStruct
  monodromy : Plane → ConvexStruct → IsArtinGaloisExistsPred220
  generation : IsArtinGaloisExistsPred220 → GaloisStruct
  val_fld_4162 : IsCardExistsPred60
  schemes_curves_eq_lem_1644 : WittSubspaceNs20 → GaloisStruct → IsCardExistsPred60 → CoreArithmeticNs184
  constants : ArtinGaloisStruct380 → WittSubspaceNs54
  irrational : AbsStruct
  val_fld_1224 : WittSubspaceNs20 → CoreArithmeticNs184 → WittSubspaceNs54 → AbsStruct → ArtinGaloisStruct78
  val_fld_1660 : IsArtinGaloisEqPred380 → ArtinGaloisStruct228 → ArtinGaloisStruct78 → ArtinGaloisStruct560
  core_arithmetic_eq_lem_20108 : IsMvpolyPolyEqPred100 → MatrixLinearNs1664
  val_fld_1060 : IsMvpolyPolyEqPred100 → MatrixLinearNs1664 → IsMvpolyPolyAbsLePred2
  val_fld_3668 : IsMvpolyPolyEqPred100 → MatrixLinearNs1664 → IsMvpolyPolyAbsLePred2 → IsMvpolyPolyExistsPred132
  generated : IsMvpolyPolyEqPred100 → IsMvpolyPolyExistsPred140 → ArtinGaloisStruct560 → MatrixLinearNs1664 → IsMvpolyPolyExistsPred132 → Quantitative.ArtinGaloisNs2364

theorem artin_galois_eq_lem_6698 (l : ArtinGaloisStruct680) (s : IsMvpolyPolyEqPred100) (t : WittSubspaceNs276) (p : IsMvpolyPolyExistsPred140) : ArtinGaloisStruct560 ∧ Quantitative.ArtinGaloisNs2364 :=
  have h := l.hull l.val_fld_600
  have a := l.val_fld_1660 (l.val_fld_4234 t h) l.val_fld_6716 (l.val_fld_1224 h (l.schemes_curves_eq_lem_1644 h
    (l.generation (l.monodromy l.CombinatoricsGraphNs350 (l.val_fld_668 l.val_fld_6704))) l.val_fld_4162) (l.constants l.val_fld_600) l.irrational)
  ⟨a, l.generated s p a (l.core_arithmetic_eq_lem_20108 s) (l.val_fld_3668 s (l.core_arithmetic_eq_lem_20108 s) (l.val_fld_1060 s (l.core_arithmetic_eq_lem_20108 s)))⟩

end SmoothHypersurfaces
