import Proofs.IntermediateField.IntermediateFieldMvpolyPoly44
import Proofs.MvPolynomial.MvpolyFinset4

noncomputable section

open Polynomial IntermediateField

namespace aux_sym_4033

def auxDef_11916 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def AuxNs4222 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, auxDef_11916 O σ → σ y = y

def AuxNs193 (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → AuxNs4222 T y → y ∈ M

def intermediateFieldDef_33 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def algHomComapDef_10 : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (h_step_47882 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), auxDef_11916 h_step_47882 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = h_step_47882 ∧ auxDef_11916 O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def AuxNs85 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, AuxNs4222 T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, AuxNs4222 T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, auxDef_11916 O σ → σ = 1

def auxDef_2517 : Prop := AuxNs193 ℚ

def auxDef_4648 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  AuxNs193 K₀ → AuxNs193 K

def AuxNs1909 : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure AuxNs151 (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  fld_2589 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def auxDef_8598 {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def algHomComplexDef_16 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), AuxNs151 k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ auxDef_8598 x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def convexAlgHomComplexDef : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), AuxNs151 k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, auxDef_8598 x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, auxDef_8598 x U Φ → auxDef_8598 x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def polyAlgHomComplexDef : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), AuxNs151 k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def galoisIntermediateFieldAlgHomDef : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, auxDef_11916 O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ intermediateFieldDef_33 k Ω

def subgroupCardDef : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def AuxNs360 : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, AuxNs4222 T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → AuxNs4222 T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ intermediateFieldDef_33 k Ω

def AuxNs340 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (AuxNs4222 T (c : Ω) → AuxNs4222 T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def intermediateFieldDef : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def complexDef_79 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], AuxNs193 k → AuxNs193 (RatFunc k)

def intermediateFieldDef_67 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → AuxNs193 K

def aux_sym_6479 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → AuxNs6688 O F → AuxNs6688 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def mvpolyDef_136 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  mvpolyDef_82 F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def mvpolyAlgHomDef_15 : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → AuxNs193 K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → AuxNs6688 O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure AuxStruct340 : Prop where
  fld_277 : algHomComapDef_10
  hull : algHomComapDef_10 → AuxNs85
  fld_1866 : AuxNs1765 → AuxNs85 → auxDef_2517
  fld_2979 : auxDef_4648
  aux_sym_3472 : AuxNs1909
  fld_2975 : algHomComplexDef_16
  fld_307 : algHomComplexDef_16 → convexAlgHomComplexDef
  monodromy : AuxNs1909 → convexAlgHomComplexDef → polyAlgHomComplexDef
  generation : polyAlgHomComplexDef → galoisIntermediateFieldAlgHomDef
  fld_1835 : subgroupCardDef
  aux_sym_4581 : AuxNs85 → galoisIntermediateFieldAlgHomDef → subgroupCardDef → AuxNs360
  constants : algHomComapDef_10 → AuxNs340
  irrational : intermediateFieldDef
  fld_557 : AuxNs85 → AuxNs360 → AuxNs340 → intermediateFieldDef → complexDef_79
  fld_736 : auxDef_2517 → auxDef_4648 → complexDef_79 → intermediateFieldDef_67
  aux_sym_8652 : derivationMvpolyMatrixDef_4 → aux_sym_6479
  fld_488 : derivationMvpolyMatrixDef_4 → aux_sym_6479 → mvpolyDef_136
  fld_1626 : derivationMvpolyMatrixDef_4 → aux_sym_6479 → mvpolyDef_136 → mvpolyAlgHomDef_15
  generated : derivationMvpolyMatrixDef_4 → mvpolySubringFinsetDef → intermediateFieldDef_67 → aux_sym_6479 → mvpolyAlgHomDef_15 → AuxNs305.AuxNs5196

theorem aux_lem_21418 (l : AuxStruct340) (s : derivationMvpolyMatrixDef_4) (t : AuxNs1765) (p : mvpolySubringFinsetDef) : intermediateFieldDef_67 ∧ AuxNs305.AuxNs5196 :=
  have h := l.hull l.fld_277
  have a := l.fld_736 (l.fld_1866 t h) l.fld_2979 (l.fld_557 h (l.aux_sym_4581 h
    (l.generation (l.monodromy l.aux_sym_3472 (l.fld_307 l.fld_2975))) l.fld_1835) (l.constants l.fld_277) l.irrational)
  ⟨a, l.generated s p a (l.aux_sym_8652 s) (l.fld_1626 s (l.aux_sym_8652 s) (l.fld_488 s (l.aux_sym_8652 s)))⟩

end aux_sym_4033
