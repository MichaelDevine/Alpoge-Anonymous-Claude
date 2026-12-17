module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Proofs.MvPolynomial.MvpolyPolySubmodule2
public import Proofs.WittVector.WittMvpolyPoly38

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

def AuxNs2918 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ aux_sym_388 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def AuxNs4882 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  AuxNs2918 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | AuxNs1421 d.2} fun (o : Option (Option (auxDef_8359 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * matrixComplexDef_138 M d.2 (f i)

def matrixComplexDef_8 (g M s : ℕ) : Prop := (∀ a : aux_sym_10374 g M, AuxNs4882 s M 1 fun τ => matrixComplexDef_138 M τ a) ∧
  (∀ f : Frame g M, AuxNs4882 s M (auxDef_4242 g) fun τ => auxDef_8630 M τ f) ∧
  (∀ E : Fin g → aux_sym_10374 g M, AuxNs4882 s M (g + 2) fun τ => matrixDetComplexDef_47 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → aux_sym_10374 g M),
    AuxNs2918 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | AuxNs1421 d.2.1}
      (Sum.elim (fun i d => d.1.1 * matrixComplexDef_138 M d.2.1 (f i)) fun j d => d.1.2 * aux_sym_3667 M d.2.1 d.2.2 (c j))

def auxDef_6994 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → matrixComplexDef_8 g M (G (g + M))

def aux_decl_732 (P : AuxNs3551 g M) (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M)
    (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) : Prop :=
  auxDef_13019 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) ∧ (prodDef_72 M σ₀).1 ≠ 0 ∧
    sumDef_171 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
      (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def auxDef_2144 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ submoduleFinsetDef_6 g M ∧ cardDef_86 g M ∧
  finsetSumDef_150 g M ∧ intermediateFieldLinIndepComplexDef g M ∧ matrixIdealComplexDef g M ∧
    ∀ P : AuxNs3551 g M, ∃ σ₀ n₂, aux_decl_732 P σ₀ n₂

def auxDef_14057 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → auxDef_2144 g M

def auxDef_11311 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (AuxNs1828.mk K τ y h).AuxStruct302 s w

def aux_sym_2772 (T : AuxNs4691 g M) : (T.cone.θ ⊕ T.cone.η) ⊕ aux_sym_10374 g M → auxDef_9557 g :=
  Sum.elim (fun l => localizationRingHomDef_4 g (T.ρ (X l))) (algHomDef_256 M)

def aux_sym_10183 (g M : ℕ) :
    Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ⊕ aux_sym_10374 g M → auxDef_9557 g :=
  Sum.elim (fun o => algHomComplexDef_19 g (o.elim (algebraMap ℂ _ (auxDef_11426 M))
    (Sum.elim (aux_sym_3115 M) (Sum.elim (auxDef_10476 M) (matrixDetDef_33 M))))) (algHomDef_256 M)

structure AuxNs2734 (P : AuxNs3551 g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : auxDef_11311 s (Sum.elim (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) (aux_sym_10183 g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧ AuxNs4315 s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.AuxNs73 ℤ) ∈ P.aux_decl_323
  aux_sym_4531 : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E)

structure AuxNs2363 (T : AuxNs4691 g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : auxDef_11311 s (aux_sym_2772 T)
  weight : ∀ y, T.cone.wt y ≤ s
  aux_sym_9480 : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  aux_sym_4531 : (∀ f, aux_sym_388 s (T.cone.W f)) ∧ (∀ E, aux_sym_388 s (T.D E)) ∧ (∀ k, aux_sym_388 s (T.ch k)) ∧ aux_sym_388 s T.root
  aux_sym_10633 : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ aux_sym_388 s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.aux_sym_257 d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ AuxNs4315 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ aux_sym_388 s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def auxDef_3832 : Prop := AuxNs6858 G ∧ AuxNs403 G ∧ AuxNs934 G

def auxDef_42 : Prop := ∀ g M s, auxDef_2144 g M → g + M ≤ s → matrixComplexDef_8 g M s → auxDef_11311 (G s) (aux_sym_10183 g M)

def subfieldDef_6 : Prop := ∀ g M, auxDef_2144 g M → ∀ x ∈ subfieldDef_2 g M,
  localizationRingHomDef_4 g x ∈ Subfield.closure (Set.range fun o => aux_sym_10183 g M (.inl o))

def AuxNs426 : Prop := ∀ g M s, auxDef_2144 g M → g + M ≤ s → auxDef_11311 s (aux_sym_10183 g M) →
  ∃ P : AuxNs3551 g M, AuxNs2734 P (G s)

def Pair : Prop := ∀ g M s (P : AuxNs3551 g M), auxDef_2144 g M → AuxNs2734 P s →
  ∃ σ₀ n₂, aux_decl_732 P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def AuxNs1734 : Prop := ∀ g M s (P : AuxNs3551 g M), auxDef_2144 g M → AuxNs2734 P s →
  ∃ T : AuxNs4691 g M, AuxNs2363 T (G s)

def idealLocalizationRingHomDef : Prop := ∀ (E : AuxNs1828) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.AuxStruct302 s w → E.AuxStruct302 s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := subringDef_8 N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (subringDef_8 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (subringDef_8 N w) B'] (q m : ℕ), G s ≤ m →
    AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef 𝔞 (ν →₀ B')) (AuxNs41.mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B')) q m

def AuxNs409 : Prop := ∀ g M s (T : AuxNs4691 g M), auxDef_2144 g M → AuxNs2363 T s →
  ∃ (N : ℕ) (F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.aux_sym_8494 ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.aux_sym_4039 ≤ G s ∧ card F.fld_219 ≤ s ∧ (∀ a, ∃ c, F.coord a = algHomDef_256 M c) ∧
    Nonempty (T.aux_decl_738 N F)

def auxDef_208 : Prop := ∀ g M s (T : AuxNs4691 g M), auxDef_2144 g M → AuxNs2363 T s →
  ∃ b ≤ G s, T.cone.wittMvpolyPrimeDef_17 g (g * auxDef_4242 g - 2) b fun _ => G s

def auxDef_134 : Prop := ∀ g M s (T : AuxNs4691 g M) (e b p₀ : ℕ), AuxNs2363 T s → s ≤ p₀ →
  T.cone.wittMvpolyPrimeDef_17 g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.AuxNs431 g M ∧ 𝒞.AuxNs597 (2 ^ (s + auxDef_4242 g)) ∧ 𝒞.wittMvpolyPrimeDef_17 g e b fun _ => p₀

def auxDef_14026 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.AuxNs431 g M ∧ 𝒞.AuxNs597 (G (g + M)) ∧
    𝒞.wittMvpolyPrimeDef_17 g (g * auxDef_4242 g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def auxDef_4399 : Prop := ∀ G G', Lift G G' → auxDef_42 G'
def AuxNs2311 : Prop := subfieldDef_6 → ∀ G G', Lift G G' → auxDef_3832 G → AuxNs426 G'
def auxDef_3377 : Prop := ∀ G G', Lift G G' → auxDef_3832 G → Pair G'
def auxDef_12898 : Prop := ∀ G G', Lift G G' → auxDef_3832 G → Pair G → AuxNs1734 G'
def auxDef_4416 : Prop := ∀ G G', AuxNs156 1 G G' → auxDef_3832 G → idealLocalizationRingHomDef G'
def auxDef_3998 : Prop := ∀ G G', Lift G G' → auxDef_3832 G → idealLocalizationRingHomDef G → AuxNs409 G'
def auxDef_2929 : Prop := ∀ G G', Lift G G' → auxDef_3832 G → AuxNs409 G → auxDef_208 G'
def auxDef_4849 : Prop := auxDef_134 → ∀ M₁ M₂ G G', Lift G G' → auxDef_14057 M₁ → auxDef_6994 M₂ G → auxDef_42 G →
  AuxNs426 G → AuxNs1734 G → auxDef_208 G → auxDef_14026 G' fun g => M₁ g * M₂ g

def finsetSumDef_94 (R : ℕ → ℕ) : ℕ → ℕ := aux_sym_1727^[3] fun b => auxDef_11990 b + ∑ j ∈ Finset.range (b + 1), R j

def computableDef_60 : Prop := ∀ M₁ M₂ R, auxDef_14057 M₁ → auxDef_6994 M₂ R →
  auxDef_7674 (fun g => M₁ g * M₂ g) (fun g M => finsetSumDef_94 R (g + M)) (fun g M => finsetSumDef_94 R (g + M))
    (fun g M _ => 2 * finsetSumDef_94 R (g + M)) ∧ (Computable R → Computable (finsetSumDef_94 R))

end aux_sym_5167.aux_sym_6953.AuxNs5683
