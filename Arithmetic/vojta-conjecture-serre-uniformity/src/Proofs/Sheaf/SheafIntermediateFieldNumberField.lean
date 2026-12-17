module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial AuxNs4306

def intermediateFieldNumberFieldDef_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def intermediateFieldNumberFieldDef_8 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) = ⊤

def auxDef_12092 : Prop :=
  ∀ (k : Type) [Field k] (V : AuxNs4306 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def numberFieldDerivationDef : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def numberFieldDerivationLinearMapDef : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, derivationKaehlerMatrixDef aux_sym_1508 E ∧ Function.Injective E

def intermediateFieldNumberFieldSubalgebraDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.aux_sym_3969 θ i / V.aux_sym_3969 θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def auxDef_9275 : Prop :=
  ∀ (k : Type) [Field k] (V : AuxNs4306 k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.aux_sym_7565 b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      AuxNs1037 x y

def sheafNumberFieldDef_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (d : V.AuxNs484 D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.aux_sym_163.aux_sym_7565 j)),
    ∃ x ∈ (V.aux_sym_7565 ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.aux_sym_163.AuxNs2595 j q y ↔ AuxNs1037 x y

def auxDef_5533 : Prop := intermediateFieldNumberFieldSubalgebraDef → auxDef_9275 → sheafNumberFieldDef_3

def auxDef_5427 : Prop :=
  ∀ (k : Type) [Field k] (V : AuxNs4306 k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def kaehlerLinIndepAlgHomDef : Prop :=
  ∀ (k : Type) [Field k] (V : AuxNs4306 k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def numberFieldKaehlerAlgHomDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    idealLocalRingDef (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def kaehlerAlgHomSumDef : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def numberFieldKaehlerAlgHomDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    idealLocalRingDef (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.sumDef_84 x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def auxDef_4266 : Prop :=
  kaehlerLinIndepAlgHomDef → numberFieldKaehlerAlgHomDef_2 → kaehlerAlgHomSumDef → numberFieldKaehlerAlgHomDef

def sheafNumberFieldKaehlerDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData), AuxNs4531 D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.sheafIdealAlgHomDef D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.aux_sym_7565 b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, AuxNs1037 x (c τ)) ∧ (∀ τ i, V.sheafLocalRingAlgHomDef D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def auxDef_7300 : Prop := numberFieldKaehlerAlgHomDef → sheafNumberFieldKaehlerDef_2

def sheafNumberFieldLinearMapDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData), AuxNs4531 D → ∀ (d : V.AuxNs484 D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), derivationKaehlerMatrixDef d.aux_sym_1508 E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.sheafIdealAlgHomDef D a ω →
    d.aux_sym_163.prodDef_20 1 a (E ω)

def auxDef_2489 : Prop :=
  sheafNumberFieldDef_3 → auxDef_5427 → sheafNumberFieldKaehlerDef_2 → sheafNumberFieldLinearMapDef

def sheafNumberFieldMvpolyDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.mvpolyDef_336 D G ∧
      ∀ b, x ∈ (V.aux_sym_7565 b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def sheafIntermediateFieldNumberFieldDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.mvpolyDef_336 D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.sheafMvpolyLocalRingDef θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (numberFieldAlgHomDef_18 V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def sheafNumberFieldMvpolyDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.sheafMvpolyLocalRingDef θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.sheafMvpolyLocalRingDef θ D G → G ∈ Ideal.span (Set.range g)

def sheafNumberFieldDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData), AuxNs4531 D → Nonempty (V.AuxNs484 D)

def auxDef_14059 : Prop :=
  intermediateFieldNumberFieldDef_3 → intermediateFieldNumberFieldDef_8 → auxDef_12092 → numberFieldDerivationDef →
    sheafNumberFieldMvpolyDef → sheafIntermediateFieldNumberFieldDef → sheafNumberFieldMvpolyDef_2 → sheafNumberFieldDef

def sheafNumberFieldMvpolyDef_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (d : V.AuxNs484 D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.mvpolyDef_336 D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ≤
        V.finrankSumDef D y + C

def auxDef_3086 : Prop := sheafIntermediateFieldNumberFieldDef → sheafNumberFieldMvpolyDef_3

def sheafNumberFieldMvpolyDef_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → algHomDef_65 P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.mvpolyDef_336 D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def auxDef_10188 : Prop := sheafNumberFieldMvpolyDef → sheafNumberFieldMvpolyDef_5

def auxDef_2428 : Prop :=
  ∃ V : AuxNs4306 ℚ, V.dim = 1 ∧ Nonempty (V.AuxStruct13 ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.sheafIdealAlgHomDef ⊤ 2 ω

def numberFieldDef_150 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (numberFieldAlgHomDef_18 M θ y) ≤ Height.logHeight y + C * finrank k F

def numberFieldSubalgebraDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, AuxNs1037 x a

def numberFieldAlgHomSubalgebraDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F),
    (∀ a ∈ A, AuxNs1037 P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def sheafNumberFieldFinrankDef : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData), AuxNs4531 D → ∀ (d : V.AuxNs484 D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.sheafIdealAlgHomDef D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), algHomDef_65 P V.coord y → algHomDef_65 P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) / finrank k F) + C

def auxDef_11503 : Prop :=
  auxDef_12092 → numberFieldDerivationLinearMapDef → sheafNumberFieldLinearMapDef → numberFieldSubalgebraDef →
    numberFieldAlgHomSubalgebraDef → aux_sym_4157.auxDef_11775 → sheafNumberFieldFinrankDef

end aux_sym_5167.V.aux_sym_956
