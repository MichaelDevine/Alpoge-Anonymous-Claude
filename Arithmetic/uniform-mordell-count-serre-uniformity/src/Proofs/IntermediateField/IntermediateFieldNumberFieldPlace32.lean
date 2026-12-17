import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace36

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def AuxStruct170 (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure aux_decl_856 (𝒜 : Set (Subalgebra R K × K)) : Prop where
  aux_sym_7565 : ∀ c ∈ 𝒜, AuxStruct170 c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def AuxNs4911 (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def aux_decl_540 (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure AuxNs400 : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [aux_sym_9646 : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [h_step_36180 : Algebra O K]
  [aux_sym_8097 : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [h_step_55142 : PerfectField F]
  [h_step_4349 : PerfectField (ResidueField O)]
  function : auxDef_3164 F K
  aux_sym_10633 : Set (Subalgebra O K × K)
  atlas : aux_decl_856 aux_sym_10633

attribute [instance] AuxNs400.ring AuxNs400.domain AuxNs400.discrete AuxNs400.small AuxNs400.aux_sym_9646 AuxNs400.algebra₁ AuxNs400.algebra₂
  AuxNs400.h_step_36180 AuxNs400.aux_sym_8097 AuxNs400.fraction AuxNs400.h_step_55142 AuxNs400.h_step_4349

abbrev AuxNs400.auxDef_206 (M : AuxNs400) : Type := ResidueField M.O

structure aux_sym_2892 (M : AuxNs400) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.auxDef_206 L]
  ρ : V →+* L
  aux_sym_1139 : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.auxDef_206 L (residue M.O a)
  aux_sym_7162 : ∃ c ∈ M.aux_sym_10633, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.auxDef_206 (ρ z)

attribute [instance] aux_sym_2892.field aux_sym_2892.algebra

structure aux_decl_578 {M : AuxNs400} (Γ : aux_sym_2892 M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.auxDef_206 Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  aux_sym_2694 : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  aux_sym_7565 : ∃ c ∈ M.aux_sym_10633, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def auxDef_2247 {M : AuxNs400} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure AuxNs157 {M : AuxNs400} (Γ : aux_sym_2892 M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.auxDef_206 Q → aux_decl_578 Γ Q (A Q) ∧ aux_decl_540 ψ (A Q) (t Q).1
  divisor : auxDef_4888 M.auxDef_206 (fun Q => Γ.ρ (t Q)) S

def subalgebraDef_19 : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), AuxStruct170 B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def polyIdealRingHomDef : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    SubalgebraStruct2 χ.range ∧ auxDef_12956 k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def AuxNs3541 : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def algHomDef : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def localRingDef_7 (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def aux_sym_388 : Prop := localRingDef_7 fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def AuxNs6470 : Prop := localRingDef_7 fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def auxDef_5462 : Prop := localRingDef_7 fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def ringHomDef_60 : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def auxDef_7732 : Prop := ∀ M : AuxNs400, ∀ c ∈ M.aux_sym_10633, SubalgebraStruct2 (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  auxDef_12956 M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def AuxNs6899 : Prop := ∀ M : AuxNs400, Nonempty (aux_sym_2892 M)

def AuxNs4317 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M), IsDiscreteValuationRing Γ.V ∧ auxDef_145 M.auxDef_206 Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.aux_sym_10633, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.auxDef_206 (Γ.ρ z)

def subalgebraDef_24 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M), ∀ c ∈ M.aux_sym_10633, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.auxDef_206 Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ SubalgebraStruct2 B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def auxDef_13295 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (Q : ValuationSubring Γ.L), Over M.auxDef_206 Q → ∃ A, aux_decl_578 Γ Q A

def auxDef_2983 : Prop := ∀ (M : AuxNs400) (Γ Γ' : aux_sym_2892 M) Q Q' A A', aux_decl_578 Γ Q A → aux_decl_578 Γ' Q' A' →
  (∀ W, AuxNs4911 W (A : Set M.K) → AuxNs4911 W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def AuxNs401 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) Q A (ψ : M.K), aux_decl_578 Γ Q A → Transcendental M.F ψ →
  (∃ t, aux_decl_540 ψ A t) ∧ ∀ t, aux_decl_540 ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ aux_sym_1962 M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → AuxNs4911 W (A : Set M.K)

def subalgebraDef_30 (P : ∀ (M : AuxNs400) (ι : Type) [Fintype ι] (Γ : ι → aux_sym_2892 M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : AuxNs400) (ι : Type) [Fintype ι] (Γ : ι → aux_sym_2892 M) Q A ψ,
  (∀ i, aux_decl_578 (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def AuxNs394 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) Q A (ψ : M.K), aux_decl_578 Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ aux_sym_354 M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, auxDef_2247 ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ aux_sym_354 M.F ψ⁻¹, auxDef_2247 ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def AuxNs3089 : Prop := ∀ (M : AuxNs400) (Γ Γ' : aux_sym_2892 M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : aux_sym_354 M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), aux_decl_578 Γ Q A → aux_decl_578 Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, auxDef_2247 ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', auxDef_2247 ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def auxDef_4938 : Prop := subalgebraDef_30 fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ aux_sym_354 M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, auxDef_2247 ψ (A i) (b - a i - a')

def AuxNs273 : Prop := subalgebraDef_30 fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, aux_decl_540 ψ (A i) (t i).1) →
  ∑ i, aux_sym_5593 M.auxDef_206 (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def AuxNs460 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def AuxNs82 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.auxDef_206 Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.auxDef_206 E' = finrank M.F E

def auxDef_526 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (ψ : M.K), Transcendental M.F ψ → Nonempty (AuxNs157 Γ ψ)

def finrankSumDef_6 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (ψ : M.K) (Z : AuxNs157 Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ aux_sym_1962 M.F ψ m → Γ.ρ f ∈ submodule_aux M.auxDef_206 (fun Q => Γ.ρ (Z.t Q)) m

def auxDef_3855 : Prop := ∀ (M : AuxNs400) (Γ Γ' : aux_sym_2892 M), Γ.V = Γ'.V

def AuxNs354 : Prop := localRingDef_7 fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def polyRingHomAlgHomDef_9 : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → aux_decl_856 𝒜 → aux_decl_856 ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def AuxNs6623 : Prop := ∀ (M : AuxNs400) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : AuxNs400)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.aux_sym_10633,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.aux_sym_10633

def polyRingHomAlgHomDef : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def auxDef_975 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M), auxDef_3164 M.auxDef_206 Γ.L

def auxDef_10453 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (z : Γ.V), ∀ c ∈ M.aux_sym_10633, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.auxDef_206 Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.auxDef_206 Γ.L (Γ.ρ f) = Γ.ρ f' • D M.auxDef_206 Γ.L (Γ.ρ z)

def auxDef_6582 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ aux_decl_512 M.F M.K → Γ.ρ s • D M.auxDef_206 Γ.L (Γ.ρ z) ∈ aux_decl_512 M.auxDef_206 Γ.L

def auxDef_12644 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) g g', auxDef_11259 M.F M.K g → auxDef_11259 M.auxDef_206 Γ.L g' → g ≤ g'

def AuxNs5301 : Prop := ∀ (M : AuxNs400) (Γ : aux_sym_2892 M) g, auxDef_11259 M.F M.K g → auxDef_11259 M.auxDef_206 Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.auxDef_206 (Γ.ρ φ) ∧ finrank M.auxDef_206⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def numberFieldPlaceDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def aux_decl_898 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (aux_decl_856 𝒜 → auxDef_11259 F K g → finrankRingHomAlgHomDef K g w.1)

def AuxNs4728 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → auxDef_11259 F K g →
  finrankRingHomAlgHomDef K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (aux_sym_354 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end aux_sym_5167.AuxNs2369
