import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace68
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace70

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def aux_sym_354 (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure SubalgebraStruct2 (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  fld_1644 : IsDedekindDomain A
  fraction : IsFractionRing A K

def AuxNs295 (A B : Subalgebra k K) : Prop := SubalgebraStruct2 A ∧ SubalgebraStruct2 B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def aux_decl_65 (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def aux_sym_5593 (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (aux_decl_65 k Q 1) (aux_decl_65 k Q τ))

def auxDef_4888 (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def submodule_aux (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def auxDef_12956 (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def AuxNs1177 (t s : K) : Prop := ∀ f ∈ aux_sym_354 k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def auxDef_1330 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], auxDef_145 k K → P k K

def AuxNs2341 : Prop := auxDef_1330 fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, auxDef_12956 k t) ∧ ∀ t : K, auxDef_12956 k t → Function.Bijective fun s : K => s • D k K t

def subringDef_28 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def AuxNs5072 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def finrankLinearMapDef_2 : Prop := auxDef_1330 fun k K _ _ _ => ∀ t : K, Transcendental k t → AuxNs295 (aux_sym_354 k t) (aux_sym_354 k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((aux_sym_354 k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ aux_sym_354 k t ⊔ aux_sym_354 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ aux_sym_354 k t) ∧
  (∀ m f, f ∈ aux_sym_1962 k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (aux_sym_354 k t).toSubmodule ((aux_sym_354 k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def AuxNs2209 : Prop := auxDef_1330 fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ aux_decl_65 k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (aux_decl_65 k W 1) (aux_decl_65 k W τ)))

def AuxNs348 : Prop := auxDef_1330 fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, AuxNs295 A B → AuxNs295 A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def auxDef_65 : Prop := auxDef_1330 fun k K _ _ _ => auxDef_3164 k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (aux_sym_1962 k t m) + finrank k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def aux_sym_5890 : Prop := auxDef_1330 fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), auxDef_12956 k t →
  (∀ s, s ∈ N ↔ AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)))

def AuxNs321 : Prop := auxDef_1330 fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), auxDef_12956 k t → Over k W →
  t ∈ W → ∃ x ∈ aux_sym_354 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ aux_sym_354 k t, u * b ∈ Algebra.adjoin k {t, x}

def polyFinrankDef : Prop := auxDef_1330 fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), auxDef_12956 k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ submoduleDef_49 k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def AuxNs1765 : Prop := auxDef_1330 fun k K _ _ _ => ∀ t s : K, auxDef_12956 k t →
  (AuxNs1177 k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ submoduleDef_49 k (W : Set K))

def finrankSubalgebraDef : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, auxDef_11259 k K g ↔ auxDef_3164 k K ∧ finrank k (aux_decl_512 k K) = g) ∧ (auxDef_3164 k K →
    FiniteDimensional k (aux_decl_512 k K) ∧ ∀ A B : Subalgebra k K, AuxNs295 A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (aux_decl_512 k K))

def ringHomAlgHomSubalgebraDef_4 : Prop := auxDef_1330 fun k K _ _ _ => ∀ A : Subalgebra k K, SubalgebraStruct2 A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def AuxNs360 : Prop := auxDef_1330 fun k K _ _ _ => auxDef_3164 k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def algHomDef_160 (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    auxDef_3164 k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def finrankAlgHomDef_4 : Prop := algHomDef_160 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  auxDef_3164 k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def auxDef_4658 : Prop := algHomDef_160 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, auxDef_11259 k K g → auxDef_11259 k' K' g

def AuxNs3093 : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def auxDef_2803 : Prop := auxDef_1330 fun k K _ _ _ => auxDef_3164 k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def AuxNs290 : Prop := auxDef_1330 fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), auxDef_4888 k τ S →
  FiniteDimensional k (submodule_aux k τ m) ∧ finrank k (submodule_aux k τ m) ≤ c + m * ∑ Q ∈ S, aux_sym_5593 k Q (τ Q)

def finrankSumDef_4 : Prop := auxDef_1330 fun k K _ _ _ => auxDef_3164 k K → ∀ (τ : ValuationSubring K → K) S,
  auxDef_4888 k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, aux_sym_5593 k Q (τ Q) ∧ ∀ m, aux_sym_1962 k y m = submodule_aux k τ (e * m)

def auxDef_5750 : Prop := auxDef_1330 fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (aux_sym_1962 k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ aux_sym_1962 k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def laurentAlgHomDef_13 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ aux_sym_7738 k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ aux_sym_7738 k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def auxDef_682 : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def auxDef_181 : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (auxDef_11259 k K' g → auxDef_11259 k K g) ∧
    (∀ w : AbsoluteValue k ℝ, finrankRingHomAlgHomDef K' g w → finrankRingHomAlgHomDef K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, regularOff_2 (j.comp (e : K →ₐ[k] K')) = regularOff_2 j

def AuxNs1560 : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → auxDef_11259 F K g →
  finrankRingHomAlgHomDef K g w.1 → ∃ (aux_sym_1352 aux_sym_1288 : Type) (_ : Field aux_sym_1352) (_ : Field aux_sym_1288) (_ : Algebra aux_sym_1352 aux_sym_1288) (_ : IsAlgClosed aux_sym_1352)
    (W : ValuationSubring L) (ρ : W →+* aux_sym_1288) (τ : W.comap (algebraMap k L) →+* aux_sym_1352) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap aux_sym_1352 aux_sym_1288 (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ auxDef_11259 aux_sym_1352 aux_sym_1288 g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental aux_sym_1352 (ρ x) ∧ finrank aux_sym_1352⟮ρ x⟯ aux_sym_1288 = finrank k⟮x.1⟯ L ∧
    adjoin aux_sym_1352 (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end aux_sym_5167.AuxNs2369
