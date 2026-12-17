import Proofs.MvPolynomial.MvpolyLaurentLocalRing
import Proofs.MvPolynomial.MvpolyLaurentMatrix3
import Proofs.Galois.GaloisIntermediateFieldNumberField28

noncomputable section

open MvPolynomial NumberField IsLocalRing aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open Cone AuxNs3968

abbrev aux_sym_126.AuxNs168 {R : Type} [CommRing R] {g n : ℕ} (M : aux_sym_126 R g n) : Prop := M.AuxNs1743 fun _ : Unit => 1

def AuxNs6790 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : AuxStruct209 O g) (p : ℕ → K) (y : O⸨X⸩), D.AuxNs91 → aux_decl_954 (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → AuxNs2916 a y → aux_sym_42 p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, aux_decl_954 D p₀ ∧ algebraMap O K ∘ p₀ = p

def AuxNs403 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g) (p : ℕ → R), 0 < g → C.AuxNs91 →
  (aux_decl_954 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.aux_sym_7455, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = aux_sym_42 p (C.f a * C.f b)) ∧
  ∀ (C₀ : AuxStruct209 R g) μ Φ p', C₀.AuxNs91 → C₀.AuxNs199 C μ Φ → (∀ j ∈ C.aux_sym_7455, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, aux_sym_42 p (Φ (C₀.f l)) = aux_sym_42 p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def ringHomAlgHomDef_10 : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : aux_sym_126 R g n), 0 < g → M.AuxNs91 → M.AuxNs199 M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.AuxNs91 ∧ M.AuxNs4645 μ M' ∧ M.AuxNs199 M' μ Φ ∧ ∀ S, M.AuxNs2025 S → M'.AuxNs2025 S) ∧
  (∀ μ M' M'', M.AuxNs4645 μ M' → M.AuxNs4645 μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.AuxNs91 → M.AuxNs199 D μ Φ → D.AuxNs199 M μ⁻¹ Φ.symm ∧ (M.AuxNs168 → D.AuxNs168) ∧ (M.aux_sym_9380 → D.aux_sym_9380) ∧
    ∀ D' ν Ψ, D'.AuxNs91 → D.AuxNs199 D' ν Ψ → M.AuxNs199 D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.AuxNs4645 μ M' → D.AuxNs4645 μ D' → M.AuxNs6072 S b D → ∃ b', M'.AuxNs6072 S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.toAuxStruct209.AuxNs6072 S b C' → ∃! p, M.AuxNs6072 S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).AuxNs91 ∧ (∀ S b D, M.AuxNs6072 S b D → (M.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.AuxNs91 → M.AuxNs199 D μ Φ → ∃ Φ', (M.map ρ).AuxNs199 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def laurentAlgHomDef_9 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : aux_sym_126 K g n) (M' : ι → aux_sym_126 K g n) (D : aux_sym_126 O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.AuxNs91 → M.ringHomDef_38 M' → D.AuxNs91 →
  M.AuxNs199 (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : aux_sym_126 O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.AuxNs91 ∧
    (M' a).AuxNs4645 μ (D'.map (algebraMap O K)) ∧ D.AuxNs199 D' 1 Ψ

def mvpolyAevalDef_100 : Prop := finsetDef_417 fun g {N} S co => ∃ E : Fin (aux_decl_751 g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, aux_sym_388 (aux_decl_751 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : AuxStruct209 L g) (v : Fin (4 * g + 2) → L),
    C.AuxNs2025 S → ((∀ i, aeval (Sum.elim (C.aux_sym_313 co) v) (E i) = 0) ↔ ∃ p, aux_decl_954 C p ∧ ∀ j, p j.1 = v j)

def AuxNs228 : Prop := finsetDef_417 fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ aux_decl_751 g ∧ (∀ l j, aux_sym_388 (aux_decl_751 g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : AuxStruct209 L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.AuxNs2025 S → auxDef_8378 1 Φ →
    Φ ((C.map ρ).aux_sym_262 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def auxDef_1597 (g n : ℕ) : ℕ := ex^[3] (aux_decl_751 (g + n))

def auxDef_13279 (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → AuxNs73 n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → AuxNs73 n), 0 < g → auxDef_2399 g S → Function.Injective co →
    Set.range co = aux_sym_8337 g n → P g n S co

def mvpolyAevalDef_78 : Prop := auxDef_13279 fun g n {N} S co => ∃ E : Fin (auxDef_1597 g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, aux_sym_388 (auxDef_1597 g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : aux_sym_126 L g n, M.AuxNs2025 S ∧ M.aux_sym_201 ∘ co = x

def mvpolyAevalDef_28 : Prop := auxDef_13279 fun g n {N} S co => ∃ δ : Fin (auxDef_1597 g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, aux_sym_388 (auxDef_1597 g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : aux_sym_126 R g n), IsUnit (small g : R) → D.AuxNs91 →
    D.AuxNs285 → D.aux_sym_7455 = S → D.AuxNs1743 fun l => aeval (D.aux_sym_201 ∘ co) (δ l)

def mvpolyRingHomAevalDef_4 : Prop := auxDef_13279 fun g n {N} S₀ co => ∀ S, auxDef_2399 g S →
  ∃ P : Fin (auxDef_1597 g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, aux_sym_388 (auxDef_1597 g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : aux_sym_126 L g n), M.AuxNs2025 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).AuxNs6072 S b D ∧ D.aux_sym_201 ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def AuxNs77 : Prop := ∀ g n S₀ Q co cell, 0 < g → AuxNs566 g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : aux_sym_126 L g n, M.AuxNs2025 S₀ → (Q.aux_decl_954 (M.aux_sym_201 ∘ co) ↔ M.AuxNs168) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.aux_sym_201 (co p) ∈ S) →
      ∃ M₀ : aux_sym_126 S g n, M₀.AuxNs2025 S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.AuxNs55 (M.aux_sym_201 ∘ co) → ∃ (r : ℕ) (M' : Fin r → aux_sym_126 L g n), M.ringHomDef_38 M')) ∧
  (∀ M M' : aux_sym_126 L g n, M.AuxNs91 → M'.AuxNs91 → M.AuxNs285 → M'.AuxNs285 → M.aux_sym_7455 = M'.aux_sym_7455 →
    M.aux_sym_201 ∘ co = M'.aux_sym_201 ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : aux_sym_126 L g n) S, IsUnit (small g : O) → D.AuxNs91 → D.AuxNs285 → D.aux_sym_7455 = cell S →
    (∀ p, D.aux_sym_201 (co p) ∈ O) → ∃ D₀ : aux_sym_126 O g n, D₀.AuxNs91 ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.aux_sym_201 ∘ co) (Q.δ S l)) = 1) ↔ D₀.AuxNs168)

def auxDef_10799 : Prop := auxDef_10378 System.AuxNs263

def numberFieldDef_228 {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : aux_sym_126 F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : aux_sym_126 O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.AuxNs91 ∧ D.AuxNs168 ∧
    M.AuxNs199 (D.map O.subtype) μ Ψ

def numberFieldPlaceDef_6 : Prop := ∀ g n S₀ Q co cell, 0 < g → AuxNs566 g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : aux_sym_126 F g n) (S : Set (FinitePlace F)), M.AuxNs2025 S₀ → (∀ w ∉ S, numberFieldDef_228 M w) → Q.aux_decl_507 (M.aux_sym_201 ∘ co) S

def numberFieldPlaceLaurentDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → IsPointedCurve2 g A → Function.Injective χ → ∃ M : aux_sym_126 F g n, M.AuxNs2025 M.aux_sym_7455 ∧ M.AuxNs168 ∧
    (∀ w : FinitePlace F, MarkedReduction2 g χ w.1 → numberFieldDef_228 M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : aux_sym_126 E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.AuxNs91 →
      (M.map (algebraMap F E)).AuxNs199 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc2 g χ v ι μ

structure AuxStruct306 : Prop where
  aux_sym_8186 : AuxNs263
  aux_sym_5318 : continuousDef_12
  aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4
  cells : AuxNs204.AuxNs66
  aux_sym_554 : AuxNs3719
  norm : mvpolyOptionAevalDef_18
  aux_sym_2926 : auxDef_12900
  aux_sym_5632 : mvpolyRingHomFinsetDef_10
  root : laurentAlgHomDef_14
  point : mvpolyAevalDef_73
  discr : mvpolyAevalDef_97
  form : mvpolyRingHomAevalDef_9
  maximal : auxDef_50
  scale : AuxNs3968.auxDef_1866
  aux_sym_6812 : AuxNs354
  bounded : continuousDef_18

def aux_decl_618 : Prop := aux_decl_999 ∧ ringHomAlgHomDef_10 ∧ localRingAlgHomDef ∧ AuxNs77 ∧ auxDef_175 ∧ auxDef_10799 ∧ auxDef_10736 ∧
  auxDef_6084 ∧ auxDef_10029 ∧ auxDef_6833

end aux_sym_5167.aux_sym_7962.AuxNs3697
