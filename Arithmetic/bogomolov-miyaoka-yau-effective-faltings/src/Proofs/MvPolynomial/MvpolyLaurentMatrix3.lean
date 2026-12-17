import Proofs.MvPolynomial.MvpolyLaurentRingHom2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def aux_sym_5701 (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def mvpolyDef_251 (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def mvpolyLaurentCoeffDef (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := mvpolyDef_251 a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure AuxStruct209.aux_decl_562 (C : AuxStruct209 R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.aux_sym_7455, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), AuxNs2916 (j + 1) (C.f (j + 1)) ∧ ∃ F, auxDef_10224 j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, AuxNs2916 (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, auxDef_10224 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def AuxStruct209.aux_sym_5108 (C : AuxStruct209 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def AuxStruct209.mvpolyLaurentCoeffDef_3 (C : AuxStruct209 R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), mvpolyLaurentCoeffDef (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    mvpolyLaurentCoeffDef (4 * g + 2) (4 * g + 3) (C.aux_sym_262 fun h => b h) (C.aux_sym_262 fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ mvpolyLaurentCoeffDef (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.aux_sym_262 fun h => b h, C.aux_sym_262 fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def mvpolyOptionAevalDef_18 : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, aux_sym_388 (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), aux_sym_388 s P → ∃ P₀ : MvPolynomial σ ℤ, aux_sym_388 (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def auxDef_12900 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → aux_sym_5701 ν s (single n a)) ∧
  (∀ s y, aux_sym_5701 ν s y → (∀ s' ≥ s, aux_sym_5701 ν s' y) ∧ aux_sym_5701 ν s (-y) ∧ aux_sym_5701 ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → aux_sym_5701 ν (2 * s) (a • y)) ∧ (∀ z, aux_sym_5701 ν s z → aux_sym_5701 ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, aux_sym_5701 ν s (y i)) →
    aux_sym_5701 ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), aux_sym_5701 ν s y → aux_sym_5701 ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    aux_sym_5701 ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def auxDef_6098 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → AuxNs2916 a y →
  AuxNs2916 b z → (∃! F, mvpolyLaurentCoeffDef a b y z F) ∧ ∀ F, mvpolyLaurentCoeffDef a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), AuxNs2916 a y' → AuxNs2916 b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        mvpolyLaurentCoeffDef a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → AuxNs2916 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → aux_sym_5701 ν s y → aux_sym_5701 ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def mvpolyLaurentCoeffDef_2 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → AuxNs2916 a y → mvpolyDef_251 a b F → (∃! z, AuxNs2916 b z ∧ auxDef_10224 a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), AuxNs2916 b z → auxDef_10224 a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → aux_sym_5701 ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → aux_sym_5701 ν (ex^[3] s) z

def AuxNs1840 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → auxDef_2399 g S →
  small g * t = 1 → ∃ C : AuxStruct209 R g, C.aux_sym_7455 = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).aux_decl_562 ∧
      ∀ C' : AuxStruct209 R' g, IsDomain R' → C'.AuxNs91 → C'.AuxNs285 → C'.aux_sym_7455 = S → (∀ p ∈ aux_sym_8337 g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) (C.f j)

def AuxNs282 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def AuxNs6786 : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : AuxStruct209 L g), 0 < g → C.aux_decl_562 →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.aux_sym_5108 i j).order ≤ ex (ex (4 * g))

def AuxNs310 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g), 0 < g → auxDef_2399 g C.aux_sym_7455 → C.aux_decl_562 →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.aux_sym_7455 → i ∉ C.aux_sym_7455 → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.aux_sym_5108 i j = 0) → C.AuxNs91

def mvpolyRingHomFinsetDef_10 : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → auxDef_2399 g S →
  Set.range co = aux_sym_8337 g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : AuxStruct209 R g), small g * t = 1 ∧ C.AuxNs91 ∧ C.aux_sym_7455 = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.aux_sym_313 co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : AuxStruct209 L g), (small g : L) ≠ 0 → D.AuxNs91 → D.AuxNs285 → D.aux_sym_7455 = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.aux_sym_313 co p)) ≤ 2) → ∀ j, aux_sym_5701 ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def laurentAlgHomDef_14 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → auxDef_8378 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    aux_sym_5701 ν s y → aux_sym_5701 ν s z → aux_sym_5701 ν (ex^[6] s) (Φ z)

def laurentAlgHomDef_16 : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : AuxStruct209 R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.AuxNs91 → C'.AuxNs91 → C.AuxNs199 C' 1 Φ → C.laurentMatrixDetDef Φ C'.aux_sym_7455 * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, aux_sym_5701 ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.aux_sym_211 ≤ 2 ^ ex^[9 * (g + 2)] s

def auxDef_7754 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : AuxStruct209 L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.AuxNs91 → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.mvpolyLaurentCoeffDef_3 t b b' d ∧ d ≠ 0)

def aux_decl_751 (g : ℕ) : ℕ := ex^[ex^[9] g] g

def finsetDef_417 (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → auxDef_2399 g S → Function.Injective co →
    Set.range co = aux_sym_8337 g → P g S co

def mvpolyAevalDef_73 : Prop := finsetDef_417 fun g {N} S co => ∃ E : Fin (aux_decl_751 g) → MvPolynomial (Fin N) ℤ,
  (∀ i, aux_sym_388 (aux_decl_751 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : AuxStruct209 L g, C.AuxNs2025 S ∧ C.aux_sym_313 co = x

def mvpolyAevalDef_97 : Prop := finsetDef_417 fun g {N} S co => ∃ δ : Fin (aux_decl_751 g) → MvPolynomial (Fin N) ℤ,
  (∀ l, aux_sym_388 (aux_decl_751 g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : AuxStruct209 R g), IsUnit (small g : R) → D.AuxNs91 → D.AuxNs285 →
    D.aux_sym_7455 = S → D.AuxNs1743 fun l => aeval (D.aux_sym_313 co) (δ l)

def mvpolyRingHomAevalDef_9 : Prop := finsetDef_417 fun g {N} S₀ co => ∀ S, auxDef_2399 g S →
  ∃ P : Fin (aux_decl_751 g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, aux_sym_388 (aux_decl_751 g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : AuxStruct209 L g), C.AuxNs2025 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).AuxNs6072 S b D ∧ D.aux_sym_313 co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end aux_sym_5167.aux_sym_7962.AuxNs3968
