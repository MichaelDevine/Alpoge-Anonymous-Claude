import Proofs.NumberField.NumberFieldFinrankComputable

namespace AuxNs4304

open Matrix SchemeGaloisNs NumberField CategoryTheory AlgebraicGeometry

abbrev AuxNs1836 : Type := ∀ N : ℕ+, ZMod N

abbrev AuxNs257 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure AuxNs1974 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def AuxNs1000 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : matrixSubringComapDef j →+ ℤ, ∃ b : matrixSubringComapDef j, ∀ a : matrixSubringComapDef j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def AuxNs246 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def AuxNs2408 (r r' : Matrix κ κ AuxNs1836) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def AuxNs3118 (r : Matrix κ κ AuxNs1836) (c : AuxNs1836) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def AuxNs1366 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ AuxNs3118 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → AuxNs3118 (ρ s) (χ s) E E

end

def AuxNs947 {K : AuxStruct297} (χ : AuxNs181 K →* AuxNs1836) : Prop :=
  ∀ (s : AuxNs181 K) (N : ℕ+) (ζ : aux_sym_4014), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure AuxNs4899 {K : AuxStruct297} (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (g : ℕ) where
  aux_sym_7565 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, aux_sym_7565)
  exp : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))
  period : Matrix (Fin g) (AuxNs257 g) ℂ
  complex : Matrix (AuxNs257 g) (AuxNs257 g) ℝ
  torsion : (AuxNs257 g → ℚ) →+ AuxStruct92 A
  law : AuxNs181 K →* Matrix (AuxNs257 g) (AuxNs257 g) AuxNs1836
  dim_eq : dim A = g
  exp_fld_19 : RingHomComplexDerivStruct parameter exp
  fld_501 : AuxNs5872 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : AuxNs257 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, aux_sym_3628.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  fld_491 : ∀ (s : AuxNs181 K) (N : ℕ+) (m m' : AuxNs257 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def numberFieldRingHomComplexDef_13 : Prop := ∀ (K : AuxStruct297) [NumberField K], (∃ χ : AuxNs181 K →* AuxNs1836, AuxNs947 χ) ∧
  ∀ (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ), Nonempty (AuxNs4899 A e (dim A)) ∧ ∀ g (F : AuxNs4899 A e g) (N : ℕ+),
    ∃ Z : Finset aux_sym_4014, ∀ s : AuxNs181 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def AuxNs128 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A B : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (g : ℕ) (F : AuxNs4899 A e g)
  (F' : AuxNs4899 B e g) (a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ), AuxNs246 F.complex F'.complex a →
    (∀ s, ∃ a', AuxNs246 F.complex F'.complex a' ∧ AuxNs2408 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, AuxNs2408 (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : AuxStruct92 A →+ AuxStruct92 B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def numberFieldRingHomComplexDef_14 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (g : ℕ) (F : AuxNs4899 A e g) χ,
  AuxNs947 χ → ∀ E k, AuxNs1974 F.complex E k → AuxNs1366 F.complex F.law χ E

def matrixTraceComputableDef : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (matrixSubringComapDef j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → AuxNs1000 j t.factorial → (∀ s, AuxNs1974 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : matrixSubringComapDef j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → matrixSubringComapDef j),
    AuxNs1974 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def matrixComputableCardDef : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ AuxNs1836) (χ : G →* AuxNs1836) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → AuxNs1000 j t.factorial → AuxNs1974 j E t.factorial → AuxNs1366 j ρ χ E →
  (∀ s a, AuxNs246 j j a → ∃ a', AuxNs246 j j a' ∧ AuxNs2408 (ρ s) (ρ s) a a') →
  ∃ E', AuxNs1974 j E' (H t).factorial ∧ ∀ s, AuxNs3118 (ρ s) (χ s) E' E'

def numberFieldFinrankComputableDef_6 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : AuxStruct297) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (AuxNs181 K →* G), S.card ≤ B n ∧ ∀ ρ : AuxNs181 K →* G,
    (∃ Z : Finset aux_sym_4014, ∀ s : AuxNs181 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w) (s : AuxNs181 K), n < E.p → ringHomPrimeNormDef_7 E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end AuxNs4304
