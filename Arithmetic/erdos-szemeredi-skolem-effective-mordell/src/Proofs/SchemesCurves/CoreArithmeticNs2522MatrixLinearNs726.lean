import Proofs.CoreArithmetic.CoreArithmeticNs2522Isomorphic

namespace CoreArithmeticNs2522

open Matrix SchemesCurvesGaloisNs4 NumberField CategoryTheory AlgebraicGeometry

abbrev MatrixLinearNs726 : Type := ∀ N : ℕ+, ZMod N

abbrev ConvexMeasureNs60 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure MatrixLinearNs780 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def CoreArithmeticNs522 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : matrixMatrixDef_220 j →+ ℤ, ∃ b : matrixMatrixDef_220 j, ∀ a : matrixMatrixDef_220 j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def CombinatoricsGraphNs14 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def MatrixLinearNs944 (r r' : Matrix κ κ MatrixLinearNs726) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def MatrixLinearNs1224 (r : Matrix κ κ MatrixLinearNs726) (c : MatrixLinearNs726) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def MatrixLinearNs512 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ MatrixLinearNs1224 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → MatrixLinearNs1224 (ρ s) (χ s) E E

end

def MatrixLinearNs316 {K : AlgClosureLoc10} (χ : CoreArithmeticNs92 K →* MatrixLinearNs726) : Prop :=
  ∀ (s : CoreArithmeticNs92 K) (N : ℕ+) (ζ : AlgebraicNumbers), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure SchemesCurvesNs684 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) where
  artin_galois_eq_lem_7100 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, artin_galois_eq_lem_7100)
  exp : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))
  period : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ
  complex : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ
  torsion : (ConvexMeasureNs60 g → ℚ) →+ CoreArithmeticNs1034 A
  law : CoreArithmeticNs92 K →* Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) MatrixLinearNs726
  dim_eq : dim A = g
  val_fld_6328 : SchemesCurvesStruct78 parameter exp
  val_fld_1082 : MatrixLinearNs2484 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : ConvexMeasureNs60 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, ArtinGaloisNs1088.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  prop_fld_370 : ∀ (s : CoreArithmeticNs92 K) (N : ℕ+) (m m' : ConvexMeasureNs60 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def IsSchemesCurvesExistsPred94 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K], (∃ χ : CoreArithmeticNs92 K →* MatrixLinearNs726, MatrixLinearNs316 χ) ∧
  ∀ (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ), Nonempty (SchemesCurvesNs684 A e (dim A)) ∧ ∀ g (F : SchemesCurvesNs684 A e g) (N : ℕ+),
    ∃ Z : Finset AlgebraicNumbers, ∀ s : CoreArithmeticNs92 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def SchemesCurvesNs18 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A B : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : SchemesCurvesNs684 A e g)
  (F' : SchemesCurvesNs684 B e g) (a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ), CombinatoricsGraphNs14 F.complex F'.complex a →
    (∀ s, ∃ a', CombinatoricsGraphNs14 F.complex F'.complex a' ∧ MatrixLinearNs944 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def IsSchemesCurvesEqPred280 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : SchemesCurvesNs684 A e g) χ,
  MatrixLinearNs316 χ → ∀ E k, MatrixLinearNs780 F.complex E k → MatrixLinearNs512 F.complex F.law χ E

def IsMatrixComputableCardExistsPred4 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (matrixMatrixDef_220 j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → CoreArithmeticNs522 j t.factorial → (∀ s, MatrixLinearNs780 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : matrixMatrixDef_220 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → matrixMatrixDef_220 j),
    MatrixLinearNs780 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def IsMatrixComputableCardExistsPred : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → CoreArithmeticNs522 j t.factorial → MatrixLinearNs780 j E t.factorial → MatrixLinearNs512 j ρ χ E →
  (∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧ MatrixLinearNs944 (ρ s) (ρ s) a a') →
  ∃ E', MatrixLinearNs780 j E' (H t).factorial ∧ ∀ s, MatrixLinearNs1224 (ρ s) (χ s) E' E'

def IsDiscrFinrankComputableExistsPred14 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : AlgClosureLoc10) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (CoreArithmeticNs92 K →* G), S.card ≤ B n ∧ ∀ ρ : CoreArithmeticNs92 K →* G,
    (∃ Z : Finset AlgebraicNumbers, ∀ s : CoreArithmeticNs92 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (s : CoreArithmeticNs92 K), n < E.p → IsNormAbsPrimeLePred E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end CoreArithmeticNs2522
