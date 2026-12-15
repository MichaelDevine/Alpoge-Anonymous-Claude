import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart24
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1416

namespace CoreArithmeticNs2522.CoreArithmeticNs120

open SchemesCurvesGaloisNs4 NumberField ArtinGaloisNs2628 MatrixLinearNs2430 CoreArithmeticNs2488 Height

def abelianHeightsDef_184 (H : ℕ) : ℕ := ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def abelianHeightsDef_378 (b n E : ℕ) : ℕ :=
  let Y := towerConst E * (IsDiscrFinrankMatrixExistsPred8 b n * (IsDiscrFinrankMatrixExistsPred8 b n).factorial + IsDiscrFinrankMatrixExistsPred8 b n + 1)
  coreArithmeticDef_1256 ((abelianHeightsDef_184 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def abelianHeightsDef_206 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (IsMatrixLinearLePred68 (t * t)).factorial * (IsMatrixLinearLePred68 (t * t)).factorial

def abelianHeightsDef_196 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * matrixLinearDef_866 (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def abelianHeightsDef_176 (t : ℕ) : ℕ := (IsMatrixLinearLePred74 (abelianHeightsDef_196 t)).factorial * t.factorial * t.factorial

def abelianHeightsDef_264 (t : ℕ) : ℕ := abelianHeightsDef_176 (t + (16 ^ t) ^ t * 16)

def abelianHeightsDef_578 (b S : ℕ) : ℕ := abelianHeightsDef_264 (abelianHeightsDef_206 (S + 16 * b) + 2 * b)

def abelianHeightsDef_100 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def abelianHeightsDef_538 (t : ℕ) : ℕ := abelianHeightsDef_100 (computableDef_26 t) + t * t

def abelianHeightsDef_622 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def polynomialRingsDef_148 (n : ℕ) : ℕ := 3 ^ (abelianHeightsDef_622 (n + 8) + n)

def abelianHeightsDef_268 (b S k : ℕ) : ℕ :=
  polynomialRingsDef_148 (computableDef_24 (b + 8 + k.factorial) + S + (9 * b + (abelianHeightsDef_538 (S + 16 * b + k)).factorial))

def abelianHeightsDef_336 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (towerConst D * (n * n.factorial + n + 1)) + (IsFinrankNeZeroPred (b + t) +
    3 ^ (towerConst (IsFinrankNeZeroPred (b + t)) * (n * n.factorial + n + 1))) + (abelianHeightsDef_268 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + abelianHeightsDef_622 B

def abelianHeightsDef_748 (b n S : ℕ) : ℕ := IsAbelianHeightsNeZeroPred42 b n (abelianHeightsDef_578 b S).factorial
  (abelianHeightsDef_336 b n S (abelianHeightsDef_582 b (abelianHeightsDef_578 b S).factorial))

def abelianHeightsDef_838 (b n S : ℕ) : ℕ :=
  let k := (abelianHeightsDef_578 b S).factorial
  let B := abelianHeightsDef_336 b n S (abelianHeightsDef_582 b k)
  let D := IsAbelianHeightsNeZeroPred42 b n k B + n * B * (2 * abelianHeightsDef_582 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def sumDef_202 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := computableDef_24 (b + 8 * polynomialRingsDef_776 g + k.factorial) + abelianHeightsDef_268 b S k + (g + g + 1 + 8 * polynomialRingsDef_776 g)
  IsFinrankExistsPred2 g (8 * polynomialRingsDef_776 g) (3 ^ (abelianHeightsDef_622 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def abelianHeightsDef_542 (n : ℕ) : ℕ := abelianHeightsDef_184 (IsFinrankCardExistsPred4 n) * n ^ abelianHeightsDef_184 (IsFinrankCardExistsPred4 n)

def abelianHeightsDef_6 (b n S : ℕ) : ℕ :=
  sumDef_202 b S (abelianHeightsDef_578 b S) * abelianHeightsDef_542 (3 ^ (2 * b * (2 * b)) + n + 3)

structure Bounded2 (b n S : ℕ) : Prop where
  abelian_heights_exists_lem_138 : IsDiscrFinrankMatrixLePred b n fun F => ∀ χ, MatrixLinearNs316 χ →
    ∃ P, MatrixLinearNs780 F.complex P (abelianHeightsDef_578 b S).factorial ∧ ∀ s, MatrixLinearNs1224 (F.law s) (χ s) P P
  equations : ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    IsArtinGaloisLePred30 b n A → SchemesCurvesNs802 (abelianHeightsDef_748 b n S) (logHeight₁ · ≤ abelianHeightsDef_748 b n S) A
  matrixLinearDef_288 : ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → IsArtinGaloisLePred30 b n A →
      ∃ m, ∃ c : ArtinGaloisNs2698 (dim A) (abelianHeightsDef_578 b S).factorial m,
        c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (abelianHeightsDef_838 b n S) ∧ c.ArtinGaloisNs138 A
  classes : ∀ g ≤ b, CoreArithmeticNs2442 g (min b n) n (abelianHeightsDef_6 b n S)

def IsAbelianHeightsLePred82 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ b n E, artinGaloisDef_182 e C b ≤ E → Bounded2 b n (abelianHeightsDef_378 b n E)

end CoreArithmeticNs2522.CoreArithmeticNs120
