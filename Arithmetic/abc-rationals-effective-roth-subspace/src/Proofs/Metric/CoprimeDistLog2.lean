import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureIntegralFilterIff
import Proofs.Measure.MeasureEventuallyFilter12
import Proofs.Measure.MeasureMatrixEventually
import Proofs.Polynomial.PolyMatrixDetEq12
import Proofs.Measure.MeasureSubgroupTendstoDefs
import Proofs.Measure.MeasureFilterDist11
import Proofs.Measure.MeasureMatrixTendstoDefs2
import Proofs.Metric.DistLogSqrt2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

def auxDef_9464 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.aux_sym_7820 q T n

def logDef_98 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def logDef_102 (A : aux_sym_279) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  AuxNs4896.logSumDef_32 A U U' - Real.log q * A.auxDef_9267 q U U'

def logSumDef_19 {k : ℕ} (E : AuxNs3693 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.aux_sym_347 (0, 1)) + 186 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

abbrev auxDef_12378 (A : aux_sym_279) (g : aux_sym_4202 aux_sym_247) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def aux_sym_3621 {A : aux_sym_279} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 z.aux_sym_2728

def auxDef_3000 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * AuxNs4896.aux_sym_10995 A u G ((E.aux_sym_347 (0, 1)).step a) ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        logSumDef_19 d E

def auxDef_10527 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (n : A.X q),
    (∀ T, A.aux_sym_7820 q (auxDef_12378 A g T) (g • n) = A.aux_sym_7820 q T n) ∧
    (∀ T, A.AuxNs457 T → auxDef_9464 d q (g • n) (auxDef_12378 A g T) = auxDef_9464 d q n T) ∧
    (∀ y, A.AuxNs1526 y → logDef_98 d q (g • n) (A.toAuxStruct53.aux_sym_192 g y) = logDef_98 d q n y) ∧
    ∀ y z, A.aux_sym_139 q (A.toAuxStruct53.aux_sym_192 g y) (A.toAuxStruct53.aux_sym_192 g z) = A.aux_sym_139 q y z

def AuxNs5953 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).aux_sym_10069 n = 0 →
    (A.pl q).aux_sym_10069 n' = 0 →
    (∀ T, |auxDef_9464 d q n T - auxDef_9464 d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |logDef_98 d q n y - logDef_98 d q n' y| ≤ Real.log q * (aux_sym_2804 y.aux_sym_2728 * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.aux_sym_7820 q S n - A.aux_sym_7820 q T n| ≤ √(AuxStruct315.aux_decl_247 S T) * dist n AuxNs423.o) ∧
    (∀ y, A.AuxNs1526 y → -logDef_98 d q n y ≤ Real.log q * dist n AuxNs423.o * aux_sym_2804 y.aux_sym_2728) ∧
    ∀ y w : A.M.F, logDef_98 d q ((A.pl q).aux_sym_344 w) y ≤ d.D y - Real.log q * aux_sym_6129 y.aux_sym_2728 w.aux_sym_2728

def logNnrealDef_8 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q), (A.pl q).aux_sym_10069 n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      logDef_98 d q n (c • aux_sym_6440.aux_sym_294 T) = -(c * auxDef_9464 d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.logDef_47 C → 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R →
      aux_sym_10033.AuxNs2652 z R →
      logDef_98 d q n (y ⊞₂ z) ≤
        logDef_98 d q n y + logDef_98 d q n z + C * R * Real.log (2 * R)

def auxDef_13165 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 T → 0 ≤ logDef_102 A q S T ∧
    auxDef_9464 d q n S + auxDef_9464 d q n T + logDef_102 A q S T ≤
      auxDef_9464 d q n (S ⊔ T) + auxDef_9464 d q n (S ⊓ T) + 4

def nnrealDef_147 : Prop :=
  ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).aux_sym_10069 n = 0 → A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → 0 < L →
    A.AuxNs1526 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ∧
    aux_sym_10033.AuxNs2652 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 ∧
    (∀ P, A.auxDef_6224 P (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) =
      AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (A.auxDef_6224 P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      logDef_98 d q n (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) - logDef_98 d q n y ≤
        L * auxDef_9464 d q n (y.step c)

def coprimeLogSumDef : Prop :=
  ∀ (A : aux_sym_279) (_ : AuxNs273 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → AuxNs4896.aux_sym_10995 A m φ U U' ≤ AuxNs4896.aux_sym_10995
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → AuxNs4896.aux_sym_10995 A m φ (U ⊔
        U') V ≤
          AuxNs4896.aux_sym_10995 A m φ U V + AuxNs4896.aux_sym_10995 A m φ U' V + logDef_102 A q U
              U' ∧
        AuxNs4896.aux_sym_10995 A m φ V (U ⊓ U') ≤
          AuxNs4896.aux_sym_10995 A m φ V U + AuxNs4896.aux_sym_10995 A m φ V U' + logDef_102 A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * AuxStruct315.rel U U' - AuxNs4896.aux_sym_10995 A (m f) (φ f) U U') ≤
        logDef_102 A q U U'

def auxDef_11355 : Prop :=
  ∀ (A : aux_sym_279) (g : aux_sym_4202 aux_sym_247) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    AuxNs4896.aux_sym_10995 A m φ (auxDef_12378 A g U) (auxDef_12378 A g U') = AuxNs4896.aux_sym_10995
        A m φ U U'

def auxDef_9618 : Prop :=
  ∀ (A : aux_sym_279) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 - aux_sym_2804 T.aux_sym_2728 * √(2 * aux_sym_3621 q Θ x) ≤
      (A.pl q).b T ((A.pl q).aux_sym_344 (x ⊞₂ Θ))

def nnrealDef_85 : Prop :=
  ∀ (A : aux_sym_279) (_ : AuxNs273 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.AuxNs1526 w → A.AuxNs1526 Θ → aux_sym_10033.AuxNs2652 w R → aux_sym_10033.AuxNs2652 Θ R → 0 < N →
    aux_sym_3621 q (m • Θ) (m • w) ≤ m * (A.aux_sym_139 q ((N : ℝ≥0) • w) Θ + m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N))

structure AuxStruct268 : Prop where
  fld_1199 : auxDef_3000
  aux_sym_1397 : auxDef_10527
  lipschitz : AuxNs5953
  aux_sym_5842 : logNnrealDef_8
  fld_2569 : auxDef_13165
  aux_sym_3612 : nnrealDef_147
  aux_sym_10995 : coprimeLogSumDef
  aux_sym_1722 : auxDef_11355
  aux_sym_7026 : auxDef_9618
  aux_sym_3621 : nnrealDef_85

end aux_sym_4781.AuxNs4466
