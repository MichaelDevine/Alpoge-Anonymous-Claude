import Proofs.Measure.MeasureIntegrableIntegralDefs8
import Proofs.WittVector.WittMatrixLinIndep5
import Proofs.General.Nnreal29
import Proofs.Matrix.MatrixAlgHomZmodLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

namespace AuxStruct6
variable (A : AuxStruct6)
def AuxNs12 (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y R ∧ A.D y ≤ D
def AuxNs1162 (f : A.aux_sym_7730 → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.AuxStruct4 →+* AuxNs265 P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure AuxStruct209 (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.AuxNs3693 k
  aux_sym_9587 : ∀ v, E.aux_sym_9587 v = AuxNs2799.aux_sym_118 (N v)
  aux_sym_5829 : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  aux_sym_7207 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def AuxStruct209.aux_sym_347 {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4) :
    A.M.F :=
  C.E.aux_sym_347 ((s : A.F), 1)
end AuxStruct6

def aux_sym_2669 (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def aux_sym_10964 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : AuxStruct6) (c : ℝ)
structure DistLogStruct : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    aux_sym_2669 (fun ℓ => A.B.aux_sym_139 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.AuxNs1162 (fun P => dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.aux_sym_139 ℓ y z) ∧
    A.AuxNs1162 (fun P => aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) - aux_sym_6129 y z) (fun ℓ => 4 * R * A.B.aux_sym_139 ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.AuxNs457 U → A.AuxNs457 U' →
    aux_sym_2669 (fun ℓ => A.B.auxDef_9267 ℓ U U') (4 - A.aux_sym_377 U - A.aux_sym_377 U') ∧
    A.aux_sym_377 U + A.aux_sym_377 U' - 4 ≤ A.aux_sym_377 (U ⊔ U') ∧ A.aux_sym_377 U + A.aux_sym_377 U' - 4 ≤ A.aux_sym_377 (U ⊓ U') ∧
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U'))
        (fun ℓ => A.B.auxDef_9267 ℓ U U') ∧
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊓ U')) (A.aux_sym_27 P U ⊓ A.aux_sym_27 P U'))
        (fun ℓ => A.B.auxDef_9267 ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → -A.aux_sym_377 (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → A.AuxNs12 R (A.d₀.D y) (A.B.auxDef_3681 y)

structure aux_decl_606 : Prop where
  inv : ∀ (q : Nat.Primes) (g : aux_sym_4202) (n : A.X q),
      (∀ T, A.AuxNs457 T → A.AuxNs3026 q (g • n) (A.aux_decl_657 g T) = A.AuxNs3026 q n T) ∧
    ∀ y, A.AuxNs1526 y → A.logDef_120 q (g • n) (g • y) = A.logDef_120 q n y
  aux_sym_10973 : ∀ (q : Nat.Primes) (n n' : A.X q), (A.aux_sym_68 q).aux_sym_10069 n = 0 → (A.aux_sym_68 q).aux_sym_10069 n' = 0 →
    (∀ T, |A.AuxNs3026 q n T - A.AuxNs3026 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logDef_120 q n y - A.logDef_120 q n' y| ≤ Real.log q * (aux_sym_2804 y.aux_sym_2728 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.aux_sym_7820 q S n - A.B.aux_sym_7820 q T n| ≤ √(AuxStruct315.aux_decl_247 S T) * dist n AuxNs423.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.aux_sym_68 q).aux_sym_10069 n = 0 →
    A.logDef_120 q n (x • aux_sym_6440.aux_sym_294 T) = -(x * A.AuxNs3026 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.aux_sym_68 q).aux_sym_10069 n = 0 → 1 ≤ R →
      A.AuxNs1526 y → A.AuxNs1526 z →
    aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R → A.logDef_120 q n (y ⊞₂ z) ≤
        A.logDef_120 q n y + A.logDef_120 q n z + c * R * Real.log (2 * R)
  aux_sym_9525 : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 T → 0 ≤
      A.B.logDef_89 q S T ∧
    A.AuxNs3026 q n S + A.AuxNs3026 q n T + A.B.logDef_89 q S T ≤ A.AuxNs3026 q n (S ⊔ T) + A.AuxNs3026 q n (S ⊓ T) + 4
  aux_sym_6851 : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.aux_sym_68 q).aux_sym_10069 n = 0 →
      A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    0 < L → A.AuxNs12 (R + L) (A.D y) (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ∧
    aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 ∧
    (∀ P, A.auxDef_6224 P (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) =
        AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (A.auxDef_6224 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logDef_120 q n (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) - A.logDef_120 q n y ≤ L * A.AuxNs3026 q n (y.step l)
  aux_sym_7026 : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 -
    aux_sym_2804 T.aux_sym_2728 * √(2 * A.B.aux_sym_3621 q Θ x) ≤ (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.AuxNs1526 w → A.AuxNs1526 Θ →
      aux_sym_10033.AuxNs2652 w R → aux_sym_10033.AuxNs2652 Θ R →
    0 < N → A.B.aux_sym_3621 q (m • Θ) (m • w) ≤
        m * (A.B.aux_sym_139 q ((N : ℝ≥0) • w) Θ + m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N))

structure aux_decl_949 : Prop where
  le : ∀ (q : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.normLogSumDef q a U U' ∧ A.B.normLogSumDef q a U U' ≤ aux_sym_4393 a * AuxStruct315.rel U U'
  aux_sym_9805 : ∀ (q : Nat.Primes) (a : A.AuxStruct4) (U U' h_step_3945 : A.M.Sub Unit), a ≠ 0 →
    A.B.normLogSumDef q a U h_step_3945 ≤ A.B.normLogSumDef q a U U' + A.B.normLogSumDef q a U' h_step_3945
  index : ∀ (q : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.normLogSumDef q a (U ⊔ U') V ≤ A.B.normLogSumDef q a U V + A.B.normLogSumDef q a U' V + A.B.logDef_89 q U U' ∧
    A.B.normLogSumDef q a V (U ⊓ U') ≤ A.B.normLogSumDef q a V U + A.B.normLogSumDef q a V U' + A.B.logDef_89 q U U' ∧
    numberFieldFinrankNormDef_9 q a * AuxStruct315.rel U U' - A.B.normLogSumDef q a U U' ≤ A.B.logDef_89 q U U'

structure AuxNs2638 : Prop where
  aux_sym_7923 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.AuxNs1526 (z v) ∧ aux_sym_10033.AuxNs2652 (z v) R) → Nonempty (A.AuxStruct209 k R H N z)
  height : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4), (∀ v, s ≠ N v) → A.AuxNs12 (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * aux_sym_2211 s + 2 *
        (k * R) * aux_sym_9469 A.F + aux_sym_10964 c k R H) (C.aux_sym_347 s)
  red : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z), ∃ (f : A.aux_sym_7730 → ℝ) (g : Nat.Primes → ℝ), A.AuxNs1162 f g ∧
    aux_sym_2669 g (2 * (k * R) * (∑ v, A.D (z v) + aux_sym_10964 c k R H)) ∧ ∀ (P : A.aux_sym_7730) (s : A.AuxStruct4),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1))) → dist (A.auxDef_6224 P (C.aux_sym_347 s))
        (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v))
                 (auxDef_5373 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  aux_sym_5421 : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.aux_sym_347 u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728 * (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 (C.aux_sym_347 u).aux_sym_2728)) +
        (k + 1) * logDef_7 c k R H
  step : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    aux_sym_2669 g (∑ v, A.D (z v) + aux_sym_10964 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.aux_sym_347 0))
          ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.aux_sym_347 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z) (q : Nat.Primes) (s u : A.AuxStruct4) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.normLogSumDef q (u ^ G) ((C.aux_sym_347 0).step a) ((C.aux_sym_347 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.aux_sym_347 0) + aux_sym_10964 c k R H

structure AuxNs263 : Prop where
  nonneg : 0 ≤ c
  box : DistLogStruct A c
  twist : aux_decl_606 A c
  len : aux_decl_949 A
  aux_sym_5632 : AuxNs2638 A c

def auxDef_5014 : Prop := ∀ A : AuxStruct6, AuxNs263 A 2000

end aux_sym_5167.aux_sym_10058.AuxNs4887
