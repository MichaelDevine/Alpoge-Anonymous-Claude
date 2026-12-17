import Proofs.NumberField.NumberFieldRingHomZmod4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def auxDef_4979 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (g : aux_sym_4202) (n : A.X q),
      (∀ T, A.AuxNs457 T → A.AuxNs3026 q (g • n) (A.aux_decl_657 g T) = A.AuxNs3026 q n T) ∧
    ∀ y, A.AuxNs1526 y → A.logDef_120 q (g • n) (g • y) = A.logDef_120 q n y

def AuxNs5953 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (n n' : A.X q), (A.aux_sym_68 q).aux_sym_10069 n = 0 → (A.aux_sym_68 q).aux_sym_10069 n' = 0 →
    (∀ T, |A.AuxNs3026 q n T - A.AuxNs3026 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logDef_120 q n y - A.logDef_120 q n' y| ≤ Real.log q * (aux_sym_2804 y.aux_sym_2728 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.aux_sym_7820 q S n - A.B.aux_sym_7820 q T n| ≤ √(AuxStruct315.aux_decl_247 S T) * dist n AuxNs423.o

def AuxNs937 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.aux_sym_68 q).aux_sym_10069 n = 0 →
    A.logDef_120 q n (x • aux_sym_6440.aux_sym_294 T) = -(x * A.AuxNs3026 q n T)

def logDef_59 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.aux_sym_68 q).aux_sym_10069 n = 0 → 1 ≤ R →
      A.AuxNs1526 y →
    A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    A.logDef_120 q n (y ⊞₂ z) ≤ A.logDef_120 q n y + A.logDef_120 q n z + 2000 * R * Real.log (2 * R)

def auxDef_13165 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 T → 0 ≤
      A.B.logDef_89 q S T ∧
    A.AuxNs3026 q n S + A.AuxNs3026 q n T + A.B.logDef_89 q S T ≤ A.AuxNs3026 q n (S ⊔ T) + A.AuxNs3026 q n (S ⊓ T) + 4

def nnrealDef_82 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.aux_sym_68 q).aux_sym_10069 n = 0 →
      A.AuxNs1526 y →
    aux_sym_10033.AuxNs2652 y R → 0 < L → A.AuxNs12 (R + L) (A.D y) (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ∧
    aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 ∧
    (∀ P, A.auxDef_6224 P (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) =
        AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (A.auxDef_6224 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logDef_120 q n (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) - A.logDef_120 q n y ≤ L * A.AuxNs3026 q n (y.step l)

def auxDef_6971 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (x Θ T : A.M.F), (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 x) + aux_sym_6129 T.aux_sym_2728 Θ.aux_sym_2728 -
    aux_sym_2804 T.aux_sym_2728 * √(2 * A.B.aux_sym_3621 q Θ x) ≤ (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (x ⊞₂ Θ))

def nnrealDef_21 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.AuxNs1526 w → A.AuxNs1526 Θ →
      aux_sym_10033.AuxNs2652 w R →
    aux_sym_10033.AuxNs2652 Θ R → 0 < N →
    A.B.aux_sym_3621 q (m • Θ) (m • w) ≤ m *
        (A.B.aux_sym_139 q ((N : ℝ≥0) • w) Θ + m * aux_sym_2804 Θ.aux_sym_2728 ^ 2 / (2 * N))

end aux_sym_5167.aux_sym_10058.AuxNs263
