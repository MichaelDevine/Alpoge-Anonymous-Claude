module
public import Proofs.Computability.ComputableDefs2
public import Proofs.NumberField.NumberFieldFinrankAlgHom5

@[expose] public section

namespace aux_sym_5167.AuxNs890
def auxDef_9936 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727 V.AuxNs1934.auxDef_13708
def auxDef_1633 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727 V.AuxNs1934.auxDef_12757
end aux_sym_5167.AuxNs890

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

def auxDef_5547 (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def auxDef_12992 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  auxDef_4018 g P T ∧ m + k + N ≤ g ∧ ∀ i, AuxNs6360 g P.x (f i / P.aux_sym_10671 (P.x ∘ T) ^ m)

def AuxNs3507 (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, AuxNs6360 g P.x (u l)) ∧ auxDef_5547 P m k u f

def numberFieldMvpolyFinrankDef_36 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_12992 g P T m k f → AuxNs3507 g P m k f →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_42 (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), auxDef_12992 g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.logSumDef_13 y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def AuxNs315 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.prodDef_20 m k (f i)

variable (G : ℕ → ℕ)

def auxDef_5776 : Prop := numberFieldMvpolyFinrankDef_36 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def auxDef_9033 : Prop := numberFieldMvpolyFinrankDef_36 (auxDef_4561 G) fun g m d L => m * (L / d) + G (g + d)
def auxDef_13057 : Prop :=
  numberFieldFinrankLogDef_42 (fun g P m f => AuxNs3507 g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def auxDef_9059 : Prop :=
  numberFieldFinrankLogDef_42 (fun g P m f => AuxNs3507 g P m 0 f) G (auxDef_4561 G) fun g d L => G g * (L / d) + G (g + d)
def auxDef_7548 : Prop :=
  numberFieldFinrankLogDef_42 (fun _ P m f => AuxNs315 P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def numberFieldFinrankDef_4 : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), auxDef_12992 g P T m 0 f →
    AuxNs3507 g P m 0 f ∨ AuxNs315 P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | AuxNs3351 P.x y ∧ ¬ aux_sym_6190 (G g) (y ∘ T) ∧ P.logSumDef_13 y ≤ b}.encard ≤ G (g + b)

def numberFieldPlaceFinsetDef_10 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → aux_sym_8946.auxDef_5423 P T → auxDef_12992 g P T m k f → AuxNs3507 g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, AuxNs6360 g P.x (u a i)) ∧ (∀ a, P.aux_sym_10671 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.aux_sym_10671 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (aux_sym_7233 : Fin m → InfinitePlace F → Fin n) (h_step_19602 : Fin m → FinitePlace F → Fin n),
        AuxNs6103.NumberFieldPlaceISupStruct k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.aux_sym_10671 (u a)))
          (fun a i => z.val (u a i)) (AuxNs6103.numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602

def auxDef_9984 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def AuxNs5351 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), AuxNs315 P m k f →
  AuxNs3507 (2 * (P.M + 1) ^ 2) P m k f
def AuxNs5613 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∃ g T, auxDef_12992 g P T m k f ∧ AuxNs3507 g P m k f
def AuxNs1452 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs228.auxDef_3752 G → AuxNs228.algHomDef_74 G →
  numberFieldPlaceFinsetDef_10 G'
def aux_sym_7242 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → Field.aevalDef_24 G → numberFieldPlaceFinsetDef_10 G →
  (aux_sym_8946.AuxNs6893 G → auxDef_5776 G') ∧ (aux_sym_340.numberFieldFinrankLogDef_39 G → auxDef_9033 G')
def AuxNs4406 : Prop := ∀ G G', Lift G G' → AuxNs5666.numberFieldMvpolyFinrankDef_101 G →
  (auxDef_5776 G → auxDef_13057 G') ∧ (auxDef_9033 G → auxDef_9059 G')
def AuxNs4570 : Prop := AuxNs5351 → ∀ G G', Lift G G' → auxDef_13057 G → auxDef_7548 G'
def AuxNs2620 : Prop := ∀ G G', Lift G G' → auxDef_9984 G'
def auxDef_8518 : Prop := ∀ G G', Lift G G' → auxDef_9984 G → auxDef_13057 G → auxDef_7548 G → numberFieldFinrankDef_4 G'
def AuxNs4735 : Prop := AuxNs5613 → ∀ G, (auxDef_5776 G → auxDef_9005) ∧ (aux_sym_8606 G → auxDef_9033 G → auxDef_11775) ∧
  (auxDef_13057 G → numberFieldFinrankAlgHomDef_18)

def auxDef_190 : Prop := Computable auxDef_9936 ∧ auxDef_5776 auxDef_9936 ∧ auxDef_13057 auxDef_9936 ∧
  auxDef_7548 auxDef_9936 ∧ numberFieldFinrankDef_4 auxDef_9936
def aux_sym_6479 : Prop := Computable auxDef_1633 ∧ auxDef_9033 auxDef_1633 ∧ auxDef_9059 auxDef_1633
def AuxNs1830 : Prop := AuxNs228.auxDef_8525 → AuxNs228.auxDef_1547 → AuxNs5666.AuxNs1176 → computableDef_3 →
  AuxNs5351 → AuxNs1452 → aux_sym_7242 → AuxNs4406 → AuxNs4570 → AuxNs2620 → auxDef_8518 →
    (computableDef_40 → auxDef_190) ∧ (computableDef_67 → aux_sym_6479)

end aux_sym_5167.AuxNs890
