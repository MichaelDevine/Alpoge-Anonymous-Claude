import Proofs.Sheaf.SheafNumberFieldFinrank4
import Proofs.NumberField.NumberFieldMvpolySubfield

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 AlgebraicGeometry NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs416.AuxNs4368 aux_sym_5167.AuxNs5494 AuxNs4790 Real

def aux_sym_217 (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def auxDef_13656 (g : ℕ) : ℕ := size (aux_sym_217 g + aux_sym_4185 (g + 1) 2)
def logDef_55 (g n : ℕ) : ℕ := auxDef_13656 g + (Nat.log 2 (n + 1) + 1)
def aux_decl_128 (g : ℕ) : ℕ := 2 ^ (auxDef_13656 g + 1)
def auxDef_14163 (g : ℕ) : ℕ+ := aux_sym_7170 1 (size (g + 1 + aux_sym_4185 (g + 1) 5))
def aux_sym_9147 (g : ℕ) : ℕ+ := aux_sym_7170 (auxDef_14163 g) (size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 4)) *
  (auxDef_14163 g ^ (g + 1) * aux_sym_7170 (auxDef_14163 g) (size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 5))) *
    aux_sym_7170 (auxDef_14163 g) (size (g + 1 + aux_sym_4185 (g + 1) 5))
def aux_decl_761 (g n : ℕ) : ℕ := aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] g (logDef_55 g n) + 1) ^ 5)

def derivationDef_127 {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, AuxNs711 O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * aux_sym_7846 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ aux_sym_7846 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def sheafNumberFieldDerivationDef : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s)
  (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.AuxNs84) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.AuxNs32 g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) → K.auxDef_13528 (φ • aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ →
  𝒜.aux_decl_540 g K i κ → auxDef_13720 Y c W → c.num + c.den ≤ g → sumDef_33 Y (𝒜.U i) h →
  sumDef_33 W (𝒜.U i) j → (∀ l, aux_sym_9536 g 𝒜.τ (h l) ∧ aux_sym_9536 g 𝒜.τ (j l)) →
    derivationDef_127 aux_sym_1508 {f | aux_sym_9536 (size (aux_sym_217 g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def numberFieldNormLogDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : aux_sym_9762 F) (N : ℕ+), 𝒢.AuxNs1374 a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.aux_sym_8954 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  derivationDef_127 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.numberFieldNormLogDef_9 Φ (aux_sym_7170 N (size (L + aux_sym_4185 a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.aux_sym_4393))

def logDef_44 : Prop := ∀ e err, numberFieldFinrankLogDef_77 e err →
  AuxNs2703.AuxNs4761 (fun g n d => e g (logDef_55 g n) d + size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3))
    fun g n d L => err g (logDef_55 g n) d L + d * (1 + 2 * log (aux_sym_9147 g : ℕ))

def logDef_150 : Prop := ∀ g n d, let c := size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3) + 2 * Nat.log 2 (aux_sym_9147 g) + 4
  aux_decl_761 g n + c ≤ auxDef_4884 g n ∧ auxDef_2572 (g + d) (logDef_55 g n) + (d + 1) * c ≤ auxDef_4884 (g + d) n ∧
    auxDef_4884 (g + d) g ≤ auxDef_14213 (g + d)

def AuxNs5098 : Prop := sheafNumberFieldDerivationDef_2 → aux_sym_6159.AuxNs6858 → auxDef_7839 →
  (∀ g, auxDef_4140 (g + 1) (aux_sym_1741 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → sheafNumberFieldDerivationDef
def AuxNs514 : Prop := AuxNs1230 → derivationMvpolyLogDef → AuxNs1303.auxDef_11788 → numberFieldNormLogDef_11
def AuxNs6695 : Prop := AuxNs1230 → auxDef_13547 → derivationMvpolyLogDef → AuxNs2760 → numberFieldDerivationDef_6 → intermediateFieldDef_73 →
  AuxNs5494.auxDef_3752 → numberFieldNormDef_4 → AuxNs1303.numberFieldNormLogDef_10 → AuxNs1303.numberFieldFinrankNormDef → sheafNumberFieldDerivationDef → numberFieldNormLogDef_11 →
  logDef_44
def AuxNs4814 : Prop := AuxNs391.auxDef_8382 → logDef_150
def AuxNs2971 : Prop := logDef_150 →
  ((AuxNs2703.AuxNs4761 (fun g n d => auxDef_2572 (g + d) (logDef_55 g n) + size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3))
      fun g n d L => L + auxDef_2572 (g + d) (logDef_55 g n) + d * (1 + 2 * log (aux_sym_9147 g : ℕ))) →
    AuxNs2703.auxDef_2893 ∧ auxDef_7810 auxDef_14213) ∧
  ((AuxNs2703.AuxNs4761 (fun g n _ => aux_decl_761 g n + size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3)) fun g n d L =>
      aux_decl_761 g n * (d * (1 + log d) ^ aux_decl_761 g n + L) + d + d * (1 + 2 * log (aux_sym_9147 g : ℕ))) →
    logDef_63)
def AuxNs4951 : Prop := AuxNs1230 → AuxNs416.auxDef_8338 → numberFieldDef_170 → auxDef_13547 → AuxNs6223 →
  numberFieldDerivationLinearMapDef → numberFieldNormDef_3 → AuxNs416.numberFieldNormLogDef_2 → AuxNs965 → AuxNs3527 →
  AuxNs4368.numberFieldNormLogDef_2 → ∀ G₀, numberFieldNormDef G₀ → logDef_63 → sheafNumberFieldFinrankDef_3
def AuxNs1245 : Prop := AuxNs391.auxDef_8382 → ∀ g j, auxDef_10831 g j ≤ auxDef_7953 g j

end aux_sym_5167.AuxNs2703
