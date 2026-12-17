import Proofs.NumberField.NumberFieldFinrankLog9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
  aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

def auxDef_10055 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def auxDef_12947 (d L : ℕ) : ℕ := aux_sym_217 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def auxDef_11820 (d n L : ℕ) : ℕ := auxDef_4299 (aux_sym_5167.One.aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def auxDef_1145 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => aux_sym_217 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ auxDef_11820 d n L * (auxDef_12947 d L + 1) ^ (d + 1) *
      auxDef_1145 d n s (L + auxDef_10055 d)

def aux_sym_8960 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ auxDef_11820 d n L) (aux_sym_8960 d n s (L + auxDef_10055 d))

def AuxNs5004 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : AuxNs455 σ r) (g g' : ℕ), g ≤ g' → 𝓛.AuxNs32 g →
  𝓛.AuxNs32 g'

def AuxNs5209 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : AuxNs455 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.AuxNs32 0 ∧ aux_decl_136 c = 1 ∧ ∀ a, auxDef_13735 𝓛 c a

def auxDef_5624 : Prop := ∀ d b : ℕ, b ≤ aux_sym_217 d 3 b

def auxDef_470 : Prop := ∀ d b b' : ℕ, b ≤ b' → aux_sym_217 d 3 b ≤ aux_sym_217 d 3 b'

def auxDef_4713 : Prop := ∀ d L : ℕ, (auxDef_12947 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + auxDef_10055 d)

def AuxNs1782 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.AuxNs32 (2 ^ 2 ^ L) → auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  (2 ^ 2 ^ auxDef_11820 d n L : ℕ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ auxDef_11820 d n L) k) ≤
    ht x₀ →
  ∃ (h_step_9654 : AuxNs455 (Fin d) 0) (c' : h_step_9654.γ → k), h_step_9654.s = s ∧ h_step_9654.AuxNs32 (2 ^ 2 ^ (L + auxDef_10055 d)) ∧
    auxDef_13735 h_step_9654 c' (aux_sym_10132 k d x₀) ∧ aux_decl_136 c' ≤ ((auxDef_12947 d L + 1) ^ (d + 1) : ℕ) *
      aux_decl_136 c

def numberFieldFinrankDef_102 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : AuxNs455 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.AuxNs32 (2 ^ 2 ^ L) → auxDef_13735 𝓛 c (aux_sym_10132 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ →
  (auxDef_1145 d n s L : ℝ) * (aux_decl_136 c + numberFieldFinrankLogDef_10 (aux_sym_8960 d n s L) k) ≤ ht x₀ → False

def numberFieldFinrankLogDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ aux_sym_5624 x₀ ∧ Y < ht x₀

def auxDef_12984 : Prop := ∀ r n : ℕ,
  numberFieldFinrankLogDef_109 r n (2 * auxDef_1145 r n r (r + n + 2)) (aux_sym_8960 r n r (r + n + 2))

def auxDef_7672 : Prop := ∀ d n s L : ℕ,
  auxDef_1145 d n s L ≤ 2 ^ 2 ^ (auxDef_11820 d n (L + (s + 1) * auxDef_10055 d) + s + 2)

def AuxNs5530 : Prop := ∀ d n s L : ℕ, aux_sym_8960 d n s L ≤ 2 ^ auxDef_11820 d n (L + s *
  auxDef_10055 d)

def auxDef_9236 : Prop := ∀ d n : ℕ, 1 ≤ d →
  auxDef_11820 d n (d + n + 2 + (d + 1) * auxDef_10055 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def auxDef_5962 : Prop := auxDef_8382 → auxDef_5624
def auxDef_3378 : Prop := auxDef_8382 → auxDef_470
def auxDef_3757 : Prop := auxDef_8382 → auxDef_4713
def AuxNs808 : Prop := numberFieldDef_42 → numberFieldDef_146 → AuxNs1516 → auxDef_5624 → auxDef_4713 →
  AuxNs5004 → AuxNs1782
def auxDef_8206 : Prop := numberFieldDef_42 → auxDef_5624 → AuxNs1782 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d 3)) →
  numberFieldMvpolyFinrankDef_15 → numberFieldFinrankDef_102
def auxDef_2015 : Prop := numberFieldDef_42 → AuxNs5209 → AuxNs5004 → numberFieldFinrankLogDef_11 →
  numberFieldFinrankDef_102 →
  auxDef_12984
def auxDef_5349 : Prop := auxDef_470 → auxDef_4713 → auxDef_7672
def auxDef_10268 : Prop := numberFieldDef_42 → auxDef_12984 → auxDef_7672 → AuxNs5530 →
  auxDef_9236 →
  auxDef_8155

end aux_sym_5167.AuxNs1036
