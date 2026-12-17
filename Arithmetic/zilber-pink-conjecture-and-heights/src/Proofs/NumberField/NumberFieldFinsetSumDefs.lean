module
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureZmodPrime136

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure AuxNs6046 (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [h_step_7268 : NeZero B₀]
  [h_step_50835 : NeZero R']
  π : ℕ → 𝓞 L
  aux_sym_2665 : ℝ
  law : AuxNs2825 b c
  aux_sym_5529 : 1 ≤ e
  fld_2980 : 1 ≤ aux_sym_2665
  aux_sym_7599 : ∀ k, NumberField.house (π k : L) ≤ aux_sym_2665
  le_u : c ^ 4 * aux_sym_2665 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  fld_2301 : c ^ 4 * aux_sym_2665 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  fld_2047 : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → aux_sym_1797 → aux_sym_8728 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : aux_sym_1797 → aux_sym_8728 D B₀
  R : aux_sym_1797 → aux_sym_8728 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  aux_sym_491 : ℕ → aux_sym_1797 → aux_sym_8728 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  aux_sym_1100 : ℕ → aux_sym_1797 → aux_sym_8728 D B₀
  aux_sym_4795 : AuxNs2909 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (aux_sym_491 j ω, aux_sym_1100 j ω))

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

attribute [instance] AuxNs6046.h_step_7268 AuxNs6046.h_step_50835

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev aux_sym_10933 (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev aux_sym_447 : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance h_step_55024 (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance h_step_26104 (k : ℕ) : NeZero (G.aux_sym_10933 k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance h_step_44674 : NeZero G.aux_sym_447 := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem aux_lt_lem_1205 : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def finsetDef_11 (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def aux_sym_246 : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.finsetDef_11 k

def auxDef_10203 : ℕ → aux_sym_1797 → 𝓞 L
  | 0 => fun ω => aux_sym_1850 b (G.Z ω)
  | j + 1 => fun ω => aux_sym_1850 b (zmodDef_268 b (G.M (G.n - (j + 1)))
      (aux_sym_1850 b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * auxDef_10203 j ω))

def aux_sym_7269 (k : ℕ) : aux_sym_1797 → 𝓞 L := G.auxDef_10203 (G.n - k)

def auxDef_10113 (top : aux_sym_1797 → 𝓞 L) : ℕ → aux_sym_1797 → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 (G.n - (j + 1)))
      (aux_sym_1850 b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * auxDef_10113 top j ω))

def small (top : aux_sym_1797 → 𝓞 L) (k : ℕ) : aux_sym_1797 → 𝓞 L := G.auxDef_10113 top (G.n - k)

def auxDef_4538 (k j : ℕ) : aux_sym_1797 → 𝓞 L := if j < k then fun ω => aux_sym_1850 b (G.X j ω) else G.aux_sym_7269 j

def aux_sym_6888 (c₀ : ℤ) : aux_sym_1797 → 𝓞 L := fun ω => (c₀ : 𝓞 L) * aux_sym_1850 b (G.R ω)

def auxDef_2327 (c₀ : ℤ) (k j : ℕ) : aux_sym_1797 → 𝓞 L :=
  if j < k then fun ω => aux_sym_1850 b (G.X j ω) else if j = G.n then fun ω => aux_sym_1850 b (G.R ω) else G.small (G.aux_sym_6888 c₀) j

end AuxNs6046
end aux_sym_9833.Field
