module
public import Proofs.Measure.MeasureZmodPrime136

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

structure AuxNs1641 where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  aux_sym_8662 : 1 ≤ b
  fld_437 : 2 * b * n ≤ b₁
  fld_2715 : b₁ + 2 * b * n + b ≤ b₀
  fld_459 : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → aux_sym_1797 → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : aux_sym_1797 → ZMod ((q₀ : ℕ) ^ b₀)
  R : aux_sym_1797 → ZMod ((q₀ : ℕ) ^ b₁)
  aux_sym_491 : ℕ → aux_sym_1797 → ZMod ((q₀ : ℕ) ^ b₁)
  aux_sym_1100 : ℕ → aux_sym_1797 → ZMod ((q₀ : ℕ) ^ b₀)
  aux_sym_4795 : AuxNs2909 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (aux_sym_491 j ω, aux_sym_1100 j ω))

namespace AuxNs1641
variable (L : AuxNs1641)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev aux_sym_10933 (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def auxDef_10203 : ℕ → aux_sym_1797 → ℤ
  | 0 => aux_sym_1850 L.Z
  | j + 1 => fun ω => (((aux_sym_1850 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * auxDef_10203 j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def aux_sym_7269 (k : ℕ) : aux_sym_1797 → ℤ := L.auxDef_10203 (L.n - k)

def auxDef_10113 (top : aux_sym_1797 → ℤ) : ℕ → aux_sym_1797 → ℤ
  | 0 => top
  | j + 1 => fun ω => (((aux_sym_1850 (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * auxDef_10113 top j ω : ℤ) :
      ZMod (L.aux_sym_10933 (L.n - (j + 1)))).val : ℤ)

def small (top : aux_sym_1797 → ℤ) (k : ℕ) : aux_sym_1797 → ℤ := L.auxDef_10113 top (L.n - k)

def auxDef_4538 (k j : ℕ) : aux_sym_1797 → ℤ := if j < k then aux_sym_1850 (L.X j) else L.aux_sym_7269 j

def aux_sym_6888 (c : ℤ) : aux_sym_1797 → ℤ := fun ω => c * aux_sym_1850 L.R ω

def auxDef_2327 (c : ℤ) (k j : ℕ) : aux_sym_1797 → ℤ :=
  if j < k then aux_sym_1850 (L.X j) else if j = L.n then aux_sym_1850 L.R else L.small (L.aux_sym_6888 c) j

end AuxNs1641
end aux_sym_9833
