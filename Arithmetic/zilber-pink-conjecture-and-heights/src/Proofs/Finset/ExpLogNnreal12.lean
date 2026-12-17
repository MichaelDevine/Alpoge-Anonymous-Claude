module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.ZMod.ZmodDefs

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def AuxStruct14.trunc {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) (r : ℕ) : AuxNs38 g where
  φ := fun _ => 1
  f := fun i => min (t.aux_sym_8806 i) r - min (t.aux_sym_8806 (i + L)) r
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace AuxNs1641
variable (w : AuxNs1686) {sc : AuxStruct286} (L : AuxNs1641) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def aux_sym_6969 (J : ∀ r k, w.AuxStruct96 sc.ω (L.aux_sym_10933 k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  aux_sym_4518 (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def finsetDef_81 (J : ∀ r k, w.AuxStruct96 sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  aux_sym_4518 (Finset.range L.n) fun k => (J (L.n - k) k).Y (aux_sym_4713 (L.M k) (L.aux_sym_7269 k))

structure AuxNs1035 (L : AuxNs1641) (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) {Lp : ℕ} (t : AuxStruct14 g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  aux_sym_7415 : AuxNs1240 c sc g
  fld_2985 : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  aux_sym_9024 : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  aux_sym_6851 : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  fld_2973 : sc.T ^ c ≤ (L.u : ℝ)
  fld_1346 : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  aux_sym_1041 : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  aux_sym_7128 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  fld_2091 : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  fld_2645 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  fld_5 : 1 ≤ G₀
  log_fld_12 : Real.log (G₀ / e₀) ≤ sc.T
  fld_440 : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end AuxNs1641
end aux_sym_9833
