module
public import Proofs.PowerSeries.PowerSeriesMatrixDet4

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev matrixZmodDef_42 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev auxDef_10244 (p : ℕ) := matrixZmodDef_42 p → ℤ → matrixZmodDef_42 p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def subringZmodPrimeDef (p : ℕ) [Fact p.Prime] : aux_sym_540 p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def zmodDef_243 (a : ℤ) (b : ZMod p) (d : ℤ) : matrixZmodDef_42 p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def auxDef_3239 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (zmodDef_243 a b d)

noncomputable def zmodComplexFinsetDef_3 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ auxDef_3239 c ψ a b d

noncomputable def zmodComplexLogDef (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (auxDef_3239 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def zmodComplexLogDef_2 (k : Fin 2) (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then zmodDef_243 (x.1 + 1 : ℕ) x.2 0
      else zmodDef_243 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def zmodFinsetSumDef (k : Fin 2) (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * auxDef_3239 c ψ a b d

noncomputable def complexExpDef_6 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) *
    zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ * Complex.exp (zmodComplexLogDef c ψ τ₁ τ₂)

noncomputable def complexExpDef_4 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) * zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ *
    Complex.exp (zmodComplexLogDef c ψ τ₁ τ₂ + zmodComplexLogDef_2 0 c ψ τ₁)

noncomputable def complexDef_332 (k : Fin 2) (ψ : matrixZmodDef_42 p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def auxDef_4245 (ψ : matrixZmodDef_42 p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def finsetSumDef_80 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def complexDef_141 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * complexExpDef_6 c ψ m₀ τ₁ τ₂ ^ 24 *
    (complexDef_332 0 ψ τ₁ * complexDef_332 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀

def auxDef_4210 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((auxDef_4245 ψ : ℤ) + p) - 24 * zmodFinsetSumDef 0 c ψ m₀

def auxDef_5660 (k : Fin 2) (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * zmodFinsetSumDef k c ψ m₀ - N₀ * ((auxDef_4245 ψ : ℤ) - p) - p * finsetSumDef_80 c ψ m₀

noncomputable def zmodFinsetProdDef_2 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (aux_sym_540 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (subringZmodPrimeDef p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * auxDef_3239 c ψ a b d).toNat

noncomputable def zmodComplexSumDef_6 (F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ) (ψ Y : matrixZmodDef_42 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def AuxNs1798 (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (aux_sym_540 p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : aux_sym_540 p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def auxDef_5051 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def aux_sym_1679 (c : auxDef_10244 p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_42 p => ψ.det = t), auxDef_5051 c ψ Y.adjugate

structure AuxNs4997 (c : auxDef_10244 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ) (m : matrixZmodDef_42 p → Fin r → Fin r → aux_sym_540 p)
    (R : matrixZmodDef_42 p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, AuxNs6518 p A (b i) fun k => β i k
  fld_647 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : aux_sym_540 p ≃+* aux_sym_540 p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  aux_sym_7223 : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  aux_sym_554 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, AuxNs1222 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : aux_sym_540 p) (G : MvPowerSeries (Fin 2) (aux_sym_540 p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
    R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂
  aux_sym_6068 : ∀ ψ, ψ.det = t → A = (auxDef_5660 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (aux_sym_540 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * zmodFinsetProdDef_2 c ψ m₀)

end AuxNs3019
