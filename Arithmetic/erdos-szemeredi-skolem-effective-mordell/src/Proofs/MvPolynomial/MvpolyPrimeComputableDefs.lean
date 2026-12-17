module
public import Proofs.MvPolynomial.MvpolyIdealPrime2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs426

variable {ι : Type} [DecidableEq ι] (V : AuxNs426 ι)

structure MvpolyStruct2 where
  aux_sym_8097 : ι
  aux_sym_714 : aux_sym_8097 ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  fld_342 : V.eqn ⟨aux_sym_8097, aux_sym_714⟩ = leading * X aux_sym_8097 ^ degree + remainder
  fld_2325 : remainder.degreeOf aux_sym_8097 < degree
  aux_sym_3335 : ∀ v ∈ (V.eqn ⟨aux_sym_8097, aux_sym_714⟩).vars, v ∉ V.dependent ∨ v = aux_sym_8097
  fld_100 : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  fld_414 : ∀ v ∈ denominator.vars, v ∉ V.dependent
  aux_sym_4433 : ι → MvPolynomial ι ℤ
  aux_sym_7639 : ∀ x ∈ V.dependent, x ≠ aux_sym_8097 → ∀ v ∈ (aux_sym_4433 x).vars,
    v ∉ V.dependent ∨ v = aux_sym_8097
  fld_1640 : ∀ x : V.dependent, (x : ι) ≠ aux_sym_8097 →
    V.eqn x = denominator * X (x : ι) - aux_sym_4433 x
  discriminant : MvPolynomial ι ℤ
  fld_214 : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  aux_sym_5131 : MvPolynomial ι ℤ
  aux_sym_6079 : MvPolynomial ι ℤ
  aux_sym_1393 : aux_sym_5131 * V.eqn ⟨aux_sym_8097, aux_sym_714⟩ +
    aux_sym_6079 * pderiv aux_sym_8097 (V.eqn ⟨aux_sym_8097, aux_sym_714⟩) = discriminant
  fld_1688 : leading ∣ V.Δ
  fld_2572 : denominator ∣ V.Δ
  fld_1295 : discriminant ∣ V.Δ

def AuxNs456 : Prop := Nonempty V.MvpolyStruct2

end AuxNs426

def auxDef_10239 (s : ℕ) : ℕ := (s + 2) ^ 2

def auxDef_969 (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def mvpolyAevalSumDef_7 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s : ℕ), V.AuxNs456 →
    V.AuxNs597 s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def computableDef_195 : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ mvpolyAevalSumDef_7 T C

def auxDef_13583 (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def auxDef_5193 (s k : ℕ) : ℕ := k * (auxDef_13583 s + s + 1)

def auxDef_461 (s k : ℕ) : ℕ :=
  k + (auxDef_13583 s + s + 1 + auxDef_5193 s k + k) * k + k * s

def auxDef_8019 (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (auxDef_5193 s k + 1)

def auxDef_5424 (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + auxDef_461 s k + s + (auxDef_5193 s k + 1) * (s * T s + C s)

def primeCoeffSumDef_4 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s k : ℕ), V.AuxNs456 →
    V.AuxNs597 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2), A ∈ submoduleDef_45 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
        ev (aux_sym_1256.aux_sym_7932 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 (k₁ s k)) ∧
        V.primeDef_119 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j

def computableDef_142 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    primeCoeffSumDef_4 T k₁ p₀

end aux_sym_5167.aux_sym_6953
