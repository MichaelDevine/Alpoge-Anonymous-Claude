import Proofs.Measure.MeasurableMeasureIntegral5
import Proofs.Prime.CoprimeLogFinset
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.NumberField.NumberFieldMvpolyFinrank128
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.MvPolynomial.MvpolySubmodulePrimeNeZero

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev auxDef_10575 (r m : ℕ) : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℕ := fun _ => m + 1

abbrev auxDef_6823 (d r m : ℕ) : aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d → ℕ := fun _ => m + 1

section AuxNs934

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def aevalDef_23 : aux_sym_3628 p (Fin 7) (AuxStruct4 K (auxDef_10575 r m)) :=
  fun j => aeval (aux_sym_3790 p (auxDef_10575 r m) K) (aux_sym_5167.aux_sym_349.rel r j)

def aevalDef_15 : aux_sym_3628 p (Fin 7 × Fin d) (AuxStruct4 K (auxDef_6823 d r m)) :=
  fun x => aeval (fun y => aux_sym_3790 p (auxDef_6823 d r m) K (y, x.2)) (aux_sym_5167.aux_sym_349.rel r x.1)

def submoduleDef_66 (k : ℕ) : Submodule K (AuxStruct4 K (auxDef_10575 r m)) :=
  aux_sym_5167.aux_sym_8787 p K (m + 1) k (aevalDef_23 p K r m)

def submoduleDef_135 (k : ℕ) : Submodule K (AuxStruct4 K (auxDef_6823 d r m)) :=
  aux_sym_5167.aux_sym_8787 p K (m + 1) k (aevalDef_15 p K d r m)

def auxDef_2077 (i : Fin d) : AuxStruct4 K (auxDef_10575 r m) →ₐ[K] AuxStruct4 K (auxDef_6823 d r m) :=
  ev (p := p) K (auxDef_10575 r m) (fun y => aux_sym_3790 p (auxDef_6823 d r m) K (y, i))

def auxDef_13196 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_10575 r m)) :=
  ![aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aux_sym_3790 p (auxDef_10575 r m) K
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275,
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aux_sym_3790 p (auxDef_10575 r m) K
            aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389]

def auxDef_6301 (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) : AuxStruct4 K (auxDef_10575 r m) := aux_sym_2528 p (auxDef_10575 r m) K (X y)

end AuxNs934

section AuxNs5246

variable (K : Type) [Field K] (d r : ℕ)

def mvpolyAevalDef_27 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d)
    K :=
  aeval ![X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i), X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) - X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i)] h

def auxDef_9970 (κ : ℕ) (i : Fin d) : ℕ := aux_sym_5167.aux_sym_349.aux_sym_4202 d κ ((i : ℕ) + 1)

def auxDef_666 (κ δ : ℕ) (i : Fin d) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
  X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) ^ auxDef_9970 d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i')) ^ auxDef_9970 d κ i

def mvpolyProdDef_7 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvpolyAevalDef_27 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), auxDef_666 K d r κ δ i

def mvpolyDef_320 (j : Fin 7) (i : Fin d) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (aux_sym_5167.aux_sym_349.rel r j))

end AuxNs5246

def auxDef_9942 (r s l m : ℕ) : ℕ := aux_sym_5167.aux_sym_349.aux_sym_4230 m * ((r - 1) * l - s * r)

def auxDef_6229 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s))

def finsetSumDef_36 (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, auxDef_9970 d κ i'

def auxDef_6273 (d κ : ℕ) (i : Fin d) : ℕ := auxDef_9970 d κ i

section AuxNs972

def mvpolyDef_78 (r : ℕ) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ :=
  aux_sym_5167.aux_sym_349.aux_sym_9569 r 0 * (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2 * X (aux_sym_5167.aux_sym_349.AuxStruct24.q 1) + X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aux_sym_5167.aux_sym_349.aux_sym_9569 r
      1 * X (aux_sym_5167.aux_sym_349.AuxStruct24.q 2))

def mvpolyDef_289 (r : ℕ) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ :=
  aux_sym_5167.aux_sym_349.aux_sym_9569 r 1 * (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2 * X (aux_sym_5167.aux_sym_349.AuxStruct24.q 0) - X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aux_sym_5167.aux_sym_349.aux_sym_9569
      r 0 * X (aux_sym_5167.aux_sym_349.AuxStruct24.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def aux_decl_629 : AuxStruct4 K (auxDef_10575 r m) →ₐ[K] AuxStruct4 K (auxDef_10575 r m) :=
  ev (p := p) K (auxDef_10575 r m) fun y =>
    if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 then
      aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 + aeval (aux_sym_3790 p (auxDef_10575 r m) K)
              (mvpolyDef_78 r)
    else if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then
      aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 + aeval (aux_sym_3790 p (auxDef_10575 r m) K)
              (mvpolyDef_289 r)
    else aux_sym_3790 p (auxDef_10575 r m) K y

def algHomAevalDef_3 : AuxStruct4 K (auxDef_10575 r m) →ₐ[K] AuxStruct4 K (auxDef_10575 r m) :=
  ev (p := p) K (auxDef_10575 r m) fun y =>
    if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 then
      aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 - aeval (aux_sym_3790 p (auxDef_10575 r m) K)
              (mvpolyDef_78 r)
    else if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then
      aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 - aeval (aux_sym_3790 p (auxDef_10575 r m) K)
              (mvpolyDef_289 r)
    else aux_sym_3790 p (auxDef_10575 r m) K y

end AuxNs972

def auxDef_9871 {r m : ℕ} (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) : aux_sym_384 (auxDef_10575 r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def AuxNs1998 (p r s l m : ℕ) (a : aux_sym_87 (auxDef_10575 r m)) : Prop :=
  1 ≤ aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ aux_sym_4249.AuxNs4096.CoprimeLogNs.ex r j →
      (aux_sym_4249.AuxNs4096.CoprimeLogNs.ex r j - 1) * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))) * p ^ m ≤
        a (auxDef_9871 (aux_sym_5167.aux_sym_349.AuxStruct24.u v j))

def auxDef_5838 (r s l m : ℕ) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) : ℝ :=
  τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 * ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 *
      ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) +
    τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 *
        ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ)

def submoduleDef_68 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) :
    Set (AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_10575 r m)) :=
  {Q | Q ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)
        {auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_18 ^ (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1)))} ⊔
        submoduleDef_66 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) *
      submoduleDef_45 p (auxDef_10575 r m) _ 1 (auxDef_6229 r s l m) ∧
    Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 (auxDef_6229 r s l m) ∧
    Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ τ (auxDef_5838 r s l m τ)}

end aux_sym_4781.AuxNs2318
