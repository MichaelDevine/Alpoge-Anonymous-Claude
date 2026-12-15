import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8

noncomputable section
namespace Arithmetic2.FixedDegree.PolynomialRingsValuesNs4
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

abbrev WittSubspaceNs120 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ WittSubspaceNs120 s r φ) ℤ

abbrev PolynomialRingsStruct460 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def artinGaloisDef_50 (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def coreArithmeticDef_2130 (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def deriv_norm_eventually_lem (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def IsPolynomialRingsLePred192 (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def polynomialRingsDef_106 (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def polynomialRingsDef_908 : CoreArithmeticNs64 s r φ (Poly γ s r φ) :=
  ⟨artinGaloisDef_50, coreArithmeticDef_2130, deriv_norm_eventually_lem, size, 0, 0, 0, IsPolynomialRingsLePred192, 0⟩

def polynomialRingsDef_1222 (P : WittSubspaceNs422 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.matrixDef_10 (polynomialRingsDef_908 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def polynomialRingsDef_294 (𝓛 : PolynomialRingsNs116 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (matrixDetDerivDef fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def IsAbsLtPred12 (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) : PolynomialRingsStruct460 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim artinGaloisDef_50 <| Sum.elim deriv_norm_eventually_lem <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => polynomialRingsDef_1222 P j) <| Sum.elim (fun q => IsPolynomialRingsLePred192 q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => polynomialRingsDef_294 𝓛

def combinatoricsGraphDef_18 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def mvpolyPolyDerivDef_4 [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, IsAbsLtPred12 P 𝓛 i ^ combinatoricsGraphDef_18 g

def polynomialRingsDef [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) (k : PolynomialRingsStruct460 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, IsAbsLtPred12 P 𝓛 i ^ (combinatoricsGraphDef_18 g - k i)

instance h_step_hyp_59090 [DecidableEq φ] : DecidableEq (PolynomialRingsStruct460 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance h_step_hyp_2906 [DecidableEq φ] : DecidableEq (WittSubspaceNs120 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section PolynomialRingsNs1082
variable [DecidableEq φ]
def matrix_linear_eq_lem_138 (i : PolynomialRingsStruct460 s r φ) (n : ℕ) : PolynomialRingsStruct460 s r φ → ℕ := fun i' => if i' = i then n else 0
def polynomialRingsDef_966 (a : Bool) : PolynomialRingsStruct460 s r φ := .inr (.inl a)
def polynomialRingsDef_1112 : PolynomialRingsStruct460 s r φ := .inr (.inr (.inl ()))
def polynomialRingsDef_72 (l : Fin s ⊕ Fin r) : PolynomialRingsStruct460 s r φ := .inl l
def polynomialRingsDef_1048 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : PolynomialRingsStruct460 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end PolynomialRingsNs1082

section Values
variable [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (D W T e t g : ℕ)

def polynomialRingsDef_626 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  artinGaloisDef_50 l * deriv_norm_eventually_lem (P.shape f).real ^ (-(P.shape f).e l).toNat
def matrixDef_754 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  deriv_norm_eventually_lem (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrixDef_350 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => deriv_norm_eventually_lem (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.matrixDef_10 (polynomialRingsDef_908 (γ := 𝓛.γ)) j l k
def matrixDef_558 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => IsPolynomialRingsLePred192 j f (i, k)
def prodDef_72 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * polynomialRingsDef_106 P j f i * ∏ i', IsPolynomialRingsLePred192 j f (i', i')
def IsProdLePred16 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, artinGaloisDef_50 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, IsPolynomialRingsLePred192 j f (i, i)) ^ (T - 2 * P.y j - 1)
def IsPolynomialRingsLePred48 (f : φ) : Poly 𝓛.γ s r φ :=
  artinGaloisDef_50 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def sumDef_512 (j : Fin (s + 1)) (f : φ) : PolynomialRingsStruct460 s r φ → ℕ :=
  matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) 1 + ∑ i, matrix_linear_eq_lem_138 (polynomialRingsDef_1048 j f i) 1
def polynomialRingsDef_108 (j : Fin (s + 1)) (f : φ) : PolynomialRingsStruct460 s r φ → ℕ :=
  matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).artin_galois_exists_lem_16 D W) +
    if (P.shape f).real then matrix_linear_eq_lem_138 polynomialRingsDef_1112 (P.G j) else 0

def polynomialRingsDef_1046 (j : Fin (s + 1)) (f : φ) : ArtinGaloisNs64 s r → Poly 𝓛.γ s r φ :=
  let fr := polynomialRingsDef P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (deriv_norm_eventually_lem κ.real)) fun l => fr (matrix_linear_eq_lem_138 (polynomialRingsDef_966 κ.real) (κ.e l).toNat)
      (polynomialRingsDef_626 P 𝓛 f l))
    (fun l => fr (matrix_linear_eq_lem_138 (polynomialRingsDef_72 l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 κ.real) (-κ.e l).toNat) (matrixDef_754 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (polynomialRingsDef_106 P j f q.2)) fun l => fr (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (IsPolynomialRingsLePred192 j f q)

def polynomialRingsDef_578 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred48 P 𝓛 e t f)) fun j =>
    polynomialRingsDef P 𝓛 g (polynomialRingsDef_108 P D W j f) (IsProdLePred16 P 𝓛 D T j f)

open Classical in
def mvpolyPolyDef_284 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (artinGaloisDef_50 l * coreArithmeticDef_2130 l a)

def polynomialRingsDef_20 : WittSubspaceSystemNs 𝓛.γ (WittSubspaceNs120 s r φ) (ArtinGaloisNs64 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨mvpolyPolyDerivDef_4 P 𝓛 g, fun o f => polynomialRingsDef_1046 P 𝓛 g (o.getD 0) f, fun o f => polynomialRingsDef_578 P 𝓛 D W T e t g o f,
    mvpolyPolyDef_284 𝓛⟩

def polynomialRingsDef_670 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R) : CoreArithmeticNs64 s r φ R :=
  let ev := abelianHeightsDef_36 c x
  ⟨fun l => ev (artinGaloisDef_50 l), fun l k => ev (coreArithmeticDef_2130 l k), fun a => ev (deriv_norm_eventually_lem a), fun a => ev (size a),
    fun f l => E * ev (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (polynomialRingsDef_1046 P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (IsPolynomialRingsLePred192 j f q), fun o f => E * ev (polynomialRingsDef_578 P 𝓛 D W T e t g o f)⟩
end Values

def wittCoeffDef_12 {F : Type} (z : CoreArithmeticNs64 s r φ F) : WittSubspaceNs120 s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end Arithmetic2.FixedDegree.PolynomialRingsValuesNs4
