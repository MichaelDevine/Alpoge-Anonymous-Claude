import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934
import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure FinrankSubmoduleMonoStruct (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev mvpolyPolyDef_128 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def IsWittPrimeMonoLePred {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def wittSubspaceDef_150 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def wittMvpolyDef_24 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def wittWittMvpolyDef_12 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittJetPolynomials.IsAbelianHeightsLePred24 p K A) x P

def IsWittAbsLtPred {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure WittSubspaceNs896 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : FinrankSubmoduleMonoStruct K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  tot_deg_lt_fld : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  artin_galois_eq_zero_of_mvpoly_poly_lem_94 : wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  val_fld_4278 : u * wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  val_fld_6082 :
    u' * wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def WittSubspaceNs896.wittSubspaceDef_162 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : FinrankSubmoduleMonoStruct K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittSubspaceNs896 p K Φ g y ξ) : R :=
  -(E.u * wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def WittSubspaceNs896.wittSubspaceDef_692 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : FinrankSubmoduleMonoStruct K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittSubspaceNs896 p K Φ g y ξ) : R :=
  -(E.u' * wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure WittSubspaceNs724 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : FinrankSubmoduleMonoStruct K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  val_fld_48 : B → Fin s → R
  inv : ∀ β i, ξ β i * val_fld_48 β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ val_fld_48 β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  h_step_hyp_23662 : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → WittSubspaceNs896 p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  prod_eq_lem_36 : jac root = 1
  prod_eq_lem_146 : ∀ β h, jac β = jac (parent β) * (exchange β h).wittSubspaceDef_162

structure WittSubspaceNs724.ArtinGaloisNs1010 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : FinrankSubmoduleMonoStruct K R s H} {g : ℕ} {B : Type} (𝒯 : WittSubspaceNs724 p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  prop_fld_2360 : ∀ β h, ∀ j ≤ m, (wittWittMvpolyDef_12 p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def prime_prop_lem_6 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mvpolyPolyDef_128 R s m →ₐ[R] mvpolyPolyDef_128 R s m :=
  aeval fun v => ((IsWittAbsLtPred p (A := mvpolyPolyDef_128 R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else IsWittAbsLtPred p (A := mvpolyPolyDef_128 R s m) 1 fun j => X (v.1, j)) :
      WittVector p (mvpolyPolyDef_128 R s m))).coeff (v.2 + 1)

def IsCardLePred116 : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : FinrankSubmoduleMonoStruct K R s H) (𝒯 : WittSubspaceNs724 p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : CoreArithmeticNs16 K fun _ : Fin s => m + 1) (q : B → mvpolyPolyDef_128 R s m), Q ≠ 0 ∧
      Q ∈ IsSubmoduleAbsLePred p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        PolynomialRingsNs1934 (wittSubspaceDef_150 p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, PolynomialRingsNs1934 (IsWittPrimeMonoLePred p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (prime_prop_lem_6 p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.ArtinGaloisNs1010 p K m A) (β : B),
        PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.val_fld_48 β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end ExplicitBounds.WittSubspaceNs940
