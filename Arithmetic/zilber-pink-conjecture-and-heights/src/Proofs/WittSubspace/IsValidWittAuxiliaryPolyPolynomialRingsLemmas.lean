module
public import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure PolynomialRingsLemmasNs (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev ArtinGaloisNs2104 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def wittSubspaceDef_192 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def wittMvpolyPolyDef_78 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def wittWittMvpolyDef_10 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def wittWittMvpolyDef {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittJetPolynomials.IsAbelianHeightsLePred24 p K A) x P
def suppCoeffDef {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure WittSubspaceNs68 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def WittSubspaceNs68.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittSubspaceNs68 p K Φ g y ξ) : R := -(E.u * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def WittSubspaceNs68.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : WittSubspaceNs68 p K Φ g y ξ) : R := -(E.u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
structure WittSubspaceNs32 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  val_fld_48 : B → Fin s → R
  inv : ∀ β i, ξ β i * val_fld_48 β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ val_fld_48 β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  finrank_le_lem_280 : ∀ β, rk β ≤ s
  nat_deg_prop_of_poly_coeff_lem_2 : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → WittSubspaceNs68 p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  prod_eq_lem_36 : jac root = 1
  prod_eq_lem_146 : ∀ β h, jac β = jac (par β) * (E β h).M
structure WittSubspaceNs32.ArtinGaloisNs1088 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {g : ℕ} {B : Type} (𝒯 : WittSubspaceNs32 p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  core_arithmetic_eq_of_matrix_lem_476 : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_type_bridge : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
def wittSubspaceDef_594 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : ArtinGaloisNs2104 R s m →ₐ[R] ArtinGaloisNs2104 R s m :=
  aeval fun v => ((suppCoeffDef p (A := ArtinGaloisNs2104 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else suppCoeffDef p (A := ArtinGaloisNs2104 R s m) 1 fun j => X (v.1, j)) : WittVector p (ArtinGaloisNs2104 R s m))).coeff (v.2 + 1)

def WittSubspaceNs392 : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : PolynomialRingsLemmasNs K R s H) (𝒯 : WittSubspaceNs32 p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : CoreArithmeticNs16 K fun _ : Fin s => m + 1) (q : B → ArtinGaloisNs2104 R s m), Q ≠ 0 ∧ Q ∈ IsSubmoduleAbsLePred p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, PolynomialRingsNs1934 (wittSubspaceDef_192 p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (wittSubspaceDef_594 p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.ArtinGaloisNs1088 p K m A) (β : B),
      PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.val_fld_48 β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)


end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
