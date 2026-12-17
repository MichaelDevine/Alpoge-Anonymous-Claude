import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
set_option autoImplicit false

namespace AuxNs6005.M
end AuxNs6005.M
namespace AuxNs3345.M
open AuxNs6005 AuxNs6005.M
variable [AuxNs51]
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037
open AuxNs3482.C (aux_sym_7649 auxDef_1846 AuxNs3009)
open Fintype (card)
noncomputable section
abbrev aux_sym_2678 (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def aux_sym_1602 : AuxStruct153 (κ + 1) K →ₐ[K] AuxStruct153 κ K := bind₁ (Fin.cons 1 X)
def aux_decl_188 (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : AuxStruct153 (κ + 1) K →ₐ[K] AuxStruct153 M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure aux_sym_5591 (I : Ideal (AuxStruct153 M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : AuxStruct153 (κ + 1) K)
    (A : Fin (M + 1) → AuxStruct153 (κ + 1) K) : Prop where
  ind : ∀ P : AuxStruct153 κ K, rename e P ∈ I → P = 0
  aux_sym_4779 : Irreducible (aux_sym_1602 H)
  key : ∀ R m, R.IsHomogeneous m → (aux_decl_188 e n R ∈ I ↔ aux_sym_1602 H ∣ aux_sym_1602 R)
  eq : ∀ i, aux_decl_188 e n (A i) * X (e 0) - aux_decl_188 e n (A (e 0)) * X i ∈ I
  off : aux_decl_188 e n (A (e 0)) ∉ I
end
structure AuxStruct242 (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : aux_sym_2678 (κ + 1) d → Fin s
  a : Fin (M + 1) → aux_sym_2678 (κ + 1) d → Fin s
  f : Fin (M + 1) → aux_sym_2678 M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → aux_sym_2678 M t → Fin s
  μ : aux_sym_2678 (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace AuxStruct242
variable {M κ δ : ℕ} (σ : AuxStruct242 M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : AuxStruct153 (κ + 1) K := aux_sym_7649 (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : AuxStruct153 (κ + 1) K := aux_sym_7649 (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : AuxStruct153 M K := aux_sym_7649 (b ∘ σ.f i)
abbrev π : AuxStruct153 (κ + 1) K →ₐ[K] AuxStruct153 M K := aux_decl_188 σ.e (b ∘ σ.n)
abbrev aux_sym_9224 (i : Fin (M + 1)) : AuxStruct153 M K := X i ^ (σ.t + δ) - ∑ l, aux_sym_7649 (b ∘ σ.c i l) * σ.F b l
def auxDef_76 (P : AuxStruct153 M K) : Prop := aux_sym_1602 (σ.H b) ∣ bind₁ (fun i => aux_sym_1602 (σ.A b i)) P
structure aux_sym_10496 : Prop where
  one : b (σ.h σ.μ) = 1
  aux_sym_4779 : Irreducible (aux_sym_1602 (σ.H b))
  del : ¬ σ.auxDef_76 b (X (σ.e 0))
  aux_sym_1184 : ∀ j : Fin κ, aux_sym_1602 (σ.H b) ∣ aux_sym_1602 (σ.A b (σ.e j.succ)) - aux_sym_1602 (σ.A b (σ.e 0)) * X j.succ
  on : σ.auxDef_76 b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.auxDef_76 b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.auxDef_76 b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  aux_sym_2907 : ∀ i, σ.auxDef_76 b (σ.aux_sym_9224 b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.aux_sym_10496 (algebraMap K L ∘ b)
def AuxNs176 (I : Ideal (AuxStruct153 M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.auxDef_76 b P)
def aux_sym_6738 (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (aux_sym_1602 (σ.H b)) = 0 ∧ eval w (aux_sym_1602 (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (aux_sym_1602 (σ.A b i)) = eval w (aux_sym_1602 (σ.A b (σ.e 0))) * z i
end AuxStruct242

def auxDef_12162 : Prop := ∀ (K : Type) [Field K] N d, (∀ u : aux_sym_2678 N d → K, (aux_sym_7649 u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (aux_sym_7649 u) = aux_sym_7649 (φ ∘ u))) ∧ (∀ P : AuxStruct153 N K, P.IsHomogeneous d → ∃ u : aux_sym_2678 N d → K, aux_sym_7649 u = P) ∧
  (∀ P : AuxStruct153 N K, P.totalDegree ≤ d → ∃ u : aux_sym_2678 (N + 1) d → K, aux_sym_1602 (aux_sym_7649 u) = P) ∧ ∀ u : aux_sym_2678 (N + 1) d → K, (aux_sym_1602 (aux_sym_7649 u)).totalDegree ≤ d ∧
    (∀ μ : aux_sym_2678 (N + 1) d, ∑ i, (μ i : ℕ) = d → (aux_sym_1602 (aux_sym_7649 u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (aux_sym_1602 (aux_sym_7649 u)).support, ∃ μ : aux_sym_2678 (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def aux_sym_8992 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : AuxStruct153 κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def mvpolyRingHomCoeffDef_2 : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : AuxStruct153 κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def auxDef_144 : Prop := auxDef_2564 fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra aux_sym_7787 L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : AuxStruct153 κ aux_sym_7787, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    aux_sym_9203 aux_sym_7787 (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def AuxNs3165 : Prop := auxDef_2564 fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : aux_sym_2678 (κ + 1) d → aux_sym_7787)
  (a : Fin (M + 1) → aux_sym_2678 (κ + 1) d → aux_sym_7787) (μ : aux_sym_2678 (κ + 1) d), (∀ i, n i ≤ d) ∧ aux_sym_5591 D.I e (fun i => n i) (aux_sym_7649 u) (fun i => aux_sym_7649 (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def aux_sym_9554 (U : ℝ) {ι : Type} (q : ι → auxDef_177) : Prop := ∀ i, aux_sym_10004.aux_sym_2211 ![1, q i] ≤ U
def aux_sym_6202 : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → auxDef_177) (U : ℝ), card γ ≤ g → aux_sym_388 g R → 1 ≤ U → aux_sym_9554 U c →
  aux_sym_10004.aux_sym_2211 ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : auxDef_177, aux_sym_10004.aux_sym_2211 ![1, a / b] ≤ aux_sym_10004.aux_sym_2211 ![1, a] + aux_sym_10004.aux_sym_2211 ![1, b]) ∧ ∀ n : ℕ, aux_sym_10004.aux_sym_2211 ![1, (n : auxDef_177)] ≤ n
def aux_sym_556 : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module aux_sym_7787 V] (v : α → ι → auxDef_177) (φ : (ι → aux_sym_7787) →ₗ[aux_sym_7787] V) (u : ι → aux_sym_7787)
  (U : ℝ), 1 ≤ U → (∀ a, aux_sym_9554 U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → auxDef_177, aux_sym_9554 ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def AuxNs189 : Prop := auxDef_2564 fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.AuxNs1402 1 U → D.aux_sym_10647 G {x | D.I ≤ aux_sym_407 aux_sym_7787 x ∧ ∃ (p q : Fin (M + 1) → auxDef_177) (c : aux_sym_7787),
  aux_sym_9554 U p ∧ aux_sym_9554 U q ∧ c ≠ 0 ∧ (x = fun i => (p i : aux_sym_7787)) ∧ c • aux_sym_387 D.F x = fun i => (q i : aux_sym_7787)}
structure aux_sym_6097 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (σ : AuxStruct242 M κ δ) (b : Fin σ.s → aux_sym_7787) : Prop where
  one : b (σ.h σ.μ) = 1
  par : aux_sym_5591 D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : aux_sym_7787, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.aux_sym_9224 b i ∈ D.I
def auxDef_8773 : Prop := auxDef_2564 fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.AuxNs1402 1 U → ∃ (σ : AuxStruct242 M κ δ) (b : Fin σ.s → auxDef_177),
  σ.Le (T 30 k) ∧ aux_sym_9554 ((T 40 k : ℕ) * U) b ∧ aux_sym_6097 D σ fun i => b i
def evalDef_28 : Prop := ∀ M κ δ (D : aux_sym_9860 M κ δ) σ b, aux_sym_6097 D σ b → σ.aux_sym_10496 b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ aux_sym_407 aux_sym_7787 z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.aux_sym_6738 b z

def AuxNs414 {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  AuxNs3351 β b ∧ ∀ R : MvPolynomial ι ℤ, aux_sym_388 g R → aeval b R = 0 → aeval β R = 0
def AuxNs3713 : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → auxDef_177) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, aux_sym_9536 k (fun t : S => b t) (b i)) → ¬ aux_sym_6190 (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.AuxStruct302 (T 2 k) (fun t : S => β t) β ∧ AuxNs414 G β b
def auxDef_12483 : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : AuxNs3009 ι), AuxNs414 (T 8 g) β b → auxDef_1846 g P → (P K β ↔ P F b)
def auxDef_6957 : Prop := ∀ M κ δ (σ : AuxStruct242 M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → AuxNs414 (T 20 g) β b → σ.aux_sym_10496 b → σ.aux_sym_10496 β

def auxDef_10322 (P : ∀ {M κ δ : ℕ} (σ : AuxStruct242 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : AuxStruct242 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def auxDef_11478 : Prop := auxDef_10322 fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (AuxStruct153 M Ω), σ.AuxNs176 β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (AuxStruct153 M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.aux_sym_9224 β i ∈ I
def auxDef_2992 : Prop := auxDef_10322 fun {M κ _} σ Ω _ _ β => ∀ I, σ.AuxNs176 β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.AuxStruct302 j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AuxNs292 I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, aux_sym_9536 (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → aux_sym_7787) (z : Fin m → auxDef_7064 M), AuxNs3351 β b → (∀ i, σ.aux_sym_6738 b (z i)) →
      AuxNs3351 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def auxDef_6182 : Prop := B.aux_sym_3096 → auxDef_8773 → evalDef_28 → AuxNs3713 → auxDef_6957 → auxDef_11478 → auxDef_2992 → auxDef_13442

end
end AuxNs3345.M
