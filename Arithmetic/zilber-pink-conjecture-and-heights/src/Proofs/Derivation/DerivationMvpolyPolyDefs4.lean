import Proofs.Galois.GaloisIntermediateFieldNumberField62
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 aux_sym_6671.H
open aux_sym_9078.aux_sym_3096 (mvpolyPolyCoeffDef_5 aux_sym_1037)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006)
open aux_sym_6671.N (aux_sym_1601)
open aux_sym_6671.aux_sym_2902 (aux_decl_357 aux_sym_8701)

structure aux_sym_6662 (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace aux_sym_6662
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : aux_sym_6662 A N)
def aux_sym_3864 : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => aux_sym_3864 w (R.d a f)
def aux_sym_5969 {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.aux_sym_3864 w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.aux_sym_3864 w f = 0
def aux_sym_9735 (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : aux_sym_5046 N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end aux_sym_6662
def auxDef_6063 (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), aux_sym_6662 A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : aux_sym_6662 A N), P A N R
abbrev aux_sym_1701 (z : ℂ) : Prop := IsAlgebraic ℚ z
def aux_sym_6071 {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def mvpolyDetComplexDef_5 : Prop := auxDef_6063 fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, aux_sym_1701 (P.coeff ν) ∧ ∀ t r, aux_sym_1701 ((Q t r).coeff ν)) → aux_sym_1701 l →
  (∀ a, aux_sym_1701 (Λ a) ∧ ∀ r, aux_sym_1701 (R.aux_sym_3864 [a] (G (b r)))) → (∀ t, aux_sym_1701 (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.aux_sym_3864 w (G (b' r)) = l * (w.map Λ).prod * R.aux_sym_3864 w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : aux_sym_5046 n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : AuxStruct297) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, aux_sym_1601 K (R.aux_sym_5969 G M) (2 ^ (M + 2) ^ c)
def mvpolyDetComplexDef_4 : Prop := auxDef_6063 fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.aux_sym_9735 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def aux_sym_5562 : Prop := ∀ (K : AuxStruct297) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, auxDef_6063 fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), aux_sym_1601 K (R.aux_sym_5969 t M ∪ R.aux_sym_5969 f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  aux_sym_6071 j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    mvpolyPolyCoeffDef_5 p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ aux_sym_6071 j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def auxDef_2568 : Prop := ∀ (K : AuxStruct297) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : aux_sym_6662 A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → aux_sym_5046 N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  aux_sym_1601 K (R.aux_sym_5969 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  aux_sym_1601 K (R.aux_sym_5969 φ M ∪ R.aux_sym_5969 (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.aux_sym_9735 (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.aux_sym_9735 (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def auxDef_12607 : Prop := ∀ (N : ℕ) (J W : aux_sym_5046 (N + 1) ℂ) (T : aux_sym_5046 N ℂ), (∀ i j, aux_sym_1701 (J i j)) → (∀ i, aux_sym_1701 (W i 0)) → W.det ≠ 0 →
  J * W = W * aux_sym_7739 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : aux_sym_5046 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, aux_sym_1701 (Λ a)) ∧ ∀ i j, aux_sym_1701 ((W * aux_sym_7739 1 0 P) i j)

abbrev aux_decl_38 {n : ℕ} (α : aux_sym_5046 n ℚ) : aux_sym_5046 n ℂ := α.map Rat.cast
def aux_sym_4596 (D : AuxStruct54) (q : ℕ) (α : aux_sym_5046 D.n ℚ) : Prop := aux_sym_8996 D q α ∧ aux_sym_8996 D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, aux_sym_8701 D x a) → α *ᵥ a = a
def auxDef_768 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → (∀ i j, aux_sym_1701 (D.aux_sym_68 y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, aux_sym_4596 D q g ∧ aux_sym_192 D g y = y ∧ ∀ i j,
      O.valuation ((aux_decl_38 g * (D.aux_sym_68 y).map σ : aux_sym_5046 D.n ℂ) i j) < 1 ∧ ((1 - (D.aux_sym_68 y).map σ) * aux_decl_38 g⁻¹ : aux_sym_5046 D.n ℂ) i j ∈ O
def complexISupDef : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → ∃ g, D.AuxNs199 D g ∧ aux_sym_192 D g y = y ∧ ⨆ μ, Module.End.eigenspace (aux_decl_38 g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → aux_decl_38 g *ᵥ v = μ • v → O.valuation μ = γ

def auxDef_12415 : Prop := ∀ (D : AuxStruct54) (q : ℕ), 0 < q → ∃ T : Finset (aux_sym_5046 D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, aux_sym_4596 D q t) ∧
  ∀ α, aux_sym_4596 D q α → (∃ t ∈ T, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * t) ∧ ∀ γ ∈ D.aux_sym_5807 3, aux_sym_4596 D q (α * aux_sym_5088 γ)
def auxDef_7493 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) σ x x' u y y' v α β q, C.AuxNs1714 σ x x' u → C.AuxNs1714 σ y y' v → aux_sym_5838 u v α β → D.AuxNs199 D β →
  aux_sym_4596 D q α → aux_sym_4596 D q β
variable {D : AuxStruct54}
structure aux_sym_5128 (C : D.AuxNs171) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (aux_sym_5046 D.n ℚ)) {m : ℕ} (b : aux_sym_5046 D.n ℚ → Fin m → aux_sym_3583 D.n ℝ → ℂ) : Prop where
  aux_sym_3308 : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, aux_sym_4596 D q α ∧ ∀ a, b α a ∈ D.aux_sym_4913
  aux_sym_8472 : ∀ α ∈ 𝒜, ∀ γ ∈ D.aux_sym_5807 3, α * aux_sym_5088 γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (aux_sym_5088 γ * α) a x = b α a x ∧
    ∀ i, b α a (aux_sym_47 γ x) * C.θ 3 x i ^ j = b (α * aux_sym_5088 γ) a x * C.θ 3 (aux_sym_47 γ x) i ^ j
  aux_sym_7594 : ∀ σ x x' u, σ ζ = ζ → C.AuxNs1714 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.AuxNs1714 σ y y' v ∧ aux_sym_5838 u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, mvpolyPolyCoeffDef_5 p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (aux_sym_1037 (aux_sym_9078.F.aux_sym_138 (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.aux_sym_5807 3, β = aux_sym_5088 δ * α
  core : ∀ w : aux_sym_5046 D.n ℤ, IsCoprime w.det q → (∀ a, aux_sym_2711 q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, aux_sym_8701 D x (aux_sym_7755 a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * aux_sym_5078 w = aux_sym_5078 s * α) → aux_sym_2711 l w 1
def auxDef_13169 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) ζ l q j Y 𝒜 m (b : _ → Fin m → _), aux_sym_5128 C ζ l q j Y 𝒜 b → Nonempty (aux_sym_899 C ζ m l Y)

def aux_sym_273 (α : aux_sym_5046 D.n ℚ) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (x : aux_sym_3583 D.n ℝ) : ℂ := f (aux_sym_192 D α x) / D.aux_sym_9256 (aux_decl_38 α) x ^ k
def matrixDetAlgHomDef : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : aux_sym_6662 A c.N) (τ : aux_sym_10006 D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → aux_sym_10006 D) (w : aux_sym_10006 D), w.1 = aux_decl_357 c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.aux_sym_9735 fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.AuxNs199 D g → aux_sym_192 D g y = y → ∃ ψ, R.Sub ψ (G * aux_decl_38 g * B) ∧
    ∀ k (f f' : aux_sym_10006 D), f'.1 = aux_sym_273 g k f.1 → e ^ k * τ f' = (G * aux_decl_38 g * B).det ^ k • ψ (e ^ k * τ f)
def auxDef_3028 : Prop := ∀ (D : AuxStruct54) (M k j : ℕ) (κ : Type) (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), AuxStruct23.aux_sym_7418 D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.aux_sym_4913, f = D.X.restrict F ∧ ∀ γ ∈ D.aux_sym_5807 M, D.X.restrict (aux_sym_10665.aux_sym_120 D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ aux_sym_6071 j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.AuxNs171) (c : AuxStruct68 D) (k : ℕ)
abbrev aux_sym_6119 := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def aux_sym_5344 (i : Fin (C.r 3)) (x : aux_sym_3583 D.n ℝ) : ℂ := C.θ 3 x i
def aux_sym_1749 (α : aux_sym_5046 D.n ℚ) (a : aux_sym_6119 C c) (x : aux_sym_3583 D.n ℝ) : ℂ :=
  aux_decl_357 c (Function.update (aux_sym_5344 C ∘ a.1) a.2.1 (aux_sym_273 α k (aux_sym_5344 C a.2.2))) x * aux_decl_357 c (aux_sym_5344 C ∘ a.1) x ^ (k - 1)
def aux_sym_5668 (ζ z : ℂ) : Prop := aux_sym_2361 C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.AuxNs199 D α → D.AuxNs199 D β → 0 < M →
  (∀ x x', C.aux_sym_2561 σ u M x x' → ∃ v, C.AuxNs1714 σ (aux_sym_192 D α x) (aux_sym_192 D β x') v) → ∀ x x', C.aux_sym_2561 σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, aux_sym_5344 C i x' = s * σ (aux_sym_5344 C i x) ∧ aux_sym_273 β k (aux_sym_5344 C i) x' = s * σ (aux_sym_273 α k (aux_sym_5344 C i) x)) ∧
    ∀ a, z * aux_sym_1749 C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * aux_sym_1749 C c k α a x)
end
def auxDef_8617 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (_ : AuxStruct68 D), ℕ → Prop) : Prop := ∀ D C c k, AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k → P D C c k
def auxDef_8201 : Prop := auxDef_8617 fun _ C c k => ∃ ζ z, aux_sym_5668 C c k ζ z
def aux_sym_10922 : Prop := auxDef_8617 fun D C c k => ∀ α, D.AuxNs199 D α → ∀ a, aux_sym_1749 C c k α a ∈ D.aux_sym_4913 ∧ ∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ D.X,
  aux_sym_1749 C c k (aux_sym_5088 γ * α) a x = aux_sym_1749 C c k α a x ∧ aux_sym_1749 C c k (α * aux_sym_5088 γ) a x = aux_sym_10665.aux_sym_120 D γ (k * ((c.N + 1) * k + 1)) (aux_sym_1749 C c k α a) x
def auxDef_13919 : Prop := auxDef_8617 fun D C c k => ∀ q α β, aux_sym_4596 D q α → aux_sym_4596 D q β → ∀ x ∈ D.X, (∀ a, aux_sym_1749 C c k α a x = aux_sym_1749 C c k β a x) →
  ∃ δ ∈ D.aux_sym_5807 3, β = aux_sym_5088 δ * α
def aux_sym_3950 : Prop := auxDef_8617 fun D C c k => ∀ ζ z y, aux_sym_5668 C c k ζ z → D.aux_sym_3590 y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : aux_sym_6662 A c.N)
  (τ : aux_sym_10006 D →ₐ[ℂ] A) (e : A) (K : AuxStruct297) (c₀ : ℕ) (t : Fin (C.r 3) → aux_sym_10006 D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = aux_sym_5344 C i) ∧ (∃ I, R.ev (R.aux_sym_9735 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → aux_sym_1601 K (R.aux_sym_5969 (fun i => e * τ (t i)) M ∪ R.aux_sym_5969 (fun f : {f : aux_sym_10006 D // ∃ g a, aux_sym_8996 D q g ∧ aux_sym_192 D g y = y ∧
    f.1 = z • aux_sym_1749 C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def auxDef_13383 : Prop := auxDef_8617 fun D C c k => ∀ ζ z y, aux_sym_5668 C c k ζ z → D.aux_sym_3590 y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  mvpolyPolyCoeffDef_5 p ((q + 2) ^ c₀) ∧ aux_sym_6071 ((c.N + 1) * k + 1) p ∧ ∀ g, aux_sym_4596 D q g → aux_sym_192 D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (aux_sym_1037 (C.θ 3 x)) (n * (z * aux_sym_1749 C c k g a x)) = 0
def auxDef_2005 : Prop := N.aux_sym_8136 → F.aux_sym_3085 → F.aux_sym_3740 → F.linIndepComplexCardDef → aux_sym_10665.subalgebraComplexDef_3 → aux_sym_10665.auxDef_10560 → mvpolyDetComplexDef_4 → aux_sym_5562 → auxDef_12415 → auxDef_3028 → aux_sym_10922 → aux_sym_3950 → auxDef_13383
def auxDef_8482 : Prop := F.aux_sym_3085 → F.auxDef_6035 → aux_sym_298.auxDef_11976 → aux_sym_10665.auxDef_10560 → aux_sym_2902.aux_sym_67 → aux_sym_2902.aux_sym_5976 → aux_sym_2902.aux_sym_7685 → auxDef_11668 → auxDef_768 → auxDef_12415 → auxDef_7493 → auxDef_13169 → auxDef_8201 → aux_sym_10922 → auxDef_13919 → auxDef_13383 →
  ∀ S, auxDef_1514 S
end aux_sym_6671.aux_sym_7103
