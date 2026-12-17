import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation18
import Proofs.NumberField.NumberFieldMvpolyFinrank53
import Proofs.Galois.GaloisIntermediateFieldNumberField17

noncomputable section

open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037
open Filter hiding map

namespace aux_sym_7646.E

section aux_sym_8238
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def AuxStruct101 (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def auxDef_76 (Z : Set L) (b : ℕ) (H : J → aux_sym_123 N L) (f : aux_sym_123 N L) : Prop := ∃ q : J → aux_sym_123 N L, (∀ j, AuxStruct101 Z b (q j)) ∧ f = ∑ j, q j * H j

def aux_sym_10420 (c : ℕ) (G : J → aux_sym_123 N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → aux_sym_123 N L := Sum.elim G fun u => aux_sym_14 G u.1 u.2

def aux_sym_6188 (y : ι → L) : Set L := insert 0 (Set.range y)

def aux_sym_2944 (F : aux_sym_6570 s N L) (z : aux_sym_384 s N → L) : aux_sym_123 N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def aux_sym_3628 (G : J → aux_sym_123 N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def mvpolyMatrixDetDef_33 (n a b e : ℕ) (G : J → aux_sym_123 N L) : Prop := ∃ γ : aux_decl_973 N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, aux_sym_3628 G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def evalProdDef_2 (c d e : ℕ) (G : J → aux_sym_123 N L) : Prop := ∀ x, aux_sym_3628 G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (aux_sym_14 G ι κ) ≠ 0 ∧ ∀ j, auxDef_76 Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def evalSumDef (d e : ℕ) (G : J → aux_sym_123 N L) : Prop := (∀ l : Fin N → L, (∀ x, aux_sym_3628 G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → aux_sym_123 N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, aux_sym_3628 G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, aux_sym_3628 G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : aux_sym_123 N L, f.IsHomogeneous d → (∀ x, aux_sym_3628 G x → eval x f = 0) → auxDef_76 Set.univ 0 G f

def aux_sym_49 (n d a b e : ℕ) (G : Fin (s + 1) → aux_sym_123 N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, mvpolyMatrixSumDef_6 Y (aux_sym_3187 G) = 0 → Y = 0) ∧ evalProdDef_2 (N - (n + 1)) d e G ∧ evalSumDef d e G ∧
    ((∀ l, auxDef_76 Set.univ e (aux_sym_10420 (N - (n + 1)) G) (X l ^ e)) → mvpolyMatrixDetDef_33 n a b e G)

def matrixCoeffEvalDef (Z : Set L) (c e : ℕ) (F : aux_sym_6570 s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → aux_sym_384 s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (mvpolyMatrixSumDef_6 Y F) = Y u.1 u.2) ∧
      ∀ l, auxDef_76 Z e (aux_sym_10420 c fun t => aux_sym_2944 F (z t)) (X l ^ e)

def sumDef_141 (Z : Set L) (n a b e e' : ℕ) (G : J → aux_sym_123 N L) (γ : aux_decl_973 N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ AuxStruct101 Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → aux_sym_123 N L,
      (∀ u, AuxStruct101 Z e (h u) ∧ ∀ j, auxDef_76 Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, auxDef_76 Z e G (X l ^ k - ∑ u, h u * aux_sym_14 G u.1 u.2)) ∧
    (∃ k ≤ e, auxDef_76 Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, auxDef_76 Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def aux_sym_87 (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def matrixEvalDef (Z : Set L) (e : ℕ) (G : J → aux_sym_123 N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, aux_sym_87 Z e (P i j) ∧ aux_sym_87 Z e (P' i j)

def auxDef_6866 (n a b e : ℕ) (G : J → aux_sym_123 N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ aux_sym_7037.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, sumDef_141 {t | aux_sym_7037.Val e y (u * t)} n a b e e' G γ) ∧ matrixEvalDef {t | aux_sym_7037.Val e y (u * t)} e G

def AuxNs3684 (e : ℕ) (F : aux_sym_6570 s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, aux_sym_9507 e y (g i j)) ∧ ∀ α, aux_sym_9507 e τ ((aux_sym_6299 g F).coeff α)

open Classical in
def aux_decl_695 (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def auxDef_6053 (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def optionSumDef (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    aux_sym_7037.aux_sym_311 E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, auxDef_11332 e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ auxDef_11332 e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ auxDef_11332 e y (z l) ∧ aux_sym_7037.AuxNs153 e ξ (z l) (v l) ∧ ∀ h a, auxDef_11332 e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    AuxNs2555 e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    AuxNs2555 e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => auxDef_6053 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end aux_sym_8238

def idealRingHomAevalDef_2 : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (aux_sym_123 N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → aux_sym_123 N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : aux_sym_123 (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → aux_sym_123 N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, aux_sym_7508 I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def intermediateFieldAevalDef : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → aux_sym_123 N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (aux_sym_14 G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def auxDef_2715 (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → aux_sym_123 N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → aux_sym_123 N k), (∀ j, (G j).IsHomogeneous d) →
    AuxNs6188 n d a b (aux_decl_279 (gen G)) → Q N n a b k J G

def AuxNs88 : Prop := auxDef_2715 fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ aux_sym_305 (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (aux_sym_14 G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def AuxNs345 : Prop := auxDef_2715 fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (aux_sym_10420 (N - (n + 1)) G)) →
  ∃ γ, AuxNs3658 n a b e (gen G) γ

def auxDef_13248 (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → aux_sym_123 N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → aux_sym_123 N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def auxDef_12058 : Prop := auxDef_13248 fun _ d _ _ _ _ G => ∀ c, ringHomEvalDef_3 c G ↔ ∀ e, evalProdDef_2 c d e G

def submoduleDef_90 : Prop := auxDef_13248 fun _ d k _ _ _ G => ∀ c, ringHomEvalDef_3 c G → ((∀ e, evalSumDef d e G) ↔ AuxNs4866 (gen G) ∧
  mvpolyIdealDef_45 (aux_decl_279 (gen G)) ∧ ∀ f ∈ aux_decl_279 (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def auxDef_10983 : Prop := auxDef_13248 fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → ringHomEvalDef_3 (N - (n + 1)) G →
  (mvpolyMatrixDetDef_33 n a b e G ↔ ∃ γ, AuxNs3658 n a b e (gen G) γ)

def complexDef_376 : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → aux_sym_123 N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (AuxNs2921 n d a b (aux_sym_3187 G) ↔ ∀ e, aux_sym_49 n d a b e G)

def ringHomDef_69 : Prop := aux_sym_7783 fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → aux_sym_123 N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ aux_sym_7508 (gen G) φ x) →
    ∀ e ≥ c, ∀ f : aux_sym_123 N k, f.IsHomogeneous e → f ∈ gen G

def ringHomDef_137 : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : aux_sym_6570 s N K), auxDef_4469 d F →
  (∀ Z, matrixCoeffEvalDef Z c e F → matrixCoeffEvalDef (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    matrixCoeffEvalDef Z c e (map φ F) → AuxNs6688 c d O F

def ringHomDef_79 : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → aux_sym_123 N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (matrixEvalDef Z e (aux_sym_10091 ι G) → AuxNs4866 (gen G)) ∧ ∀ γ, n + 1 ≤ N → sumDef_141 Z n a b e e' (aux_sym_10091 ι G) γ →
    ringHomEvalDef_3 (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ AuxNs3658 n a b e' (gen G) γ₀

def ringHomEventuallyFilterDef : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → aux_sym_123 N K), n + 1 ≤ N →
  auxDef_2101 n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : aux_decl_973 N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → sumDef_141 Z n a b e e' (aux_sym_10091 φ G) fun l S => map φ (γ l S)

end aux_sym_7646.E
