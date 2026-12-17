import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly24

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open aux_sym_9017 (AuxStruct153 AuxStruct77 aux_sym_7939 auxDef_959 auxDef_8161 auxDef_8165 AuxNs6835)
open aux_sym_4033.aux_sym_7037 (Val auxDef_11332 aux_sym_9507 aux_sym_311 AuxNs153 AuxNs2555 aux_sym_211 aux_sym_7269 aux_sym_7783)
open aux_sym_10583 (aux_sym_407)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open aux_sym_4970.AuxStruct245
section aux_sym_4681
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def aux_sym_9593 (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ aux_sym_311 E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, aux_sym_211 (u j) (v j) ≠ 0 ∧ ∀ i, AuxNs153 b τ (u j i) fun a => v j a i) ∧ AuxNs2555 b (fun _ : Unit => (0 : L)) (fun j => aux_sym_7269 (aux_sym_211 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def AuxNs5666 (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ aux_sym_9593 (E b) b m τ u f
def aux_sym_5109 (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), aux_sym_9593 E b m τ u f ∧ auxDef_11332 n y f ∧ ∀ i, auxDef_11332 n y (τ i) ∧ ∀ j, auxDef_11332 n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def aux_sym_283 (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def AuxNs6116 [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ AuxStruct153 (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * aux_sym_7980 D u ^ m
def aux_sym_2554 [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, aux_sym_9507 n y (a w)) ∧ P = aux_decl_339 a
def aux_sym_5800 (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, aux_sym_9507 n y (a l)) ∧ (∀ o, aux_sym_9507 n y (q o) ∧ auxDef_11332 n (Sum.elim a η) (η' o)) ∧ (∀ o, auxDef_11332 n (Sum.elim a η') (η o)) ∧ aux_sym_2554 n y χ ∧ aux_sym_2554 n y A ∧ aux_sym_2554 n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', AuxNs153 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def aux_sym_10496 (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, aux_sym_9507 C (Sum.elim κ (η ∘ .inr)) (η o) ∧ auxDef_11332 C (Sum.elim κ ξ) (η o)) ∧ ∀ o, auxDef_11332 C (Sum.elim κ η) (f o)
def AuxStruct21 (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, aux_sym_2554 n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, aux_sym_5800 n y η m (f o)) ∨
  (∃ P, aux_sym_2554 n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (aux_sym_283 N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (aux_sym_283 N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ aux_sym_5109 (R n b - 1) b n (pre e n)
def auxDef_8242 (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def AuxNs297 (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def aux_sym_9090 (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ aux_sym_10496 m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ AuxNs6116 k (η ∘ .inr) m (f o)
end aux_sym_4681
def auxDef_6830 (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def computableDef_140 : Prop := ∀ E, Computable E → ∃ R, auxDef_8242 E R
def auxDef_9543 : Prop := auxDef_6830 fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (auxDef_11332 b y t → auxDef_11332 b' z t) ∧
    (aux_sym_9507 b y t → aux_sym_9507 b' z t) ∧ ∀ v, AuxNs153 b y t v → ∃ v', v' ∘ s = v ∧ AuxNs153 b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, auxDef_11332 n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, aux_sym_9507 n (Sum.elim y (pre e n)) t)
def auxDef_12418 : Prop := ∀ E, auxDef_6830 fun K _ _ => auxDef_6830 fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → AuxNs5666 Ω E → AuxNs5666 K E
def aux_sym_9037 : Prop := ∃ E, Computable E ∧ AuxNs5666 ℚ E
def aux_sym_2594 : Prop := ∀ E, auxDef_6830 fun W _ _ => auxDef_13048 ℚ W → AuxNs5666 W E → Algebra.IsAlgebraic ℚ W
def auxDef_13312 : Prop := ∀ E, auxDef_6830 fun Ω _ _ => auxDef_6830 fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, aux_sym_5109 (E b) b n (pre (φ ∘ e) n) → ¬ AuxNs5666 Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ AuxNs5666 Ω E → ∃ b, ∀ᶠ n in atTop, aux_sym_5109 (E b) b n (pre (φ ∘ e) n))
def intermediateFieldSubmoduleDef_3 : Prop := ∀ E, AuxNs6835 fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → AuxNs5666 Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ aux_sym_407 F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ aux_sym_407 F ξ ≤ aux_sym_407 F x ∧ P ∉ aux_sym_407 F x) → ∀ W : IntermediateField F L, auxDef_13048 F W → W = ⊥

def auxDef_11003 : Prop := auxDef_959 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ aux_sym_407 k η, Irreducible χ → aux_sym_407 k η = Ideal.span {χ}) ∧ (aux_sym_407 k η ≠ ⊥ → ∃ χ ∈ aux_sym_407 k η, Irreducible χ)
def auxDef_8046 : Prop := auxDef_8161 fun k _ _ _ _ _ _ _ u D => ∀ m f, AuxNs6116 k u m f → ¬ AuxStruct77 D m (fun _ => 1) f
def auxDef_6416 : Prop := auxDef_8161 fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ AuxStruct77 D m (fun _ => 1) f → AuxNs6116 k u m f
def AuxStruct134 : Prop := aux_sym_9017.auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → aux_sym_9017.aux_sym_311 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, AuxNs6116 k u m f → AuxNs6116 F (j ∘ u) m (j f)
def auxDef_5044 (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def mvpolyAlgHomComplexDef_6 : Prop := auxDef_5044 fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, aux_sym_9507 n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), aux_sym_2554 n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, aux_sym_2554 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def algHomDef_225 : Prop := auxDef_5044 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  aux_sym_5800 n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → AuxNs6116 k (η ∘ .inr) m f
def algHomEventuallyFilterDef : Prop := auxDef_5044 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  AuxNs6116 k (η ∘ .inr) m f → ∀ᶠ n in atTop, aux_sym_5800 n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def auxDef_3761 : Prop := aux_sym_7783 fun σ C => auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  aux_sym_9017.AuxStruct27.AuxNs200 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → AuxNs297 k C fun i => aeval ξ (a i) / aeval ξ b
def auxDef_14138 : Prop := aux_sym_7783 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, auxDef_8161 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ aux_sym_9017.aux_sym_251 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, AuxStruct77 D m (fun O => aux_sym_9017.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def auxDef_8773 : Prop := aux_sym_7783 fun σ C => σ ≤ C ∧ auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), aux_sym_9017.AuxStruct27.AuxNs200 σ X → AuxNs4911 σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    aux_sym_9090 m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def auxDef_12068 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), aux_sym_4937 Γ E → aux_sym_4937 Γ b → aux_sym_4937 Γ n → aux_sym_3583 Γ y → aux_sym_4950 Γ fun a => aux_sym_5109 (E a) (b a) (n a) (y a)
def complexDef_249 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, aux_sym_4937 Γ n → aux_sym_4937 Γ m → aux_sym_4937 Γ s → aux_sym_4937 Γ r → aux_sym_3583 Γ y → aux_sym_3583 Γ η → aux_sym_2464 Γ f →
  aux_sym_4950 Γ fun a => aux_sym_5800 (n a) (y a) (η a) (m a) (f a)
def complexComputableDef : Prop := ∀ (Γ : AuxStruct232) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → aux_sym_4937 Γ n → aux_sym_4937 Γ m → aux_sym_4937 Γ C → aux_sym_4937 Γ N → aux_sym_4937 Γ s → aux_sym_4937 Γ r →
  aux_sym_3583 Γ κ → aux_sym_3583 Γ e → aux_sym_3583 Γ ξ → aux_sym_3583 Γ η → aux_sym_3583 Γ f → aux_sym_4950 Γ fun a => aux_sym_10496 (m a) (κ a) (ξ a) (η a) (f a) → AuxStruct21 R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def complexDef_148 (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, aux_sym_10496 m κ ξ η f → P (m + C + N + s + r) fun R n => AuxStruct21 R n m κ e ξ η f
def aux_sym_3882 : Prop := ∀ E R, auxDef_8242 E R → complexDef_148 fun _ O => ∃ n, O R n
def aux_sym_5635 : Prop := ∀ E R, auxDef_8242 E R → aux_sym_7783 fun σ c => complexDef_148 fun s O => s ≤ σ → ∃ n ≤ c, O R n
def auxDef_13119 : Prop := aux_sym_3882 → aux_sym_5635

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := aux_sym_7783 fun σ c => auxDef_8165 fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → aux_sym_9090 m κ ξ j η f → auxDef_6830 fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), aux_sym_7939 ℚ Ω → (∀ i, aux_sym_407 k ξ ≤ aux_sym_407 k (aux_sym_283 N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ aux_sym_407 k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (aux_sym_283 N κ (ρ ∘ e) i) P = 0
def auxDef_12220 : Prop := aux_sym_5635 → Core fun L _ => Nonempty (L →+* ℂ)
def ringHomComplexDef_38 : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def auxDef_6280 : Prop := auxDef_8773 → (Core fun _ _ => True) → auxDef_122
def mvpolyEvalDef_33 : Prop := auxDef_8165 fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → AuxNs4911 σ {x | eval x F = 0}
def auxDef_10406 : Prop := aux_sym_7783 fun σ B => auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), aux_sym_9017.AuxStruct27.AuxNs200 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ aux_sym_9017.AuxStruct27.AuxNs200 B Z
def auxDef_10081 : Prop := auxDef_10406 → auxDef_122 → aux_sym_280 ∧ AuxNs20
theorem aux_decl_21 (aux_sym_10990 : auxDef_8773) (qc : aux_sym_3882) (qs : auxDef_13119) (snd : auxDef_12220) (aux_sym_5995 : ringHomComplexDef_38) (top : auxDef_6280) (aux_sym_3988 : mvpolyEvalDef_33) (cmp : auxDef_10406) (aux_sym_5928 : auxDef_10081) : AuxNs305 :=
  have u := top aux_sym_10990 (aux_sym_5995 (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ aux_sym_3988 k N σ δ F n l d o s)⟩, aux_sym_5928 cmp u⟩
end AuxNs2186
