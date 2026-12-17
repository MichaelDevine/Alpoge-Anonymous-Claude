import Proofs.Galois.GaloisIntermediateFieldDerivation6
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix14

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.C
open IntermediateField Set GT Module Submodule Filter
open aux_sym_9017 (auxDef_959 auxDef_2564 auxDef_8161 auxDef_2714 submoduleAlgHomDef_10 auxDef_7314 AuxNs6835 AuxStruct153 AuxNs15 aux_sym_6738 aux_sym_1905 derivationDef_50 aux_sym_10287 aux_sym_2744 AuxNs2909 Box AuxNs6869 AuxNs2754 auxDef_3098 AuxNs360 aux_sym_311 ht aux_sym_332 aux_sym_251 aux_sym_81)
open AuxNs2186.P (aux_sym_998 aux_sym_1595)
open aux_sym_10583 (Over)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
open scoped Classical
section aux_sym_4681
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def aux_sym_6930 (m : ℕ) : Submodule k K := span k {g | aux_sym_1905 D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ aux_sym_6930 D μ m
def aux_sym_9404 (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, aux_sym_998 D (fun _ => r) O w (b i) 1})
def AuxNs402 [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ aux_sym_6930 D μ a, f = algebraMap K M g * y ^ a}
def aux_sym_4506 (Θ : K) (O : ValuationSubring K) : Prop := aux_sym_10287 k O ∧ ∀ g, aux_sym_6738 D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def aux_sym_4628 (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, aux_sym_10287 F O → ∀ j, 1 ≤ O.valuation (f j) →
  aux_sym_998 D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → aux_sym_6738 D O m (f j * Θ ^ m) 1)
def aux_sym_6083 (h : σ → K) : K := aux_sym_7980 D h / ∏ i, h i
def aux_sym_2428 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), aux_sym_7980 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * aux_sym_6083 D h / Θ) ^ m ∈ A
def auxDef_10009 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ aux_sym_2428 D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, aux_sym_251 k x ^ (c + e) ≤ aux_sym_251 k (X ^ c) * aux_sym_251 k x ^ e
structure aux_sym_8442 {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, aux_sym_7980 D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * aux_sym_6083 D v / Θ ∈ Ψ c' (r * d) → g * aux_sym_6083 D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def aux_sym_929 : Prop := ∃ T : Finset K, ∀ O, aux_sym_10287 k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def aux_sym_2733 (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := aux_sym_2744 k O u i ∧ AuxNs2909 O (u i) ∧ aux_sym_1595 k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → aux_sym_2744 k O' u i → O' = O
end aux_sym_4681
def auxDef_3007 (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := AuxNs6835 fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, AuxStruct153 (k := k) z D →
  adjoin K {y} = ⊤ → AuxStruct153 (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def auxDef_4654 (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → AuxStruct153 (k := k) u E → aux_sym_2744 k O u i → AuxNs2909 O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → AuxStruct153 (k := k) w Δ → p L S σ τ O φ u i E Δ
def AuxNs173 (v : Prop) (n B : ℕ) : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k] μ l, AuxNs15 aux_sym_7787 k → (v → AuxNs360 k K) → card σ = n → (∀ O, 0 < μ O) → aux_sym_929 k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def auxDef_8799 : Prop := auxDef_8161 fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ aux_sym_6930 D μ m ↔ aux_sym_1905 D μ m (fun _ => 1) g) ∧ (aux_sym_929 k μ → (aux_sym_6930 D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ aux_sym_6930 D μ m, derivationDef_50 D m g) ∧
    (0 < m → aux_sym_6930 D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ aux_sym_6930 D μ m, ∃ g' ∈ aux_sym_6930 D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, aux_sym_929 k (aux_sym_9404 D w b) ∧ ((∀ i, derivationDef_50 D w (b i)) → ∀ i, b i ∈ aux_sym_6930 D (aux_sym_9404 D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', AuxStruct153 (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, aux_sym_10287 F O → ∀ m g γ, aux_sym_6738 D' O m (g * c ^ m) γ ↔ aux_sym_6738 D O m g γ
def auxDef_7226 : Prop := ∀ n B, AuxNs173 True n B → AuxNs173 False n B
def auxDef_5469 : Prop := auxDef_2714 fun k F _ K _ _ _ _ _ _ _ _ j => AuxNs360 k K → aux_sym_311 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', AuxStruct153 (k := k) z D → AuxStruct153 (k := F) (j ∘ z) D' →
  (∀ μ m, aux_sym_929 k μ → aux_sym_6930 D' (pull μ j.toRingHom) m = span F (j '' aux_sym_6930 D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ aux_sym_6930 D' μ' w) →
    (∀ i, derivationDef_50 D w (b i)) ∧ ∀ m, ∀ g ∈ aux_sym_6930 D (aux_sym_9404 D w b) m, j g ∈ aux_sym_6930 D' μ' m
def auxDef_12463 : Prop := auxDef_3007 fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, aux_sym_4506 E (y ^ 2)⁻¹ O) ∧ AuxNs2909 I y⁻¹ ∧
  ∀ c f, f ∈ AuxNs402 D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def algHomDef_21 : Prop := auxDef_3007 fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, derivationDef_50 D w g → ∀ O, aux_sym_10287 k O → (∃ a, algebraMap K M a ∉ O) → aux_sym_998 E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, derivationDef_50 D w (b i)) → (∀ j, g j ∈ aux_sym_6930 D (aux_sym_9404 D w b) m) →
    aux_sym_4628 E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def submoduleAlgHomDef_3 : Prop := auxDef_4654 aux_sym_7787 fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, aux_sym_4506 E Θ U) → AuxNs2909 I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ aux_sym_81 φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    aux_sym_8442 Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = aux_sym_81 φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def auxDef_14011 : Prop := auxDef_7314 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  aux_sym_8442 Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → auxDef_10009 D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → AuxNs2754 (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def auxDef_11313 : Prop := auxDef_8161 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → aux_sym_4628 D F Θ b m f → ∀ O : ValuationSubring K, Over F O → aux_sym_2428 D Θ b m f O
def auxDef_10035 : Prop := auxDef_8161 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → aux_sym_2428 D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), auxDef_10009 D Θ b m f x
def auxDef_5044 (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := auxDef_3007 fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra aux_sym_7787 k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], AuxNs15 aux_sym_7787 k → AuxNs360 k K → (∀ O, 0 < μ O) → aux_sym_929 k μ → Lw D μ l → p k K M σ F D μ y E
def auxDef_4962 : Prop := auxDef_3007 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, aux_sym_929 k μ → Lw D μ l → (∀ c c', (AuxNs402 D μ y c).FG ∧ AuxNs402 D μ y c * AuxNs402 D μ y c' ≤ AuxNs402 D μ y (c + c')) ∧ ∃ J > 0,
  auxDef_3098 k (AuxNs402 D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (AuxNs402 D μ y (2 * l * J) ^ i :)
def algHomDef_81 : Prop := auxDef_5044 fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (AuxNs402 D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (AuxNs402 D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ AuxNs402 D μ y w) → aux_sym_4628 E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (AuxNs402 D μ y ((lam + 1) * m * W * J + w') : Set M)

def auxDef_6711 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), aux_sym_929 k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, aux_sym_6279 k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, aux_sym_998 D μ O m g 1) → g ∈ aux_sym_6930 D μ m
def finsetDef_190 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), aux_sym_2744 k O u i → AuxNs2909 O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, aux_sym_2733 k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, aux_sym_6279 k x σ O c}.Finite
def auxDef_3777 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), aux_sym_929 k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ aux_sym_2733 k A u i O ∧ T O ⊆ A ∧
    (∀ U, aux_sym_10287 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ aux_sym_1905 D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (aux_sym_7980 D u) ^ m
def finsetDef_356 : Prop := ∀ (k : Type) [Field k] [CharZero k], auxDef_4654 k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, aux_sym_2733 k A u i O → aux_sym_929 k μ → (∀ U, aux_sym_10287 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  aux_sym_1905 E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, aux_sym_10287 k U → aux_sym_998 E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → aux_sym_6738 E U 1 (u i)⁻¹ 1)) ∧ ∃ h, derivationDef_50 Δ m (φ ⟨u i ^ m * g, h⟩)
def aux_sym_4713 {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := aux_sym_81 φ ((π ^ m * ·) '' aux_sym_6930 E μ m)
def ringHomAlgHomDef_69 : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, AuxNs2909 O π → AuxNs2909 O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def auxDef_10730 : Prop := ∀ (k : Type) [Field k] [Algebra aux_sym_7787 k], auxDef_4654 k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, AuxNs15 aux_sym_7787 k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ aux_sym_4713 φ (u i) E μ w ∧ derivationDef_50 Δ w (b j)) → auxDef_3098 k (range b) → (∃ c ≠ 0, c ∈ aux_sym_4713 φ (u i) E μ (w + 1)) → (∀ j, g j ∈ aux_sym_6930 Δ (aux_sym_9404 Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ aux_sym_251 k g ^ J, c * p ∈ aux_sym_4713 φ (u i) E μ (a + m * J)
def AuxNs3713 : Prop := ∀ (k : Type) [Field k] [Algebra aux_sym_7787 k], auxDef_4654 k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, AuxNs15 aux_sym_7787 k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ aux_sym_4713 φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ aux_sym_4713 φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ aux_sym_4713 φ (u i) E μ ((card τ + 3) * m + 1)
def cardDef : Prop := ∀ d B, AuxNs173 False d B → auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k] (Θ : K) (b : Option σ → K), ∀ w > 0, AuxNs15 aux_sym_7787 k → card σ = d + 1 → Θ ≠ 0 → (∀ o, derivationDef_50 D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ aux_sym_4628 D k Θ b m f

def auxDef_11671 : Prop := auxDef_5044 fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, AuxNs173 False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ AuxNs402 D μ y w) ∧ IsTranscendenceBasis F f ∧ aux_sym_4628 E F (y ^ 2)⁻¹ b m f
def sumDef_68 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def auxDef_7142 : Prop := auxDef_3007 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (AuxNs402 D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def auxDef_8112 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def aux_sym_605 : Prop := auxDef_5044 fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, AuxNs360 F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → AuxNs173 False d' B) → 0 < w → w ≤ t * N →
  Box k F (AuxNs402 D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def aux_sym_10149 {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * aux_sym_332 E ((U ^ i :) : Set K)
def auxDef_8106 : Prop := submoduleAlgHomDef_10 fun _ _ _ _ _ _ τ U => ∀ T, AuxNs6869 τ U T → aux_sym_10149 U T
def intermediateFieldSubmoduleDef : Prop := auxDef_959 fun k K _ _ _ => AuxNs15 k K → AuxNs360 k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → auxDef_3098 k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  AuxNs360 F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, aux_sym_10149 (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def auxDef_1838 : Prop := auxDef_959 fun k K _ _ _ => AuxNs15 k K → AuxNs360 k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → auxDef_3098 k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), AuxNs360 F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def finsetProdDef_31 : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, AuxNs173 False d (b d)) → AuxNs173 True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def auxDef_12427 : Prop := ∀ n, AuxNs173 False n (2 ^ 2 ^ (n + 10))
def cardDef_9 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k] μ l, AuxNs15 aux_sym_7787 k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, auxDef_3098 k (aux_sym_6930 D μ m : Set K)
def aux_sym_6501 : Prop := AuxNs6091.AuxNs1888
def aux_sym_6776 : Prop := AuxNs6091.AuxNs1888 → AuxNs6091.auxDef_5693
def aux_sym_9778 : Prop := aux_sym_9017.AuxNs8 → AuxNs6091.AuxNs1888 → AuxNs6091.auxDef_3283
end AuxNs2186.C
