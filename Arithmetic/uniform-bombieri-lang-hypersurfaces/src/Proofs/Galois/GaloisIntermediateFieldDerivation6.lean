import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly115
import Proofs.Galois.GaloisIntermediateFieldDerivation7
import Proofs.IntermediateField.IntermediateFieldAlgHom5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.P
open MvPolynomial IntermediateField Set GT Module
open aux_sym_9017 (auxDef_8161 AuxNs6835 AuxStruct153 AuxNs15 AuxStruct77 aux_sym_1905 aux_sym_4644 Box auxDef_3098 AuxNs360 aux_sym_311 ht aux_sym_332)
open aux_sym_4033.aux_sym_7037 (aux_sym_7783)
open aux_sym_10583 (Over)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def aux_sym_10910 [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ aux_sym_4644 D m}
variable (k N)
def aux_sym_10140 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), AuxStruct153 (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), AuxStruct77 D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end aux_sym_4681
def auxDef_10322 (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := AuxNs6835 fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def AuxNs1431 (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  auxDef_10322 fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, AuxStruct153 (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def auxDef_3514 : Prop := AuxNs1431 fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, AuxStruct153 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  aux_sym_1905 D₀ μ m (fun O => ht x O ^ c) g ↔ AuxStruct77 D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def traceAlgHomDef : Prop := AuxNs1431 fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ aux_sym_4644 D m, Algebra.trace K N g ∈ aux_sym_10910 K D m) ∧ (aux_sym_10910 K D m).FG ∧ (∀ j > 0, aux_sym_10140 k K N m → aux_sym_10140 k K N (j * m)) ∧
  (aux_sym_10140 k K N m ↔ aux_sym_10910 K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ aux_sym_10910 K D m, ∃ g' ∈ aux_sym_10910 K D m, a = g / g'}) K)) ∧
    (auxDef_13048 k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), AuxStruct77 D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def algHomDef_141 : Prop := AuxNs1431 fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra aux_sym_7787 k] lam W, AuxNs15 aux_sym_7787 k →
  AuxNs360 k N → 0 < W → Box k F (aux_sym_10910 K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → aux_sym_10140 k K N (lam + 1)) ∧ (auxDef_13048 k N → ∀ m > 0, ∀ d : ℕ, aux_sym_10140 F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ aux_sym_332 F (aux_sym_10910 K D ((lam + 1) * m * W * J + w) : Set K))
def aux_sym_7169 (v : Prop) (n m : ℕ) : Prop := auxDef_10322 fun k K N _ _ _ _ _ _ => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → (v → AuxNs360 k N) → Algebra.trdeg k N = n → auxDef_13048 k N → aux_sym_10140 k K N m
def auxDef_5086 : Prop := ∀ n m, aux_sym_7169 True n m → aux_sym_7169 False n m
def finrankCardDef_2 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, aux_sym_7169 True d m) → AuxNs1431 fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k N → auxDef_13048 k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (aux_sym_10910 K D w) → ∃ l > 0, l ≤ C n m * μ ∧ aux_sym_10140 k K N l
def cardDef_76 : Prop := auxDef_8161 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra aux_sym_7787 k] μ, AuxNs15 aux_sym_7787 k → (∀ O, 0 < μ O) → ∀ l > 0, aux_decl_349 D μ z l 0 ≠ ⊥ → aux_sym_4774 D μ (card σ + 1) z
def auxDef_9806 : Prop := aux_sym_7783 fun s a => auxDef_8161 fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → aux_sym_1905 D μ l (fun O => (ht z O)⁻¹) u → aux_sym_4774 D μ s z →
  (∀ j > 0, (aux_decl_349 D μ z (l * j) 0).FG ∧ finrank k (aux_decl_349 D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def galoisIntermediateFieldDerivationDef : Prop := AuxNs1431 fun k K N σ _ _ _ _ _ _ _ _ z D => AuxNs360 k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), aux_sym_311 F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, aux_sym_10140 F K' L m ↔ aux_sym_10140 k K N m) ∧ ∀ D' : σ → Derivation F L L, AuxStruct153 (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (aux_sym_10910 K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' aux_sym_10910 K D m) ∧ (auxDef_3098 F (aux_sym_10910 K' D' m : Set K') ↔ auxDef_3098 k (aux_sym_10910 K D m : Set K))
def auxDef_7942 : Prop := aux_sym_7783 fun s B => auxDef_10322 fun k K N _ _ _ _ _ _ => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  AuxStruct153 (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    AuxStruct77 D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (aux_sym_10910 K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def AuxNs4880 : Prop := aux_sym_7783 fun n m => 0 < m ∧ aux_sym_7169 True n m
def galoisIntermediateFieldAlgHomDef_2 : Prop := auxDef_10322 fun k K N _ _ _ _ _ _ => ∀ [Algebra aux_sym_7787 k] [Algebra aux_sym_7787 N] [IsScalarTower aux_sym_7787 k N], AuxNs15 k N → AuxNs360 k N → ∃ (k₁ : IntermediateField aux_sym_7787 k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), AuxNs15 aux_sym_7787 k₁ ∧ AuxNs15 k₁ N₁ ∧ AuxNs360 k₁ N₁ ∧ aux_sym_311 k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def aux_sym_9859 : Prop := AuxNs4880 → AuxNs123
def aux_sym_9778 : Prop := aux_sym_9017.AuxNs8 → AuxNs123 → auxDef_3283
end AuxNs2186.P
