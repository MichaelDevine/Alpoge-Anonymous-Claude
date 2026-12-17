import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldMod4
import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation19

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField Set GT Module
open aux_sym_9017 (auxDef_959 auxDef_8165 auxDef_2564 auxDef_8161 AuxStruct153 AuxNs15 aux_sym_6738 AuxStruct77 aux_sym_2744 AuxNs2909 AuxNs5301 aux_sym_4644 AuxNs34 AuxNs360 ht submoduleIInfDef_3)
open aux_sym_4033.aux_sym_7037 (aux_sym_7783)
open aux_sym_10583 (aux_sym_407 Over)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
open aux_sym_4970.AuxStruct245
section aux_sym_4681
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def aux_sym_3127 (ξ : ι → K) : Prop := ∀ q : ι → k, aux_sym_407 k ξ ≤ aux_sym_407 k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ aux_sym_407 k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def aux_sym_10453 (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ aux_sym_3127 k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def aux_sym_8272 (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ aux_sym_407 k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def aux_sym_4167 (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', AuxStruct153 (k := k) y D' ∧ ∀ a, AuxNs5301 (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def aux_sym_7121 (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ AuxStruct77 D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (aux_sym_4644 D (l * b)) ≤ (s * b) ^ card σ
def aux_sym_4774 (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, AuxStruct77 D m (fun O => ht x O ^ c) g
def aux_decl_973 (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ aux_sym_4644 D (l * j), aux_sym_6738 D O (l * j) t (O.valuation π ^ j)
end aux_sym_4681
def auxDef_13530 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  auxDef_8161 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → aux_sym_10453 k σ x → AuxNs297 k s x → aux_sym_7121 D s l x u → aux_sym_4774 D s x → p k K σ D M x l
def auxDef_3007 (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def auxDef_6595 : Prop := auxDef_3007 fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → aux_sym_3127 k σ ξ
def auxDef_6107 : Prop := auxDef_3007 fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → aux_sym_3127 k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), aux_sym_8272 k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def auxDef_3328 : Prop := auxDef_3007 fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, aux_sym_8272 k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  aux_sym_2744 k O u i → (∀ j ≠ i, u j ∈ range ξ) → aux_sym_4167 k O (ξ ∘ J)
def auxDef_5481 : Prop := auxDef_3007 fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), aux_sym_2744 k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def mvpolyAevalDef_88 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → aux_sym_4167 k O y → aux_sym_7980 D y ≠ 0 ∧ (∀ m g γ, aux_sym_6738 D O m g γ ↔ O.valuation g ≤ γ * O.valuation (aux_sym_7980 D y) ^ m) ∧
  ∀ π, AuxNs2909 O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def auxDef_5028 : Prop := auxDef_3007 fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → aux_sym_10453 k σ x → (∀ O b, aux_sym_6279 k x σ O b → ∃ J : σ → ι, aux_sym_4167 k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, aux_sym_6279 k x σ O b → aux_sym_6738 D O m g 1) → g ∈ aux_sym_4644 D m
def aux_sym_5292 (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def mvpolyComplexDef_9 : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, aux_sym_5292 b P
def mvpolyComplexDef_24 : Prop := ∀ (Γ : AuxStruct232) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), aux_sym_4937 Γ b → aux_sym_4937 Γ n → aux_sym_3715 Γ P → aux_sym_4950 Γ fun a => Irreducible (P a) → aux_sym_5292 (b a) (P a)
def aux_sym_1501 : Prop := aux_sym_7783 fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, aux_sym_5292 b P
def auxDef_12126 : Prop := mvpolyComplexDef_9 → mvpolyComplexDef_24 → aux_sym_1501
def idealComplexAevalDef : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, aux_sym_407 ℂ z = Ideal.span {P} → aux_sym_5292 b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); aux_sym_10453 ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def AuxNs539 : Prop := aux_sym_7783 fun s a => auxDef_8161 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), aux_sym_7121 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ aux_sym_4644 D (l * j), ∀ t' ∈ aux_sym_4644 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def auxDef_9132 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := aux_sym_7980 D fun a => x (J a) / x b
  1 ∈ range x → aux_sym_6279 k x σ O b → (aux_sym_4167 k O fun a => x (J a) / x b) → AuxNs2909 O π → AuxStruct77 D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', AuxStruct77 D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def auxDef_424 : Prop := aux_sym_7783 fun s e => auxDef_13530 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, aux_sym_6279 k x σ O b → (aux_sym_4167 k O fun a => x (J a) / x b) → AuxNs2909 O π → aux_decl_973 D (l * (2 * s + 1)) O π ∨
  ∃ g, AuxStruct77 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (aux_sym_7980 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def auxDef_4593 : Prop := aux_sym_7783 fun s B => auxDef_13530 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, aux_sym_9017.aux_sym_251 k U = submoduleIInfDef_3 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ aux_sym_9017.aux_sym_251 k x ^ B
def auxDef_10392 : Prop := ∀ s, auxDef_13530 s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, aux_sym_6279 k x σ O b → AuxNs2909 O π → aux_decl_973 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def auxDef_11668 : Prop := aux_sym_7783 fun s B => auxDef_13530 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def auxDef_2713 : Prop := aux_sym_5197 → auxDef_424 → auxDef_4593 → auxDef_10392 → auxDef_11668

def aux_sym_4240 (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], AuxNs360 k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → AuxStruct153 (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → aux_sym_7121 D s l z u → (v → aux_sym_4774 D (n + 1) z) → l ≤ B
def complexDef_42 : Prop := aux_sym_7783 fun s B => aux_sym_4240 s B True ℂ
def auxDef_7942 : Prop := aux_sym_7783 fun s B => ∀ (k : Type) [Field k] [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → aux_sym_4240 s B False k
def auxDef_8787 : Prop := aux_sym_1501 → idealComplexAevalDef → auxDef_11668 → complexDef_42
def cardDef_34 : Prop := auxDef_8161 fun k _ σ _ _ _ _ _ z D => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → ∀ l > 0, aux_sym_4644 D l ≠ ⊥ → aux_sym_4774 D (card σ + 1) z
def auxDef_3458 : Prop := cardDef_34 → complexDef_42 → auxDef_7942
def aux_sym_10576 (n m : ℕ) : Prop := auxDef_959 fun k K _ _ _ => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K → Algebra.trdeg k K = n → auxDef_13048 k K → AuxNs34 k K m
def finrankCardDef_2 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, aux_sym_10576 d m) → auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K → auxDef_13048 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (aux_sym_4644 D w) → ∃ l > 0, l ≤ C n m * μ ∧ AuxNs34 k K l
def aux_sym_9833 : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, aux_sym_10576 d m) → 0 < f n m ∧ aux_sym_10576 n (f n m)
def auxDef_995 : Prop := finrankCardDef_2 → auxDef_7942 → aux_sym_9833
def AuxNs4880 : Prop := aux_sym_7783 fun n m => 0 < m ∧ auxDef_959 fun k K _ _ _ => AuxNs360 k K → Algebra.trdeg k K ≤ n → auxDef_13048 k K → AuxNs34 k K m
def aux_decl_899 : Prop := aux_sym_9833 → AuxNs4880
def AuxNs3998 : Prop := AuxNs4880 → auxDef_13971 → AuxNs8 → AuxStruct27.aux_decl_398
def aux_sym_6501 : Prop := AuxNs4880 → auxDef_115 → AuxNs35 → AuxNs20 → AuxStruct27.AuxNs395
def aux_sym_8900 : Prop := AuxNs4880 → AuxNs5459 → auxDef_42 → AuxNs4519 → AuxStruct27.AuxNs1028
theorem aux_sym_217 (tb : aux_sym_5197) (aux_sym_9676 : auxDef_424) (emb : auxDef_4593) (fix : auxDef_10392) (co : auxDef_2713) (rc : mvpolyComplexDef_9) (aux_sym_5923 : mvpolyComplexDef_24) (aux_sym_4713 : auxDef_12126) (aux_sym_1009 : idealComplexAevalDef) (lc : auxDef_8787) (aux_sym_8261 : cardDef_34) (lq : auxDef_3458) (cl : finrankCardDef_2) (st : auxDef_995)
    (le : aux_decl_899) : AuxNs4880 := le (st cl (lq aux_sym_8261 (lc (aux_sym_4713 rc aux_sym_5923) aux_sym_1009 (co tb aux_sym_9676 emb fix))))
end AuxNs2186
