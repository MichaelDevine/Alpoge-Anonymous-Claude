import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyMatrixLinIndep7
import Proofs.Convex.ConvexDerivationMvpoly
import Proofs.MvPolynomial.MvpolyPolyMatrix214

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816 aux_sym_1372)
open aux_sym_10278 (aux_sym_4509 AuxNs5727 Span)
open aux_sym_2962 (aux_sym_8668 AuxStruct76 AuxStruct50 aux_sym_9710 submoduleDef_111 aux_sym_953 complexDef_94)

def aux_sym_1633 {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, aux_sym_1701 b (s * x i)
section
variable (F : ℕ → ℕ) (D : AuxStruct54) {κ : Type} {r : ℕ}
def aux_sym_1951 (B : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := D.aux_sym_3590 y ∧ auxDef_6426 ℝ B y
def Val (R : ℕ) (u : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, aux_sym_1951 D B y → aux_sym_1633 (F B) (u y)
def aux_sym_7591 (f : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def aux_sym_9049 [Fintype κ] (k : ℕ) (u : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.AuxStruct153 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure aux_sym_2117 (R : ℕ) : Prop where
  sd : aux_sym_2788 D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), AuxNs5727 D Γ B → (∀ i, aux_sym_4509 D Γ 1 k (f · i)) → aux_sym_7591 D f → n ≤ F B * (k + 1) ^ aux_decl_190 D
  aux_sym_4091 : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, AuxNs5727 D Γ B → aux_sym_4509 D Γ 1 k f → (∀ y, aux_sym_1951 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, AuxNs34 M B → subgroupDef_26 D M (F B)
structure AuxNs4464 (B : ℕ) (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) (u : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop where
  sz : AuxNs5727 D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  aux_sym_4243 : (∀ i, aux_sym_4509 D Γ 1 k (u · i)) ∧ aux_sym_9049 D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, aux_sym_5591 (u x) (u x') → ∃ γ ∈ Γ, x' = aux_sym_47 γ x
def AuxNs1643 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, AuxNs34 M B → ∃ Γ ≤ D.aux_sym_5807 M, ∃ k r u, AuxNs4464 (r := r) F D B Γ k u
def aux_decl_960 (M w : ℕ) {r : ℕ} (η : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := aux_sym_7591 D η ∧ aux_sym_6671.AuxStruct23.aux_sym_7418 D M η w
def AuxNs346 (P : ∀ (_ _ : ℕ) {r : ℕ}, (aux_sym_3583 D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, AuxNs34 M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def aux_sym_7106 (c : aux_sym_3583 D.n ℝ) (α : aux_sym_5046 D.n ℚ) : Prop := aux_sym_9710 D α ∧ aux_sym_1372 α ∈ W.aux_sym_11009 D ∧ aux_sym_816 α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (aux_sym_2962.aux_decl_38 D α).mulVecLin l
def aux_sym_6222 (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, AuxNs5727 D Γ B → aux_sym_4509 D Γ 1 k f → (∀ l y, aux_sym_10278.aux_sym_10258 D (F B) t l → aux_sym_816 l y = y →
    W.aux_sym_5458 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, AuxNs34 M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), aux_sym_7591 D z → Span D D.X (D.AuxStruct153 M w) z →
  W.AuxNs79 D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), aux_sym_7591 D z ∧ Span D D.X (D.AuxStruct153 M w) z ∧ w' ≤ F B ∧
    aux_sym_6529.aux_sym_6166 D (D.aux_sym_5807 M) w' v ∧ ∀ l y, aux_sym_10278.aux_sym_10258 D B' t l → aux_sym_816 l y = y → W.aux_sym_5458 D B' y → v y ≠ 0 → aux_sym_1633 (F B') (z y)
def complexDef_465 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, AuxNs34 M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.AuxNs79 D M w z (F B) ∧ Val F D B z
def aux_sym_3715 (K : ℂ → Prop) (j : ℕ) (η : aux_sym_3583 D.n ℝ → Fin r → ℂ) (f : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def aux_sym_7313 (a : ℕ) (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (y : aux_sym_3583 D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def auxDef_8397 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → (∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) ∨
  ∃ D' ι, aux_sym_2788 D' (F R) ∧ auxDef_194 D' ∧ AuxNs4330 (F R) ι ∧ aux_sym_8415 D D' ι (F R) (F R) ∧ aux_sym_6222 F D' (F R)
def auxDef_1559 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → (∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) → AuxNs1643 F D R
def auxDef_14081 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → aux_sym_2117 F D R
def AuxNs1962 : Prop := ∀ D R y, aux_sym_2788 D R → W.aux_sym_5458 D R y → (∃ γ ∈ D.aux_sym_5807 3, aux_sym_1951 D (F R) (aux_sym_47 γ y)) ∧
  ∀ α, D.AuxNs199 D α → AuxNs4330 R α → AuxNs4330 R α⁻¹ → W.aux_sym_5458 D (F R) (aux_sym_816 α y)
def AuxNs6432 : Prop := ∀ D R, aux_sym_2788 D R → ∃ (m : ℕ) (E : Fin m → AuxStruct54) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, aux_sym_2788 (E j) (F R) ∧ auxDef_194 (E j) ∧ AuxNs4330 (F R) (π j) ∧ AuxNs4330 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, aux_sym_816 (ι j * π j) y = y

def mvpolyComplexEvalDef_25 : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.AuxNs292 X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def auxDef_388 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, aux_sym_6058 R → Fintype.card σ ≤ R → aux_sym_7604 R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → auxDef_6426 ℂ (A 15 R) x
def aux_sym_556 : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def complexDef_605 : Prop := ∀ (D : AuxStruct54) Γ Y k r (a b : _ → Fin r → ℂ), AuxNs5727 D Γ Y → (∀ i, aux_sym_4509 D Γ 1 k (a · i) ∧ aux_sym_4509 D Γ 1 k (b · i)) → aux_sym_9049 D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def auxDef_2537 : Prop := ∀ G (D : AuxStruct54) B Γ k r (u : _ → Fin r → ℂ) j f, AuxNs4464 G D B Γ k u → aux_sym_4509 D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def AuxNs3181 : Prop := ∀ D R c, aux_sym_2788 D R → aux_sym_1951 D R c → ∃ α, AuxNs4330 (F R) α ∧ AuxNs4330 (F R) α⁻¹ ∧ aux_sym_7106 D c α

def auxDef_4654 (P : ∀ D : AuxStruct54, ℕ → Prop) : Prop := ∀ D R, aux_sym_2117 F D R → P D R
def auxDef_3520 : Prop := auxDef_4654 F fun D R => aux_sym_6222 F D R → complexDef_465 (aux_sym_8270 F) D R
def auxDef_6276 : Prop := ∀ D D' ι R, aux_sym_2788 D R → aux_sym_2788 D' R → auxDef_194 D → auxDef_194 D' → AuxNs4330 R ι → aux_sym_8415 D D' ι R R → complexDef_465 F D' R → AuxNs1643 (aux_sym_8270 F) D R
def auxDef_13684 : Prop := AuxNs6432 F → auxDef_12687 F → (∀ D R, aux_sym_2788 D R → auxDef_194 D → aux_sym_2117 F D R ∧ AuxNs1643 F D R) → ∀ D R, aux_sym_2788 D R → aux_sym_2117 (aux_sym_8270 F) D R ∧ AuxNs1643 (aux_sym_8270 F) D R
def auxDef_1957 : Prop := auxDef_4654 F fun D R => AuxNs1643 F D R → AuxNs346 (aux_sym_8270 F) D (aux_decl_960 D) R
def complexDef_52 : Prop := auxDef_4654 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), AuxNs34 M B → w + r + j + s ≤ B → aux_decl_960 D M w η →
  Val F D B η → (∀ i, D.AuxStruct153 M (w * j) (f · i)) → aux_sym_9049 D (w * j) f → Val F D B f → aux_sym_3715 D (aux_sym_1701 (aux_sym_8270 F B)) j η f
def complexDef_385 : Prop := auxDef_4654 F fun D R => AuxNs346 F D (aux_decl_960 D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, AuxNs34 M B → w + r ≤ B → aux_decl_960 D M w η →
  Val F D B η → W.AuxStruct50 D β → aux_sym_3715 D (aux_sym_1701 (aux_sym_8270 F B)) (w * (aux_decl_190 D + 1) + 1) η fun y I => W.aux_decl_357 D β (fun x => η x ∘ I) y ^ w
def complexFinsetDef_15 : Prop := ∀ (D : AuxStruct54) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → aux_decl_960 D M w η →
  (∀ i ∈ T, aux_sym_10665.aux_sym_5701 D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def auxDef_8362 : Prop := auxDef_4654 F fun D R => AuxNs346 F D (aux_decl_960 D) R → AuxNs346 (aux_sym_8270 (aux_sym_8270 F)) D AuxStruct50 R

def auxDef_13530 (P : ∀ (D D' : AuxStruct54) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : aux_sym_3583 D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, aux_sym_2788 D R → aux_sym_2788 D' R → AuxNs34 M' R → AuxNs4330 R α → auxDef_6426 ℝ R z → aux_sym_3340 D D' α z → P D D' α z M' R
def AuxNs3713 : Prop := auxDef_13530 fun D D' α z M' R => ∃ Γ, AuxNs5727 D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.aux_sym_5807 M', aux_sym_47 γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, aux_sym_816 (aux_sym_5088 γ' * α - α * aux_sym_5088 γ) (ad D.L ℝ y *ᵥ x) = 0
def auxDef_10110 : Prop := auxDef_13530 fun D D' α z M' R => ∃ Γ q k G, AuxNs5727 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.aux_sym_8435 G ∧
  ∀ w f, D'.AuxStruct153 M' (q * w) f → aux_sym_4509 D Γ 1 (k * w) fun y => G y ^ w * f (aux_sym_4062 α *ᵥ y + z)
def auxDef_6583 : Prop := auxDef_10110 F → auxDef_13530 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), aux_sym_2117 F D R → AuxNs34 M R →
  w + r + w' + r' ≤ R → AuxStruct50 M w θ → AuxStruct50 M' w' θ' → Val F D R θ → Val F D' R θ' → aux_sym_7604 (aux_sym_8270 F R) (complexDef_366 D.X θ fun y => θ' (aux_sym_4062 α *ᵥ y + z))

def aux_sym_672 : Prop := ∀ (D : AuxStruct54) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → AuxStruct50 M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, aux_sym_5591 (θ x) p
def ringHomComplexDef_48 {D : AuxStruct54} {κ : Type} (σ : ℂ ≃+* ℂ) (η : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, aux_sym_5591 (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, aux_sym_5591 (σ ∘ η x) (η y)
def auxDef_13663 : Prop := aux_sym_2962.auxDef_13107 fun {D} K k {_} θ => ∀ (c : aux_sym_8668 D) θ' S, aux_sym_2962.AuxNs231 D S → IsPreconnected S → c.y' ∈ S → K.aux_sym_733 c k θ θ' → ringHomComplexDef_48 c.σ θ →
  (∀ x ∈ S, (∀ i, aux_sym_2962.complexEventuallyNhdsDef_25 D (θ' · i) x) ∧ (∃ y ∈ D.X, aux_sym_5591 (θ' x) (θ y)) ∧ ∃ I : _ → _, aux_sym_2902.aux_decl_357 K.toAuxStruct68 (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, aux_sym_5591 (θ' x) (c.σ ∘ θ y) → ∃ d : aux_sym_8668 D, d.y = y ∧ aux_sym_2962.aux_sym_6738 K k θ θ' c.σ x d
def aux_sym_605 : Prop := aux_sym_2962.auxDef_13107 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.aux_sym_3590 D.y₀ → aux_sym_7106 D D.y₀ α → submoduleDef_111 D e → 0 < N →
  3 ∣ N → AuxStruct50 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → aux_sym_5591 (σ ∘ η D.y₀) (η D.y₀) →
  ringHomComplexDef_48 σ η → aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a θ) →
  aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a (complexDef_94 D α k θ)) → aux_sym_953 σ fun c => K.aux_sym_733 c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.aux_sym_733 c (k * a) η (t • η)
structure aux_sym_9860 (D : AuxStruct54) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, aux_sym_3583 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AuxStruct50 M (w M) (η M)
def AuxStruct77 {D : AuxStruct54} (K : AuxStruct76 D) (Y : aux_sym_9860 D) (N : ℕ) (c : aux_sym_8668 D) : Prop := K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.aux_sym_5807 3, ∀ i, K.J c (Y.w M) (aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i)) (t • aux_sym_10665.aux_sym_120 D γ (Y.w M) (Y.η M · i))
def aux_sym_10453 {D : AuxStruct54} (Y : aux_sym_9860 D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, AuxNs34 M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def aux_sym_4831 (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, aux_sym_1701 b z → σ z = z
def auxDef_2578 : Prop := auxDef_4654 F fun D R => D.aux_sym_3590 D.y₀ → AuxNs346 F D AuxStruct50 R → ∀ K Y, aux_sym_10453 F Y R → ∀ B ≥ R, ∀ N, AuxNs34 N B → ∀ σ, aux_sym_4831 (aux_sym_8270 (aux_sym_8270 F) B) σ → aux_sym_953 σ (AuxStruct77 (D := D) K Y N)
def auxDef_11640 : Prop := auxDef_4654 F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, AuxNs34 N B → ∀ σ, aux_sym_4831 (F B) σ → aux_sym_953 σ (AuxStruct77 (D := D) K Y N)) → ∃ C : D.AuxNs171,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, AuxNs34 M B → aux_sym_1701 (aux_sym_8270 F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def normDef_31 : Prop := ∀ (D : AuxStruct54) c (h : c ∈ aux_sym_8060 D.L) (C : AuxNs171 ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.AuxNs171) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, aux_sym_5591 (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, AuxStruct50 M k (C.θ M) → AuxStruct50 M k (C'.θ M)
def auxDef_6280 : Prop := AuxStruct114 F → auxDef_8397 F → auxDef_1559 F → auxDef_14081 F → AuxNs6432 F → auxDef_12687 F → auxDef_10110 F → (∀ G, AuxStruct114 G → F ≤ G → auxDef_3520 G ∧ auxDef_6276 G ∧ auxDef_13684 G ∧ auxDef_1957 G ∧ auxDef_8362 G ∧ auxDef_6583 G ∧
  auxDef_2578 G ∧ auxDef_11640 G) → normDef_31 → auxDef_11663 (aux_sym_8270^[20] F)
def auxDef_13442 : Prop := ∀ (D : AuxStruct54) R M w r (θ : _ → Fin r → ℂ) β h_step_10285, aux_sym_2788 D R → AuxNs34 M R → w + r ≤ R → AuxStruct50 M w θ → W.AuxStruct50 D β → aux_sym_1701 R h_step_10285 → aux_sym_7604 R (complexDef_366 D.X θ θ) →
  aux_sym_3715 D (aux_sym_1701 R) (w * (aux_decl_190 D + 1) + 1) θ (fun y I => W.aux_decl_357 D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    AuxNs400 D.L D.y₀ ϑ M (A 20 R) ζ ∧ h_step_10285 ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, AuxNs30 (A 1 R) (P i)) ∧
      ∀ y B, AuxNs564 D.L D.y₀ y B → aux_sym_5591 (fun i => eval (θ y) (P i)) (ϑ · B)

end aux_sym_4729.aux_sym_6445
