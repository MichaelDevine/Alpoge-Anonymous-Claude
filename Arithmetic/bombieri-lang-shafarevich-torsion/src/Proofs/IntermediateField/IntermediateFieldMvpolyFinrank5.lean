import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
def mvpolyAevalProdDef : Prop := auxDef_4654 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  matrixDetProdDef_2 (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ aux_sym_251 Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ aux_sym_251 Ω x ^ A) →
  AuxNs5705 p y C ((span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a)
def submoduleDef_25 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, aux_sym_22 W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, derivationDef_50 D m (s i)) → auxDef_3098 Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ aux_sym_251 Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → aux_sym_5268 W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a) K
def auxDef_2703 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, aux_sym_22 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ aux_sym_1905 D μ.aux_sym_62 m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, aux_sym_1905 D μ.aux_sym_62 (m * (N + i)) (fun _ => 1) g) → AuxNs2883 W t y m N ρ V K
def auxDef_1514 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, aux_sym_22 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → AuxNs423 (D' <| .inl ·) V K ρ → AuxNs2883 W t y m N ρ V K → aux_sym_5268 W t y m N E (K 0) →
  aux_sym_9184 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p))) (n : ℕ → ℕ), F 0 = aux_sym_2528 _ _ E ∧ ∀ a, n a ≤ ρ ∧ aux_sym_2528 _ _ E ≤ F a ∧ F a ≤ aux_sym_2528 _ _ V ∧
    AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F a ^ (J - n a) * aux_sym_2528 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def submoduleEventuallyCardDef : Prop := auxDef_13530 aux_sym_7787 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, aux_sym_22 W → ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule aux_sym_7787 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)], AuxNs4273 W ι p (aux_decl_159 W V p (aux_sym_2528 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule aux_sym_7787 L), range t ⊆ range b → AuxNs2883 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, algHomDef_37 aux_sym_7787 μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, algHomDef_37 aux_sym_7787 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule aux_sym_7787 L, M'.FG ∧
      (∀ g ∈ M', algHomDef_37 aux_sym_7787 μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      aux_sym_9184 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ aux_sym_2528 (W Ω p) (W R p) V, ∀ F' ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F ^ (J - i) * aux_sym_2528 _ _ (K i)) F' →
        AuxNs4273 W ι p (aux_decl_159 W V p F) M → AuxNs4273 W ι p (aux_decl_159 W V p F') M'
def auxDef_8289 : Prop := auxDef_13530 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : aux_sym_7879 aux_sym_7787, aux_sym_22 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ auxDef_3098 Ω (E : Set R) ∧ (∀ g ∈ V, aux_sym_1905 D μ.aux_sym_62 m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule aux_sym_7787 L, M.FG ∧
    (∀ g ∈ M, algHomDef_37 aux_sym_7787 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in aux_sym_8188, p % m = 1 → AuxNs4273 W ι p (F p) M
def auxDef_5133 : Prop := auxDef_12162 → cardDef_144 → auxDef_5734 → submoduleDef_7 → auxDef_6503 → submoduleDef_25 → auxDef_2703 → auxDef_1514 → submoduleEventuallyCardDef → auxDef_8289
def auxDef_11038 : Prop := auxDef_12162 → cardDef_144 → auxDef_12860 → submoduleDef_7 → auxDef_12483 → auxDef_8289 → auxDef_10128 ∧ sumProdDef_18
end aux_sym_9017
