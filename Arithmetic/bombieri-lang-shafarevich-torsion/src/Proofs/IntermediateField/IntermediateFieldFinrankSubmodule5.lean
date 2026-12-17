import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Algebra Ω L] [Algebra aux_sym_7787 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : aux_sym_7879 aux_sym_7787)
def aux_sym_9184 (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [aux_sym_9773 (W Ω p) (W R p)], (aux_sym_5292 (W R p) →+ aux_sym_5292 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] C j J, AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def aux_decl_159 (V : Submodule Ω R) (p : ℕ) (F : Set (aux_sym_5292 (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ aux_sym_4713 _ g ∈ F}
def AuxNs4273 (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [aux_sym_9773 (W Ω p) (W L p)] (T : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = aux_sym_4713 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ aux_sym_4713 (W L p) '' M}
def AuxNs2883 (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  aux_sym_9184 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ aux_sym_2528 (W Ω p) (W R p) V ^ (J - i) * aux_sym_2528 _ _ (K i), C g ∈ aux_sym_2528 (W Ω p) (W R p) V
def aux_sym_5268 (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  aux_sym_9184 W t y m N fun p _ C J => AuxNs5705 p (aux_sym_4713 _ ∘ y) C (aux_sym_2528 (W Ω p) (W R p) E ^ J * aux_sym_2528 _ _ K) (aux_sym_2528 _ _ E)
end
def submoduleCardDef : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, aux_sym_22 W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), aux_sym_6412 Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ aux_sym_251 Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → aux_sym_5268 W t y m (e * l) (aux_sym_5458 Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def auxDef_1119 : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, aux_sym_22 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ AuxStruct77 D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, AuxStruct77 D (m * (N + i)) (fun _ => 1) g) → AuxNs2883 W t y m N ρ V K
def finrankSubmoduleAlgHomDef_3 : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, aux_sym_22 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → AuxNs423 (D' <| .inl ·) V K ρ → AuxNs2883 W t y m N ρ V K → aux_sym_5268 W t y m N E (K 0) →
  aux_sym_9184 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p))) (n : ℕ → ℕ), F 0 = aux_sym_2528 _ _ E ∧ ∀ a, n a ≤ ρ ∧ aux_sym_2528 _ _ E ≤ F a ∧ F a ≤ aux_sym_2528 _ _ V ∧
    AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F a ^ (J - n a) * aux_sym_2528 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def submoduleEventuallyCardDef_2 : Prop := auxDef_9744 aux_sym_7787 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, aux_sym_22 W → ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule aux_sym_7787 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)], AuxNs4273 W ι p (aux_decl_159 W V p (aux_sym_2528 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule aux_sym_7787 L), range t ⊆ range b → AuxNs2883 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, aux_sym_8606 aux_sym_7787 t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule aux_sym_7787 L, M'.FG ∧
      (∀ g ∈ M', aux_sym_8606 aux_sym_7787 t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      aux_sym_9184 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ aux_sym_2528 (W Ω p) (W R p) V, ∀ F' ≤ aux_sym_2528 (W Ω p) (W R p) V, AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F ^ (J - i) * aux_sym_2528 _ _ (K i)) F' →
        AuxNs4273 W ι p (aux_decl_159 W V p F) M → AuxNs4273 W ι p (aux_decl_159 W V p F') M'
def auxDef_11459 : Prop := auxDef_12162 → cardDef_144 → auxDef_12860 → auxDef_11663 → cardDef_131 → cardProdDef → auxDef_5734 → auxDef_1838 → submoduleCardDef → auxDef_1119 → finrankSubmoduleAlgHomDef_3 → submoduleEventuallyCardDef_2 → auxDef_5261
end aux_sym_9017
