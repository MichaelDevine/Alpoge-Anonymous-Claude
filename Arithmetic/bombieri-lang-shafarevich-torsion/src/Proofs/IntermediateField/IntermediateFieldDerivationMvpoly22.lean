import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldMvpolyTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] (p : ℕ) (y : κ → R) (C : R →+ R) (Θ F : Submodule Ω R)
def AuxNs5705 : Prop := ∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • ∏ i, y i ^ (p - 1)) * h
def AuxNs3403 : Prop := (∀ g ∈ Θ, C g ∈ F) ∧ AuxNs5705 p y C Θ F
def aux_decl_375 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end aux_sym_4681
def auxDef_4654 (P : ∀ (_ : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ],
    (τ → Ω) → (κ → R) → (τ ⊕ κ → Derivation k R R) → (R →+ R) → Prop) : Prop :=
  ∀ (p : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [CharP k p] [PerfectField k] t y D₀ D C, p.Prime → aux_sym_2504 (k := k) t D₀ → aux_sym_2504 (Sum.elim (algebraMap Ω R ∘ t) y) D →
    AuxNs720 p (Sum.elim (algebraMap Ω R ∘ t) y) C → P p k Ω R τ κ t y D C
def aux_sym_4376 : Prop := auxDef_4654 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N a m l j J d, aux_sym_6412 Ω y (D <| .inr ·) x θ e N → a = Fintype.card κ + 2 → m = e * a + 1 →
  p = m * j + 1 → J + e * l = e * a * j + 1 → N ≤ J → 0 < J → l ≤ a * j → (∀ I : Option κ → Fin M, aux_decl_357 (D <| .inr ·) (x ∘ I) ≠ 0 → ∃ l', m * l + l' < p ∧ ∃ d' ∈ aux_sym_251 Ω x ^ l',
    ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (m * l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ I) P) →
  AuxNs5705 p y C (aux_sym_5458 Ω (D <| .inr ·) x θ a 1 ^ J * span Ω {θ ^ (m * l) * d}) (aux_sym_5458 Ω (D <| .inr ·) x θ a 1)
def auxDef_10392 : Prop := auxDef_4654 fun p _ Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ (E V : Submodule Ω R) K ρ J, V.FG → Module.finrank Ω V < ρ → ρ ≤ J → E ≤ V → AuxNs423 (D <| .inl ·) V K ρ →
  (∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) → AuxNs5705 p y C (E ^ J * K 0) E → ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧
    AuxNs3403 p y C (F a ^ (J - n a) * K (n a)) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def submoduleAlgHomCardDef : Prop := auxDef_4654 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ F : Submodule Ω R, (∀ g ∈ Θ, C g ∈ F) → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', AuxNs720 p (Z t y ι) C' → (∀ g ∈ ∏ i, Θ.map (ι i).toLinearMap, C' g ∈ ∏ i, F.map (ι i).toLinearMap) ∧
    ∀ G : Submodule k L, AuxNs5705 p y C Θ F → span Ω G = ∏ i, Θ.map (ι i).toLinearMap → span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = ∏ i, F.map (ι i).toLinearMap
def aux_decl_752 (P : ∀ (_ : aux_sym_7879 aux_sym_7787) (L σ : Type) [Field L] [Algebra aux_sym_7787 L] [aux_sym_7723 aux_sym_7787 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → ℕ → Submodule aux_sym_7787 L → Submodule aux_sym_7787 L → Prop) : Prop :=
  ∀ W, aux_sym_22 W → ∀ (L σ : Type) [Field L] [Algebra aux_sym_7787 L] [aux_sym_7723 aux_sym_7787 L] [Fintype σ] [DecidableEq σ] z s r G H, 0 < s → G.FG → H.FG → P W L σ z s r G H
def AuxNs5132 : Prop := aux_decl_752 fun W L _ _ _ _ _ _ z s r G H => ∀ D, AuxStruct153 (k := aux_sym_7787) z D → ∃ M : Submodule aux_sym_7787 L, M.FG ∧ AuxNs5267.aux_sym_9203.aux_sym_8606 W z s G {r} (fun _ => H) M ∧
  (∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 Ω] [Algebra Ω L] [IsScalarTower aux_sym_7787 Ω L] (U : Submodule Ω L), U.FG → AuxNs5267.aux_sym_9203.aux_sym_8606 W z s G {r} (fun _ => H) U → (M : Set L) ⊆ U) ∧
  ∀ O, aux_sym_10287 aux_sym_7787 O → ∀ a, ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ G, aux_sym_6738 D O (s * a) g γ) ∨ ((∀ g ∈ G, aux_sym_6738 D O (s * a) g (O.valuation β ^ s)) ∧
    ∀ η ∈ H, aux_sym_6738 D O (r * a + 1) η (O.valuation β ^ r)) → ∀ g ∈ M, aux_sym_6738 D O (a + 1) g (O.valuation β)
def AuxNs3175 : Prop := aux_decl_752 fun W L _ _ _ _ _ _ u s r G H => ∀ (S : Type) [Field S] [Algebra aux_sym_7787 S] [aux_sym_7723 aux_sym_7787 S] (O : ValuationSubring L) i (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule aux_sym_7787 L),
  aux_sym_2744 aux_sym_7787 O u i → AuxNs2909 O (u i) → Function.Surjective φ → IsLocalHom φ → (∀ c : aux_sym_7787, ∃ h, φ ⟨algebraMap aux_sym_7787 L c, h⟩ = algebraMap aux_sym_7787 S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) →
  M.FG → (∀ g ∈ G, g ∈ O) → (∀ g ∈ H ⊔ M, u i * g ∈ O) → AuxNs5267.aux_sym_9203.aux_sym_8606 W u s G {r} (fun _ => H) M →
    AuxNs5267.aux_sym_9203.aux_sym_8606 W w s (span aux_sym_7787 (aux_decl_375 φ G)) {r} (fun _ => span aux_sym_7787 (aux_decl_375 φ ((u i * ·) '' H))) (aux_decl_375 φ ((u i * ·) '' M))
def auxDef_12483 : Prop := ∀ W : aux_sym_7879 aux_sym_7787, aux_sym_22 W → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ aux_sym_8188 → ∀ (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → aux_sym_7787),
  (∀ a, ∀ᶠ p in U, aux_sym_9734 (W aux_sym_7787 p) (fun i => T p ⟨a, i⟩) = 1) → ∃ T' : (Σ a, Fin (n a)) → aux_sym_7787, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap _ Ω ∘ T p)) < 1) → P.eval (algebraMap _ Ω ∘ T') = 0
def auxDef_5261 : Prop := auxDef_9744 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W : aux_sym_7879 aux_sym_7787, aux_sym_22 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤ ∧ (∀ g ∈ V, AuxStruct77 D m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule aux_sym_7787 L, M.FG ∧
    (∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in aux_sym_8188, p % m = 1 → ∀ [aux_sym_9773 (W Ω p) (W L p)] (T : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = aux_sym_4713 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ aux_sym_4713 (W L p) '' M}
def auxDef_5144 : Prop := auxDef_12162 → cardDef_144 → auxDef_3761 → auxDef_12860 → auxDef_11663 → cardDef_131 → cardProdDef → auxDef_5734 → auxDef_1838 → mvpolyOptionAevalDef_16 → aux_sym_4376 → auxDef_10392 → submoduleAlgHomCardDef → AuxNs5132 → auxDef_5261
def auxDef_2790 : Prop := auxDef_12162 → cardDef_144 → auxDef_12860 → auxDef_12483 → auxDef_5261 → aux_sym_5368
def auxDef_13494 : Prop := auxDef_12860 → auxDef_5261 → prodDef_3 aux_sym_7787
def auxDef_10267 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra aux_sym_7787 Ω] [Algebra Ω L] [Algebra aux_sym_7787 L] [IsScalarTower aux_sym_7787 Ω L] [Algebra aux_sym_7787 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S) (y' : κ → S) D Δ, AuxNs15 aux_sym_7787 L →
  IsTranscendenceBasis aux_sym_7787 t → aux_sym_2744 aux_sym_7787 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : aux_sym_7787, ∃ h, φ ⟨algebraMap aux_sym_7787 L c, h⟩ = algebraMap aux_sym_7787 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
  AuxStruct153 (k := Ω) y D → AuxStruct153 (k := adjoin aux_sym_7787 (range s)) y' Δ → ∀ M (x : Fin M → L) (x' : Fin M → S) (ρ : S) a w c,
    (∀ h ∈ aux_sym_251 aux_sym_7787 x' ^ (c + Fintype.card κ + 1), ρ * h ∈ aux_decl_375 φ {g | AuxStruct77 D w (fun O => ht x O ^ a) g}) →
    ∀ h ∈ aux_sym_9497 aux_sym_7787 (Δ ·) x' * aux_sym_251 aux_sym_7787 x' ^ c, ρ * h ∈ aux_decl_375 φ {g | AuxStruct77 D (w + 1) (fun O => ht x O ^ a) g}
def auxDef_377 : Prop := auxDef_12162 → ringHomAlgHomProdDef → auxDef_13631 → cardDef_144 → auxDef_3761 → auxDef_13449 → AuxNs5132 → AuxNs3175 → auxDef_10267
def auxDef_1857 : Prop := auxDef_12162 → ringHomAlgHomProdDef → cardDef_144 → AuxNs4880 → auxDef_10264 → auxDef_12057 → auxDef_11663 → auxDef_5734 → auxDef_10267 → auxDef_13956

theorem aux_lem_28449 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_1508 : auxDef_13631) (aux_sym_9394 : cardDef_144) (rel : auxDef_3761) (aux_sym_5807 : AuxNs4880) (aux_sym_7269 : auxDef_10264) (sub : auxDef_6731) (aux_sym_6495 : auxDef_2625) (aux_sym_4972 : auxDef_13854) (aux_sym_2918 : auxDef_12057) (aux_sym_4751 : auxDef_5391) (pow : auxDef_12860)
    (cmp : auxDef_6544 → auxDef_10406) (aux_sym_7594 : auxDef_10406 → AuxNs5791 → AuxNs6879) (model : auxDef_11663) (cert : cardDef_131) (down : auxDef_2292) (init : cardProdDef) (fin : auxDef_5734) (aux_sym_1457 : auxDef_1838) (aux_sym_5242 : mvpolyOptionAevalDef_16) (log : auxDef_13449) (aux_sym_6538 : auxDef_13447)
    (aux_sym_7227 : auxDef_1272) (add : auxDef_4855) (aux_sym_2442 : auxDef_3520) (aut : auxDef_11238) (en : auxDef_11421) (aux_sym_6313 : auxDef_8082) (aux_sym_1933 : auxDef_13925) (key : aux_sym_4376) (fix : auxDef_10392) (aux_sym_8058 : submoduleAlgHomCardDef) (lim : AuxNs5132) (res : AuxNs3175) (aux_sym_7180 : auxDef_12483)
    (aux_sym_4680 : auxDef_5144) (aux_sym_1028 : auxDef_2790) (wp : auxDef_13494) (step : auxDef_377) (lift : auxDef_1857) : aux_decl_398 ∧ (aux_sym_4553 → (intermediateFieldAlgHomDef_16 → aux_sym_4553 → intermediateFieldDef_29) → (auxDef_13956 → auxDef_4949) → auxDef_4071 → auxDef_3335 → auxDef_10081 → AuxNs539 → auxDef_313 →
      GT.auxDef_56 → AuxNs305) := by
  have aux_sym_9054 := down model cert aux_sym_7649 aux_sym_7269 aux_sym_6495 aux_sym_4972
  have s := aux_sym_4680 aux_sym_7649 aux_sym_9394 rel pow model cert init fin aux_sym_1457 aux_sym_5242 key fix aux_sym_8058 lim
  have a := add aux_sym_7649 sub aux_sym_9054 (aux_sym_6538 (wp pow s)) aux_sym_7227
  have g := aux_sym_7594 (cmp a) aux_sym_9054
  have f := aux_sym_6313 aux_sym_7649 sub aux_sym_9054 aux_sym_4751 pow (cmp a) g (en aux_sym_7649 aux_sym_9394 rel pow aux_sym_6495 aux_sym_4972 aux_sym_2442 aut (aux_sym_1028 aux_sym_7649 aux_sym_9394 pow aux_sym_7180 s))
  have l := lift aux_sym_7649 aux_sym_1466 aux_sym_9394 aux_sym_5807 aux_sym_7269 aux_sym_2918 model fin (step aux_sym_7649 aux_sym_1466 aux_sym_1508 aux_sym_9394 rel log lim res)
  refine ⟨⟨f, a, aux_sym_1933 aux_sym_1466 sub aux_sym_9054 l⟩, fun aux_sym_3452 aux_sym_660 aux_sym_425 aux_sym_3670 comp aux_sym_5928 aux_sym_4293 hyp aux_sym_6388 => ?_⟩
  have u := aux_sym_3670 sub g (aux_sym_660 f aux_sym_3452) (aux_sym_425 l)
  exact ⟨⟨f, a, aux_sym_1933 aux_sym_1466 sub aux_sym_9054 l⟩, u, aux_sym_5928 comp u, aux_sym_4293 (aux_sym_5928 comp u), hyp aux_sym_6388 sub (aux_sym_4293 (aux_sym_5928 comp u))⟩
end aux_sym_9017
