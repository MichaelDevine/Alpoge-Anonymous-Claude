import Proofs.NumberField.NumberFieldPlaceMvpoly35
import Proofs.NumberField.NumberFieldMvpolyMatrix81
import Proofs.NumberField.NumberFieldMvpolyMatrix47
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero2

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open AuxNs2565 NumberField Height MvPolynomial Module V V.AuxNs417

def auxDef_12999 : Prop :=
  ∀ (S T : System) (h_step_5853 : S.σ ≃ T.σ) (h_step_26797 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr h_step_5853 h_step_26797 l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (h_step_26797 i) = rename (Equiv.sumCongr h_step_5853 h_step_26797) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → numberFieldFinrankLogDef_65 T (Equiv.sumCongr h_step_5853 h_step_26797 '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        numberFieldFinrankLogDef_65 S Λ 𝒟 a b ε fun _ _ _ => True

def auxDef_12982 : Prop := auxDef_12999 → auxDef_2508

def numberFieldDef_131 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    auxDef_7287 S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        auxDef_7287 S Λ x v ∧
      numberFieldIdealLogDef_6 S.β Λ (fun l => c (S.β l) * x l) = numberFieldIdealLogDef_6 S.β Λ x

def auxDef_2847 : Prop := numberFieldDef_131 → AuxNs1869

open Classical in
def aux_sym_257 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def AuxNs4759 : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (MvpolyMatrixNs3.aux_sym_14 S v I) ≤
        κ * abv (x (I t)) * abv (MvpolyMatrixNs3.aux_sym_14 S v (Function.update I t b))

def cardSumProdDef_2 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AuxNs327 x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (MvpolyMatrixNs3.aux_sym_14 S v J) * ∏ t, aux_sym_257 S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (MvpolyMatrixNs3.aux_sym_14 S v I) * ∏ t, aux_sym_257 S Λ abv x b (J t)

def auxDef_486 : Prop := AuxNs4759 → cardSumProdDef_2

open Classical in
def auxDef_8817 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.auxDef_12805 lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (aux_sym_3452 : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (aux_sym_3452 (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (aux_sym_3452 (S.β (.inl t))))) ∧
        (∀ t, x (aux_sym_3452 (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (aux_sym_3452 (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.aux_sym_311 lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0) → S.matrixDetDef_8 lead x v (aux_sym_3452, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (matrixDef_211 Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (aux_sym_3452 (S.β (.inl s))))) *
                (∏ t : S.aux_sym_311 lead, if I t.1 ∈ Λ then 1 else abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) *
                  abv (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c)))

def AuxNs6118 : Prop := cardSumProdDef_2 → auxDef_8817

def numberFieldPlaceCardDef_2 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.auxDef_12805 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (matrixDef_211 Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v k))

def auxDef_9818 : Prop := auxDef_8817 → numberFieldPlaceCardDef_2

def numberFieldPlaceISupDef : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.auxDef_12805 lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) ∧
      ((∃ t, w (S.aux_sym_8902 lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (matrixDef_211 Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v k)

def auxDef_10230 : Prop := auxDef_8817 → numberFieldPlaceISupDef

def auxDef_2704 : Prop := numberFieldPlaceCardDef_2 → numberFieldPlaceISupDef → numberFieldPlaceFinrankDef_67

end aux_sym_5167.AuxNs409.AuxNs1001
