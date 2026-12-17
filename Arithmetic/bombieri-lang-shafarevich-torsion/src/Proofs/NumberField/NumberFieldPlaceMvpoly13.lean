import Proofs.NumberField.NumberFieldPlaceMvpoly12
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.General.AuxLemmas108

noncomputable section
namespace aux_sym_5167.AuxNs395
open MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.aux_sym_10058
open aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht aux_sym_8097)
open Fintype (card)

variable (E : ℕ → ℕ)

def AuxNs5905 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, aux_sym_388 (2 ^ 2 ^ g) (ρ i)) → (∀ k, aux_sym_388 g (p k) ∧ aux_sym_388 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      AuxNs332 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      aux_sym_6190 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_2 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_2 u v' (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxDef_26 (E g) F

def auxDef_11552 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  aux_sym_388 g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * auxDef_26 (E g) F

def AuxNs1112 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : aux_sym_4157.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), auxDef_4018 g P T → auxDef_5423 P T → card B ≤ g ^ 3 → (∀ β i, AuxNs6360 g P.x (u β i)) →
  (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F),
    auxDef_12676 (G g) P z → (aux_sym_6190 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * auxDef_26 (E g) F

def auxDef_13436 : Prop := numberFieldDef_42 → ∀ E, numberFieldSumDef_15 E → AuxNs5905 fun g => E ((g + 1) ^ 3) + 1
def auxDef_4948 : Prop := numberFieldDef_42 → ∀ E G, Monotone G → numberFieldPlaceFinrankDef_6 G → AuxNs5905 E →
  auxDef_11552 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def auxDef_833 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs3273 numberFieldPlaceFinrankDef_6 → auxDef_13436 → auxDef_4948 →
  (AuxNs5565 fun g => 2 ^ (10 * (g + 2) ^ 3)) → auxDef_12403 →
  AuxNs3439.AuxNs1390 fun g => aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30)
def auxDef_3430 : Prop := ∀ E a G G', AuxNs57 a G G' → mvpolyOptionAevalDef_15 G → AuxNs5905 E →
  AuxNs1112 (fun g => E (2 * (g + 1) ^ 4)) G'
def auxDef_5985 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs6103.AuxNs5265 → AuxNs6103.numberFieldFinrankAevalDef_3 → AuxNs3273 mvpolyOptionAevalDef_15 →
  AuxNs3273 AuxNs4380 → auxDef_6250 → auxDef_4708 → auxDef_13379 → auxDef_3430 → auxDef_13436 → auxDef_12403 →
  AuxNs3439.aux_sym_6409 fun g => aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60)
def AuxNs550 : Prop := numberFieldDef_42 → auxDef_13436 → auxDef_12403 → AuxNs3439.numberFieldPlaceFinrankDef_30 fun g => aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30)

end aux_sym_5167.AuxNs395
