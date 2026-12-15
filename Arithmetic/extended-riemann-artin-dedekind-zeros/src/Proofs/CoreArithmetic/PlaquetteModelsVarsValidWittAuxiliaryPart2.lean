module
public import Proofs.CombinatoricsGraph.PlaquetteModelsSumEq1704

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CoreArithmeticNs1944
open CoreArithmeticNs214

section vars
variable (Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 : Type)
abbrev IsValidWittAuxiliaryPolynomial := Q × R ⊕ Q × (Bool ⊕ WittSubspaceNs754) ⊕ B × (Bool ⊕ WittSubspaceNs754) ⊕ B × (R ⊕ X) ⊕ Q × CoreArithmeticNs896 × coreArithmeticDef_382 ⊕ B × IsAnalyticDetDerivLePred × coreArithmeticDef_382
abbrev ConvexMeasureNs106 := Q × X ⊕ IsValidWittAuxiliaryPolynomial Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382
variable {Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382}
def coreArithmeticDef_2466 (q : Q) : R ⊕ X → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def coreArithmeticDef_2404 (q : Q) (t : Bool ⊕ WittSubspaceNs754) : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := .inr (.inr (.inl (q, t)))
def coreArithmeticDef_2288 (b : B) (t : Bool ⊕ WittSubspaceNs754) : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := .inr (.inr (.inr (.inl (b, t))))
def coreArithmeticDef_928 (b : B) (i : R ⊕ X) : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := .inr (.inr (.inr (.inr (.inl (b, i)))))
def coreArithmeticDef_1502 (q : Q) (i : CoreArithmeticNs896 × coreArithmeticDef_382) : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def coreArithmeticDef_1384 (b : B) (i : IsAnalyticDetDerivLePred × coreArithmeticDef_382) : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def matrix_linear_exists_lem_470 {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BitHypercube T → ι → F) (j : BitHypercube T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 N : Type} {T : ℕ}

def coreArithmeticDef_1004 (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma inj_eq_lem_380 [Val] (e : R ↪ N) : (coreArithmeticDef_1004 (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [coreArithmeticDef_1004, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [coreArithmeticDef_1004] using congrFun h (.inr i)
lemma core_arithmetic_eq_lem_12762 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    LinearRecurrenceNs152 fun z : ι → F => coreArithmeticDef_1004 e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact core_arithmetic_eq_lem_1482 e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def core_arithmetic_eq_zero_lem_8 (e : R ↪ N) (z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    (Q ⊕ B) × ((Bool ⊕ WittSubspaceNs754) ⊕ N ⊕ X) ⊕ (Q × CoreArithmeticNs896 ⊕ B × IsAnalyticDetDerivLePred) × coreArithmeticDef_382 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (coreArithmeticDef_2404 q t)) (coreArithmeticDef_1004 e fun i => z (coreArithmeticDef_2466 q i)) p.2)
      fun b => Sum.elim (fun t => z (coreArithmeticDef_2288 b t)) (coreArithmeticDef_1004 e fun i => z (coreArithmeticDef_928 b i)) p.2)
    fun p => p.1.elim (fun q => z (coreArithmeticDef_1502 q.1 (q.2, p.2))) fun b => z (coreArithmeticDef_1384 b.1 (b.2, p.2))
lemma abs_eq_lem_520 [Val] (e : R ↪ N) (k) : LinearRecurrenceNs152 fun z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => core_arithmetic_eq_zero_lem_8 e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2404 q (.inl true)⟩
    exact core_arithmetic_eq_lem_12762 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2288 b (.inl true)⟩
    exact core_arithmetic_eq_lem_12762 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype WittSubspaceNs754] [Fintype CoreArithmeticNs896] [Fintype IsAnalyticDetDerivLePred] [Fintype coreArithmeticDef_382]

def prodDef_102 {CoreArithmeticNs896 : Type} [Fintype CoreArithmeticNs896] (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (w : CoreArithmeticNs896 × coreArithmeticDef_382 → F) : ConvexMeasureNs1494 := ∏ j, E fun i => w (j, i)

lemma prod_eq_lem_158 (e : R ↪ N) (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    both coreArithmeticDef_1132 (prodDef_24 E) (fun g => core_arithmetic_eq_zero_lem_8 e (z g)) =
      propIndicator (CoreArithmeticNs3538 (matrix_linear_exists_lem_470 coreArithmeticDef_2404 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2288 z) (fun j => coreArithmeticDef_1004 e (matrix_linear_exists_lem_470 coreArithmeticDef_2466 z j)) fun j => coreArithmeticDef_1004 e (matrix_linear_exists_lem_470 coreArithmeticDef_928 z j)) *
        ((∏ j, prodDef_102 E (matrix_linear_exists_lem_470 coreArithmeticDef_1502 z j)) * ∏ j, prodDef_102 E (matrix_linear_exists_lem_470 coreArithmeticDef_1384 z j)) := by
  unfold both coreArithmeticDef_1132 prodDef_24
  rw [supp_sum_mem_lem]
  congr 1
  · apply core_arithmetic_eq_lem_7614
    rw [combinatorics_graph_iff_of_inj_lem (ι := Unit) (fun _ => (Equiv.prodSumDistrib (BitHypercube T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold CoreArithmeticNs3538
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodDef_102, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def coreArithmeticDef_8 (cd : ℕ → WittSubspaceNs754 → F) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ CoreArithmeticNs896 × coreArithmeticDef_382 → F) → ConvexMeasureNs1494)
    (R₁ : ((R ⊕ X) ⊕ IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => matrix_linear_exists_lem_470 coreArithmeticDef_2466 z q (.inl r)) j ≤ σ) *
    core_arithmetic_eq_lem_23790 cd R₀ R₁ (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => matrix_linear_exists_lem_470 coreArithmeticDef_2466 z q (.inl r)) (matrix_linear_exists_lem_470 coreArithmeticDef_2466 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2404 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2288 z) (matrix_linear_exists_lem_470 coreArithmeticDef_928 z)
      (matrix_linear_exists_lem_470 coreArithmeticDef_1502 z) (matrix_linear_exists_lem_470 coreArithmeticDef_1384 z)

variable {cd : ℕ → WittSubspaceNs754 → F} {convexMeasureDef_462 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ CoreArithmeticNs896 × coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
  {R₁ : ((R ⊕ X) ⊕ IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F) → ConvexMeasureNs1494}

lemma core_arithmetic_prop_lem_2358 (h₀ : ∀ x, TensorLiouvilleNs178 (R₀ x)) (h₁ : ∀ x, TensorLiouvilleNs178 (R₁ x)) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    TensorLiouvilleNs178 (coreArithmeticDef_8 cd convexMeasureDef_462 σ σ₁ R₀ R₁ z) := by
  unfold coreArithmeticDef_8 core_arithmetic_eq_lem_23790 coreArithmeticDef_414 sumDef_250
  refine TensorLiouvilleNs178.mul (TensorLiouvilleNs178.propIndicator _) (TensorLiouvilleNs178.mul (TensorLiouvilleNs178.propIndicator _) (TensorLiouvilleNs178.mul (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun j => ?_) (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun j => ?_)))
  · exact TensorLiouvilleNs178.mul (TensorLiouvilleNs178.propIndicator _) (TensorLiouvilleNs178.computable_eq_lem_50 (TensorLiouvilleNs178.propIndicator _) (h₀ _))
  · exact TensorLiouvilleNs178.computable_eq_lem_50 (h₁ _) (TensorLiouvilleNs178.propIndicator _)

lemma core_arithmetic_eq_of_sum_lem_30 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [tensor_liouville_eq_of_sum_lem]
  exact tensor_liouville_eq_of_sum_lem_14 (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : BitHypercube T × Q → R → F) (c : BitHypercube T × Q → Bool ⊕ WittSubspaceNs754 → F) (c' : BitHypercube T × B → Bool ⊕ WittSubspaceNs754 → F)
    (y : BitHypercube T × B → R ⊕ X → F) (w : BitHypercube T × Q → CoreArithmeticNs896 × coreArithmeticDef_382 → F) (w' : BitHypercube T × B → IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F) :
    BitHypercube T → IsValidWittAuxiliaryPolynomial Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_eq_lem_58 (Φ : (BitHypercube T → IsValidWittAuxiliaryPolynomial Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [core_arithmetic_eq_of_sum_lem_30]; refine sum_congr rfl fun κ _ => ?_
  rw [core_arithmetic_eq_of_sum_lem_30]; refine sum_congr rfl fun c _ => ?_
  rw [core_arithmetic_eq_of_sum_lem_30]; refine sum_congr rfl fun c' _ => ?_
  rw [core_arithmetic_eq_of_sum_lem_30]; refine sum_congr rfl fun y _ => ?_
  rw [core_arithmetic_eq_of_sum_lem_30]; refine sum_congr rfl fun w _ => ?_
  exact tensor_liouville_eq_of_sum_lem_14 _

theorem core_arithmetic_prop_of_sum_lem_118 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BitHypercube T × B))
    (hcd : ∀ a < card (BitHypercube T × B), ∀ b < card (BitHypercube T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : E 0 = 1) {V : (R → F) → (X → F) → ConvexMeasureNs1494}
    (h₀ : ∀ κ, CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * prodDef_102 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * prodDef_102 E w) (x : BitHypercube T → Q × X → F) :
    ∑ u : BitHypercube T → IsValidWittAuxiliaryPolynomial Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F, coreArithmeticDef_8 cd convexMeasureDef_462 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both coreArithmeticDef_1132 (prodDef_24 E) (fun g => core_arithmetic_eq_zero_lem_8 e (Sum.elim (x g) (u g))) =
      ∑ κ : BitHypercube T × Q → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], prodDef_102 (coreArithmeticDef_382 := coreArithmeticDef_382) (CoreArithmeticNs896 := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_eq_lem_58]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : BitHypercube T × Q → Bool ⊕ WittSubspaceNs754 → F) (c' : BitHypercube T × B → Bool ⊕ WittSubspaceNs754 → F) (y : BitHypercube T × B → R ⊕ X → F)
      (w : BitHypercube T × Q → CoreArithmeticNs896 × coreArithmeticDef_382 → F) (w' : BitHypercube T × B → IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F), matrix_linear_exists_lem_470 coreArithmeticDef_2466 (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) * ∑ c, ∑ c' : BitHypercube T × B → Bool ⊕ WittSubspaceNs754 → F, ∑ y, ∑ w, ∑ w',
    core_arithmetic_eq_lem_23790 cd R₀ R₁ (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (propIndicator (CoreArithmeticNs3538 c c' (fun j => coreArithmeticDef_1004 e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => coreArithmeticDef_1004 e (y j)) *
        ((∏ j, prodDef_102 E (w j)) * ∏ j, prodDef_102 E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [prod_eq_lem_158, coreArithmeticDef_8, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ
    · rw [sum_prod_eq_of_inj_lem_2 (core_arithmetic_le_of_sum_lem_40 hl hσ hB) hcd R₀ R₁ (hw CoreArithmeticNs896) (hw IsAnalyticDetDerivLePred) (inj_eq_lem_380 e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [core_arithmetic_eq_zero_lem_742 hB, zero_mul]

theorem core_arithmetic_prop_lem_1660 {w x s₀ s₁ : ℕ} (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : WittSubspaceNs754 ≃ Fin w)
    (h₀ : IsTensorLiouvilleEqPred58 s₀ R₀) (h₁ : IsTensorLiouvilleEqPred58 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    IsTensorLiouvilleEqPred28 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (CoreArithmeticNs896 × coreArithmeticDef_382) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (IsAnalyticDetDerivLePred × coreArithmeticDef_382)))))) (x * T ^ 2)
      (coreArithmeticDef_8 (T := T) (Q := Q) (B := B) (tensorLiouvilleDef_16 e) convexMeasureDef_462 σ σ₁ R₀ R₁) := by
  subst hw
  have IsCoreArithmeticLtPred24 : card (BitHypercube T) = 2 ^ T := by simp
  have h_step_hyp_13734 : card WittSubspaceNs754 = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have h_step_hyp_18422 : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), LinearRecurrenceNs152 fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := CoreArithmeticNs1730.convexMeasureDef_16 (I := Unit) (sum_le_lem_1144 (σ := σ) hl hR (κ := fun (v : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) q r => v (coreArithmeticDef_2466 q (.inl r)))
    fun q r => lit _)
  have hc : IsTensorLiouvilleEqPred28 (x * T ^ 4) (x * T ^ 2) fun z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F =>
      propIndicator (IsCoreArithmeticEqPred2074 (tensorLiouvilleDef_16 e) (matrix_linear_exists_lem_470 coreArithmeticDef_2404 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2288 z)) := by
    refine (CoreArithmeticNs1730.polynomialRingsDef_20 (I := Unit) (κ := Q × (Bool ⊕ WittSubspaceNs754) ⊕ B × (Bool ⊕ WittSubspaceNs754)) hT
      (f := fun _ y => propIndicator (IsCoreArithmeticEqPred2074 (tensorLiouvilleDef_16 e) (fun (j : BitHypercube T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : BitHypercube T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).core_arithmetic_eq_lem_22754 (Sum.elim (fun p => coreArithmeticDef_2404 p.1 p.2) fun p => coreArithmeticDef_2288 p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @TensorLiouvilleNs122.mono Val.witt_subspace_exists_lem_2 _ _ _ _ _ (@tensor_liouville_eq_lem_76 Val.witt_subspace_exists_lem_2 _ _) le_rfl fun y =>
          (core_arithmetic_eq_zero_lem_194 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (BitHypercube T × (Q × (Bool ⊕ WittSubspaceNs754) ⊕ B × (Bool ⊕ WittSubspaceNs754))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @tensor_liouville_eq_lem_548 Val.witt_subspace_exists_lem_2 _ _ _ _ (@combinatorics_graph_eq_lem_2328 Val.witt_subspace_exists_lem_2 _ (BitHypercube T × Q) (BitHypercube T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, IsCoreArithmeticLtPred24, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, IsCoreArithmeticLtPred24, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, IsCoreArithmeticLtPred24]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, h_step_hyp_13734]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, TensorLiouvilleNs122 (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (CoreArithmeticNs896 × coreArithmeticDef_382) + 10 * s₀))
      fun v : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => propIndicator (v (coreArithmeticDef_2404 q (.inl true)) = 1 ↔ ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => v (coreArithmeticDef_2466 q (.inl r))) *
        coreArithmeticDef_414 R₀ (v (coreArithmeticDef_2404 q (.inl true))) (fun i => v (coreArithmeticDef_2466 q i)) fun i => v (coreArithmeticDef_1502 q i) := by
    intro q
    have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2404 q (.inl true)⟩
    have h_step_hyp_36754 : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact TensorLiouvilleNs122.mul (core_arithmetic_iff_lem_794 (σ := σ₁) hl h_step_hyp_36754 (κ := fun v r => v (coreArithmeticDef_2466 q (.inl r))) (fun r => lit _) (lit (coreArithmeticDef_2404 q (.inl true))))
      (core_arithmetic_eq_lem_5220 h₀ (lit (coreArithmeticDef_2404 q (.inl true))) (fun i => lit (coreArithmeticDef_2466 q i)) fun i => lit (coreArithmeticDef_1502 q i))
  have hbq : ∀ b : B, TensorLiouvilleNs122 (10 * s₁ + 10 * (card (R ⊕ X) + card (IsAnalyticDetDerivLePred × coreArithmeticDef_382)))
      fun v : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => sumDef_250 R₁ (v (coreArithmeticDef_2288 b (.inl true))) (fun i => v (coreArithmeticDef_928 b i)) fun i => v (coreArithmeticDef_1384 b i) := by
    intro b
    have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2288 b (.inl true)⟩
    exact core_arithmetic_eq_lem_23842 h₁ (lit (coreArithmeticDef_2288 b (.inl true))) (fun i => lit (coreArithmeticDef_928 b i)) fun i => lit (coreArithmeticDef_1384 b i)
  have hf := CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (I := Unit) (T := T) (TensorLiouvilleNs122.mul (card_prod_eq_lem_10 hq) (card_prod_eq_lem_10 hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [coreArithmeticDef_8, core_arithmetic_eq_lem_23790, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end CoreArithmeticNs1944

end
end PlacedTensorLiouville.PlaquetteModels
