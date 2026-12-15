module

public import Proofs.CoreArithmetic.PlaquetteModelsSumEq1704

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
lemma inj_eq_lem_380 [Val] (e : R ↪ N) : (coreArithmeticDef_1004 (X := X) e).Injective := fun p p' h => by
  have h1 := (cont_le_lem_6 e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma core_arithmetic_eq_lem_12762 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    LinearRecurrenceNs152 fun z : ι → F => coreArithmeticDef_1004 e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact core_arithmetic_eq_lem_1482 e (fun r => v (.inl r)) n
  | inr i => exact LinearRecurrenceNs152.polynomialRingsDef_42 _

def core_arithmetic_eq_zero_lem_8 (e : R ↪ N) (z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    (Q ⊕ B) × ((Bool ⊕ WittSubspaceNs754) ⊕ N ⊕ X) ⊕ (Q × CoreArithmeticNs896 ⊕ B × IsAnalyticDetDerivLePred) × coreArithmeticDef_382 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (coreArithmeticDef_2404 q t)) (coreArithmeticDef_1004 e fun i => z (coreArithmeticDef_2466 q i)) p.2)
      fun b => Sum.elim (fun t => z (coreArithmeticDef_2288 b t)) (coreArithmeticDef_1004 e fun i => z (coreArithmeticDef_928 b i)) p.2)
    fun p => p.1.elim (fun q => z (coreArithmeticDef_1502 q.1 (q.2, p.2))) fun b => z (coreArithmeticDef_1384 b.1 (b.2, p.2))
lemma abs_eq_lem_520 [Val] (e : R ↪ N) (k) : LinearRecurrenceNs152 fun z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => core_arithmetic_eq_zero_lem_8 e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact haveI : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2404 q (.inl true)⟩; core_arithmetic_eq_lem_12762 e (coreArithmeticDef_2466 q) n
  · exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact haveI : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2288 b (.inl true)⟩; core_arithmetic_eq_lem_12762 e (coreArithmeticDef_928 b) n
  · exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  · exact LinearRecurrenceNs152.polynomialRingsDef_42 _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype WittSubspaceNs754] [Fintype CoreArithmeticNs896] [Fintype IsAnalyticDetDerivLePred] [Fintype coreArithmeticDef_382]

def prodDef_102 {CoreArithmeticNs896 : Type} [Fintype CoreArithmeticNs896] (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (w : CoreArithmeticNs896 × coreArithmeticDef_382 → F) : ConvexMeasureNs1494 := ∏ j, E fun i => w (j, i)

lemma prod_eq_lem_158 (e : R ↪ N) (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    both coreArithmeticDef_1132 (prodDef_24 E) (fun g => core_arithmetic_eq_zero_lem_8 e (z g)) =
      propIndicator (CoreArithmeticNs3538 (matrix_linear_exists_lem_470 coreArithmeticDef_2404 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2288 z) (fun j => coreArithmeticDef_1004 e (matrix_linear_exists_lem_470 coreArithmeticDef_2466 z j)) fun j => coreArithmeticDef_1004 e (matrix_linear_exists_lem_470 coreArithmeticDef_928 z j)) *
        ((∏ j, prodDef_102 E (matrix_linear_exists_lem_470 coreArithmeticDef_1502 z j)) * ∏ j, prodDef_102 E (matrix_linear_exists_lem_470 coreArithmeticDef_1384 z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (BitHypercube T) Q B).symm
    rw [coreArithmeticDef_1132, supp_sum_mem_lem, combinatorics_graph_iff_of_inj_lem (I := fun _ : Unit => BitHypercube T × Q ⊕ BitHypercube T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, CoreArithmeticNs3538]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodDef_24, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def coreArithmeticDef_8 (cd : ℕ → WittSubspaceNs754 → F) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ CoreArithmeticNs896 × coreArithmeticDef_382 → F) → ConvexMeasureNs1494)
    (R₁ : ((R ⊕ X) ⊕ IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => matrix_linear_exists_lem_470 coreArithmeticDef_2466 z q (.inl r)) j ≤ σ) *
    core_arithmetic_eq_lem_23790 cd R₀ R₁ (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => matrix_linear_exists_lem_470 coreArithmeticDef_2466 z q (.inl r)) (matrix_linear_exists_lem_470 coreArithmeticDef_2466 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2404 z) (matrix_linear_exists_lem_470 coreArithmeticDef_2288 z) (matrix_linear_exists_lem_470 coreArithmeticDef_928 z)
      (matrix_linear_exists_lem_470 coreArithmeticDef_1502 z) (matrix_linear_exists_lem_470 coreArithmeticDef_1384 z)

variable {cd : ℕ → WittSubspaceNs754 → F} {convexMeasureDef_462 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ CoreArithmeticNs896 × coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
  {R₁ : ((R ⊕ X) ⊕ IsAnalyticDetDerivLePred × coreArithmeticDef_382 → F) → ConvexMeasureNs1494}

lemma core_arithmetic_prop_lem_2358 (h₀ : ∀ x, TensorLiouvilleNs178 (R₀ x)) (h₁ : ∀ x, TensorLiouvilleNs178 (R₁ x)) (z : BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) :
    TensorLiouvilleNs178 (coreArithmeticDef_8 cd convexMeasureDef_462 σ σ₁ R₀ R₁ z) :=
  (TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => (TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).computable_eq_lem_50 (h₀ _))).mul
    (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => (h₁ _).computable_eq_lem_50 (TensorLiouvilleNs178.propIndicator _))))

lemma core_arithmetic_eq_of_sum_lem_30 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [tensor_liouville_eq_of_sum_lem, tensor_liouville_eq_of_sum_lem_14]

theorem core_arithmetic_prop_of_sum_lem_118 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BitHypercube T × B))
    (hcd : ∀ a < card (BitHypercube T × B), ∀ b < card (BitHypercube T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hE : E 0 = 1) {V : (R → F) → (X → F) → ConvexMeasureNs1494}
    (h₀ : ∀ κ, CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * prodDef_102 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * prodDef_102 E w) (x : BitHypercube T → Q × X → F) :
    ∑ u : BitHypercube T → IsValidWittAuxiliaryPolynomial Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F, coreArithmeticDef_8 cd convexMeasureDef_462 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both coreArithmeticDef_1132 (prodDef_24 E) (fun g => core_arithmetic_eq_zero_lem_8 e (Sum.elim (x g) (u g))) =
      ∑ κ : BitHypercube T × Q → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have polynomial_rings_lt_lem_158 : ∀ (CoreArithmeticNs896 : Type) [Fintype CoreArithmeticNs896], prodDef_102 E (0 : CoreArithmeticNs896 × coreArithmeticDef_382 → F) = 1 := fun CoreArithmeticNs896 _ => prod_eq_one fun _ _ => hE
  simp only [prod_eq_lem_158, core_arithmetic_eq_of_sum_lem_30, tensor_liouville_eq_of_sum_lem_14 (X := BitHypercube T) (S := B) (Λ := IsAnalyticDetDerivLePred × coreArithmeticDef_382)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : BitHypercube T → _ → F, matrix_linear_exists_lem_470 coreArithmeticDef_2466 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      BitHypercube T → ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [coreArithmeticDef_8, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ
  swap
  · simp only [core_arithmetic_eq_zero_lem_742 hκ, zero_mul]
  congr 1
  refine (sum_prod_eq_of_inj_lem_2 (core_arithmetic_le_of_sum_lem_40 hl hσ hκ) hcd R₀ R₁ (polynomial_rings_lt_lem_158 CoreArithmeticNs896) (polynomial_rings_lt_lem_158 IsAnalyticDetDerivLePred) (inj_eq_lem_380 e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem core_arithmetic_prop_lem_1660 {w x s₀ s₁ : ℕ} (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : WittSubspaceNs754 ≃ Fin w)
    (h₀ : IsTensorLiouvilleEqPred58 s₀ R₀) (h₁ : IsTensorLiouvilleEqPred58 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    IsTensorLiouvilleEqPred28 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (CoreArithmeticNs896 × coreArithmeticDef_382) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (IsAnalyticDetDerivLePred × coreArithmeticDef_382)))))) (x * T ^ 2)
      (coreArithmeticDef_8 (T := T) (Q := Q) (B := B) (tensorLiouvilleDef_16 e) convexMeasureDef_462 σ σ₁ R₀ R₁) := by
  have hw' : card WittSubspaceNs754 = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have IsCoreArithmeticLtPred24 : ∀ (I : Type) [Fintype I], card (BitHypercube T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : IsTensorLiouvilleEqPred58 (x * 2 ^ T) fun y : BitHypercube T × ((Q ⊕ B) × (Bool ⊕ WittSubspaceNs754)) → F =>
      propIndicator (IsCoreArithmeticEqPred2074 (tensorLiouvilleDef_16 e) (fun (j : BitHypercube T × Q) t => y (j.1, .inl j.2, t))
        fun (j : BitHypercube T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.witt_subspace_exists_lem_2
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun y => core_arithmetic_eq_zero_lem_194 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine tensor_liouville_eq_lem_548 (combinatorics_graph_eq_lem_2328 e ?_ ?_ (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) ?_
    · rw [IsCoreArithmeticLtPred24, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [IsCoreArithmeticLtPred24, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [IsCoreArithmeticLtPred24, IsCoreArithmeticLtPred24, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (CoreArithmeticNs1730.polynomialRingsDef_20 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).core_arithmetic_eq_lem_22754 (κ := ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) fun p => p.1.elim coreArithmeticDef_2404 coreArithmeticDef_2288 p.2
  have c2 : TensorLiouvilleNs122 (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (CoreArithmeticNs896 × coreArithmeticDef_382) + 10 * s₀)))
      fun z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => ∏ q, propIndicator (z (coreArithmeticDef_2404 q (.inl true)) = 1 ↔
        ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => z (coreArithmeticDef_2466 q (.inl r))) *
        coreArithmeticDef_414 R₀ (z (coreArithmeticDef_2404 q (.inl true))) (fun i => z (coreArithmeticDef_2466 q i)) fun i => z (coreArithmeticDef_1502 q i) := card_prod_eq_lem_10 fun q => by
    have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2404 q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (core_arithmetic_iff_lem_794 hl (by rw [pow_succ]; omega) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _)).mul
      (core_arithmetic_eq_lem_5220 h₀ (LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have matrix_linear_eq_lem_12938 : TensorLiouvilleNs122 (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (IsAnalyticDetDerivLePred × coreArithmeticDef_382))))
      fun z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F => ∏ b,
        sumDef_250 R₁ (z (coreArithmeticDef_2288 b (.inl true))) (fun i => z (coreArithmeticDef_928 b i)) fun i => z (coreArithmeticDef_1384 b i) := card_prod_eq_lem_10 fun b => by
    have : Nonempty (ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382) := ⟨coreArithmeticDef_2288 b (.inl true)⟩
    exact core_arithmetic_eq_lem_23842 h₁ (LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ((CoreArithmeticNs1730.convexMeasureDef_16 (sum_le_lem_1144 (σ := σ) hl hR (κ := fun (z : ConvexMeasureNs106 Q B R X WittSubspaceNs754 CoreArithmeticNs896 IsAnalyticDetDerivLePred coreArithmeticDef_382 → F) q r => z (coreArithmeticDef_2466 q (.inl r)))
    fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)).mul (c1.mul (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (c2.mul matrix_linear_eq_lem_12938)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [coreArithmeticDef_8, core_arithmetic_eq_lem_23790, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (BitHypercube T)))]
  rfl

end CoreArithmeticNs1944

open CoreArithmeticNs214 CoreArithmeticNs1944 in
theorem core_arithmetic_prop_lem_412 [Val] {P : CoreArithmeticStruct58} {k σ₁ nR T CoreArithmeticNs632 x : ℕ} {normSumDef_16 sz : Bool → ℕ} {X coreArithmeticDef_382 Q R : Type} [Fintype X] [Fintype coreArithmeticDef_382]
    [Fintype Q] [Fintype R] {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {f : (X → F) → ConvexMeasureNs1494} {convexMeasureDef_462 : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → ConvexMeasureNs1494} (hV : CoreArithmeticLawsNs P k f convexMeasureDef_462 V) (hR : card R ≤ nR)
    (h : ∀ matrix_linear_mem_of_mvpoly_poly_lem_134, ∃ PolynomialRingsNs748 : ((R ⊕ X) ⊕ Fin (normSumDef_16 matrix_linear_mem_of_mvpoly_poly_lem_134) × coreArithmeticDef_382 → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred58 (sz matrix_linear_mem_of_mvpoly_poly_lem_134) PolynomialRingsNs748 ∧ (∀ x, TensorLiouvilleNs178 (PolynomialRingsNs748 x)) ∧
      ∀ κ, matrix_linear_mem_of_mvpoly_poly_lem_134 = true ∨ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → ∀ x,
        V κ x = ∑ w, PolynomialRingsNs748 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (CoreArithmeticNs632 * 2 ^ T))
    (h3 : (card Q + CoreArithmeticNs632 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    CoreArithmeticNs228 P.MatrixLinearNs718 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + normSumDef_16 false * card coreArithmeticDef_382 + nR + (k + 1) * T) +
            CoreArithmeticNs632 * (sz true + normSumDef_16 true * card coreArithmeticDef_382 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + normSumDef_16 false * card coreArithmeticDef_382 + 3 * T) + CoreArithmeticNs632 * (nR + card X + normSumDef_16 true * card coreArithmeticDef_382 + 3 * T)⟩
      (prodDef_24 (T := T) (J := Q) f) (both (coreArithmeticDef_1132 (J := Q ⊕ Fin CoreArithmeticNs632) (WittSubspaceNs754 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodDef_24 (J := Q × Fin (normSumDef_16 false) ⊕ Fin CoreArithmeticNs632 × Fin (normSumDef_16 true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left CoreArithmeticNs632 hR
  have IsCoreArithmeticLtPred24 : card (BitHypercube T × Fin CoreArithmeticNs632) = CoreArithmeticNs632 * 2 ^ T := by simp [mul_comm]
  have hW : CoreArithmeticNs632 ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨IsValidWittAuxiliaryPolynomial Q (Fin CoreArithmeticNs632) R X (Fin T ⊕ Fin T) (Fin (normSumDef_16 false)) (Fin (normSumDef_16 true)) coreArithmeticDef_382, inferInstance,
    coreArithmeticDef_8 (tensorLiouvilleDef_16 finSumFinEquiv) convexMeasureDef_462 P.σ σ₁ R₀ R₁, core_arithmetic_eq_zero_lem_8 e, ?_,
    (core_arithmetic_prop_lem_1660 hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (core_arithmetic_prop_lem_2358 s₀ s₁ z).abs_le_lem_2132, (core_arithmetic_prop_lem_2358 s₀ s₁ z).tensor_liouville_eq_lem⟩, abs_eq_lem_520 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left CoreArithmeticNs632 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      normSumDef_16 false * card coreArithmeticDef_382 = u, normSumDef_16 true * card coreArithmeticDef_382 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm CoreArithmeticNs632, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BitHypercube T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : BitHypercube T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodDef_24, Fintype.prod_prod_type]
    · rw [core_arithmetic_prop_of_sum_lem_118 hV.1 (IsCoreArithmeticLtPred24 ▸ h2) (abs_lt_lem_328 _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [IsCoreArithmeticLtPred24, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end PlacedTensorLiouville.PlaquetteModels
