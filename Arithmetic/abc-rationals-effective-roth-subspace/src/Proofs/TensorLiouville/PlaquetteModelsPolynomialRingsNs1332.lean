module

public import Proofs.TensorLiouville.PlaquetteModelsAbsLt478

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

namespace TensorLiouvilleNs94

def PolynomialRingsNs1332 (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => tensorLiouvilleDef_30 v b = tensorLiouvilleDef_30 v' b
def IsTensorLiouvilleEqPred {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', PolynomialRingsNs1332 ch v v' → d v e = d v' e

structure WittSubspaceNs1120 (St E combinatoricsGraphDef_198 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → combinatoricsGraphDef_198 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace WittSubspaceNs1120
variable {St CoreArithmeticNs2534 E combinatoricsGraphDef_198 Y IsCoreArithmeticEqPred2670 MatrixLinearNs1998 ι : Type} [Fintype E] [Fintype IsCoreArithmeticEqPred2670] [Fintype combinatoricsGraphDef_198] (S : WittSubspaceNs1120 St E combinatoricsGraphDef_198 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : ConvexMeasureNs1494 :=
  ∑ d : Fin 4 → E → F, propIndicator (IsTensorLiouvilleEqPred (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def PolynomialRingsNs410 (Q : combinatoricsGraphDef_198 → ℕ → Prop) (st : IsCoreArithmeticEqPred2670 → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def abs_sum_exists_of_deg_lem [Fintype St] (i : ℕ) (Q : combinatoricsGraphDef_198 → ℕ → Prop) (x : IsCoreArithmeticEqPred2670 → Fin 4 → Y → F) : ConvexMeasureNs1494 :=
  ∑ st : IsCoreArithmeticEqPred2670 → St, propIndicator (S.PolynomialRingsNs410 Q st) * ∏ b, S.term i (st b) (x b)
def tensorLiouvilleDef_48 (st : IsCoreArithmeticEqPred2670 → St) (ch : Option Bool) (p : IsCoreArithmeticEqPred2670 × E) : F := S.mask (st p.1) ch p.2
def ArtinGaloisStruct2 (i : ℕ) (v : Fin 4) (st : IsCoreArithmeticEqPred2670 → St) (x : IsCoreArithmeticEqPred2670 → Y → F) (d : IsCoreArithmeticEqPred2670 × E → F) : ConvexMeasureNs1494 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma sum_prod_eq_lem_154 (st : IsCoreArithmeticEqPred2670 → St) (ch) : wt (S.tensorLiouvilleDef_48 st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma prod_prop_of_sum_lem_6 (i : ℕ) (st : IsCoreArithmeticEqPred2670 → St) (x : IsCoreArithmeticEqPred2670 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → IsCoreArithmeticEqPred2670 × E → F, propIndicator (IsTensorLiouvilleEqPred (S.tensorLiouvilleDef_48 st) d) * ∏ v, S.ArtinGaloisStruct2 i v st (x · v) (d v) := by
  simp only [term, ← sum_prod_eq_lem_138]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_eq_lem_438, prod_comm]
  refine congrArg₂ _ (core_arithmetic_eq_lem_7614 ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def tensorLiouvilleDef_16 (enc : St → CoreArithmeticNs2534) (dec : CoreArithmeticNs2534 → St) : WittSubspaceNs1120 CoreArithmeticNs2534 E combinatoricsGraphDef_198 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma tensor_liouville_eq_lem_726 [Fintype St] [Fintype CoreArithmeticNs2534] {enc : St → CoreArithmeticNs2534} {dec : CoreArithmeticNs2534 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : IsCoreArithmeticEqPred2670 → Fin 4 → Y → F) : (S.tensorLiouvilleDef_16 enc dec).abs_sum_exists_of_deg_lem i Q x = S.abs_sum_exists_of_deg_lem i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, tensorLiouvilleDef_16, hb, tensor_liouville_eq_zero_lem_62]
  · simp only [PolynomialRingsNs410, term, tensorLiouvilleDef_16, h, if_true]

def TensorLiouvilleStruct34 (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) (v : Fin 4) (y : MatrixLinearNs1998 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure SchemesCurvesNs180 (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 fun c => S.mask c ch)
  flag : TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 S.flag)
  τ : ∀ v, TensorLiouvilleNs92 V i (S.TensorLiouvilleStruct34 v)

lemma abs_le_lem_1108 [Fintype MatrixLinearNs1998] [Fintype Y] (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) {a R : ℕ} (h1 : card MatrixLinearNs1998 + card combinatoricsGraphDef_198 ≤ a)
    (h2 : card MatrixLinearNs1998 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.ConvexMeasureNs74 i φ → S.SchemesCurvesNs180 V i := by
  obtain ⟨φ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := abs_le_lem_804 (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, matrix_linear_prop_lem_2 fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, matrix_linear_prop_lem_2 S.flag⟩) fun v => ⟨_, S.TensorLiouvilleStruct34 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (MatrixLinearNs1998 ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (MatrixLinearNs1998 ⊕ combinatoricsGraphDef_198) ≤ a)
      · exact (by simpa using h2 : card (MatrixLinearNs1998 ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (tensor_liouville_eq_zero_lem_30 _ y)).trans_le (by simp)
      · exact (congrArg abs (tensor_liouville_eq_zero_lem_30 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, linear_recurrence_eq_lem_486, fun V i h => ⟨fun ch => linear_recurrence_eq_lem_500 V i h (.inl ch), linear_recurrence_eq_lem_500 V i h (.inr (.inl ())),
    fun v => linear_recurrence_eq_lem_500 V i h (.inr (.inr v))⟩⟩

section h_step_hyp_18432
variable [V : Val] {S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F}

lemma tensor_liouville_eq_lem_212 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) (Q : combinatoricsGraphDef_198 → ℕ → Prop) :
    TensorLiouvilleNs122 (5000 * (card combinatoricsGraphDef_198 + 1) * (card IsCoreArithmeticEqPred2670 + 1)) fun x => propIndicator (S.PolynomialRingsNs410 Q (cd x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_682 hS.flag hc (card_eq_lem_458 fun k : combinatoricsGraphDef_198 => tensor_liouville_eq_lem_28 (a := fun x b => x (.inr (b, k)))
    (fun b => LinearRecurrenceNs152.polynomialRingsDef_42 _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card IsCoreArithmeticEqPred2670 * card combinatoricsGraphDef_198)]

lemma tensor_liouville_eq_lem_904 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) (v : Fin 4) {y : (ι → F) → IsCoreArithmeticEqPred2670 → Y → F}
    (hy : ∀ b k, LinearRecurrenceNs152 (y · b k)) {d : (ι → F) → IsCoreArithmeticEqPred2670 × E → F} (hd : ∀ p, LinearRecurrenceNs152 (d · p)) :
    TensorLiouvilleNs122 (card IsCoreArithmeticEqPred2670) fun x => S.ArtinGaloisStruct2 i v (cd x) (y x) (d x) :=
  tensor_liouville_eq_lem_548 (card_prod_eq_lem_10 fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma tensor_liouville_eq_lem_344 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) {d : (ι → F) → Fin 4 → IsCoreArithmeticEqPred2670 × E → F}
    (hd : ∀ v p, LinearRecurrenceNs152 (d · v p)) : TensorLiouvilleNs122 (3 * card IsCoreArithmeticEqPred2670 + 51 * card (IsCoreArithmeticEqPred2670 × E)) fun x => propIndicator (IsTensorLiouvilleEqPred (S.tensorLiouvilleDef_48 (cd x)) (d x)) := by
  have := card_eq_lem_458 fun ch : Option Bool => tensor_liouville_eq_lem_682 (hS.mask ch) hc (card_eq_lem_458 fun p : IsCoreArithmeticEqPred2670 × E =>
    card_eq_lem_458 fun v : Fin 4 => card_eq_lem_458 fun v' : Fin 4 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr p)) ((hd v p).core_arithmetic_eq_lem_22754 Sum.inl)
      ((hd v' p).core_arithmetic_eq_lem_22754 Sum.inl) fun m a b => m = 1 → PolynomialRingsNs1332 ch v v' → a = b)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => core_arithmetic_eq_lem_7614 ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma tensor_liouville_eq_lem_234 [Fintype MatrixLinearNs1998] (hS : S.SchemesCurvesNs180 V i) (Q : combinatoricsGraphDef_198 → ℕ → Prop) {y : (ι → F) → IsCoreArithmeticEqPred2670 → Fin 4 → Y → F}
    (hy : ∀ b v k, LinearRecurrenceNs152 (y · b v k)) : TensorLiouvilleNs122 (card (IsCoreArithmeticEqPred2670 × MatrixLinearNs1998) + 5000 * (card combinatoricsGraphDef_198 + 2) * (card IsCoreArithmeticEqPred2670 + 1) + 55 * card (IsCoreArithmeticEqPred2670 × E))
      fun x => S.abs_sum_exists_of_deg_lem i Q (y x) := by
  let A := (ι ⊕ IsCoreArithmeticEqPred2670 × MatrixLinearNs1998) ⊕ Fin 4 × IsCoreArithmeticEqPred2670 × E
  have h1 : TensorLiouvilleNs122 _ fun x : A → F => propIndicator (IsTensorLiouvilleEqPred (S.tensorLiouvilleDef_48 fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.ArtinGaloisStruct2 i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (tensor_liouville_eq_lem_344 hS (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _).mul (card_prod_eq_lem_10 fun v => tensor_liouville_eq_lem_904 hS (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) v
      (fun b k => (hy b v k).core_arithmetic_eq_lem_22754 fun j => (.inl (.inl j) : A)) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have h2 := tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_212 (ι := ι ⊕ IsCoreArithmeticEqPred2670 × MatrixLinearNs1998) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) Q).mul
    (tensor_liouville_prop_of_card_sum_lem h1))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [abs_sum_exists_of_deg_lem, prod_prop_of_sum_lem_6, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_eq_lem_208]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_eq_lem_208 (A := Fin 4)]
end h_step_hyp_18432
end WittSubspaceNs1120
end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
