module
public import Proofs.TensorLiouville.PlaquetteModelsAbsLt478Part2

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
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma prod_prop_of_sum_lem_6 (i : ℕ) (st : IsCoreArithmeticEqPred2670 → St) (x : IsCoreArithmeticEqPred2670 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → IsCoreArithmeticEqPred2670 × E → F, propIndicator (IsTensorLiouvilleEqPred (S.tensorLiouvilleDef_48 st) d) * ∏ v, S.ArtinGaloisStruct2 i v st (x · v) (d v) := by
  let eqv : (IsCoreArithmeticEqPred2670 → Fin 4 → E → F) ≃ (Fin 4 → IsCoreArithmeticEqPred2670 × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sum_prod_eq_lem_138 (X := fun _ : IsCoreArithmeticEqPred2670 => Fin 4 → E → F)
    (fun b d => propIndicator (IsTensorLiouvilleEqPred (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, prod_eq_lem_438, Finset.prod_comm]
  congr 1
  exact core_arithmetic_eq_lem_7614 ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def tensorLiouvilleDef_16 (enc : St → CoreArithmeticNs2534) (dec : CoreArithmeticNs2534 → St) : WittSubspaceNs1120 CoreArithmeticNs2534 E combinatoricsGraphDef_198 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma tensor_liouville_eq_lem_622 {enc : St → CoreArithmeticNs2534} {dec : CoreArithmeticNs2534 → St} (i : ℕ) (c : CoreArithmeticNs2534) (x : Fin 4 → Y → F) :
    (S.tensorLiouvilleDef_16 enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term tensorLiouvilleDef_16
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, tensor_liouville_eq_zero_lem_62, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma tensor_liouville_eq_lem_726 [Fintype St] [Fintype CoreArithmeticNs2534] {enc : St → CoreArithmeticNs2534} {dec : CoreArithmeticNs2534 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : IsCoreArithmeticEqPred2670 → Fin 4 → Y → F) : (S.tensorLiouvilleDef_16 enc dec).abs_sum_exists_of_deg_lem i Q x = S.abs_sum_exists_of_deg_lem i Q x := by
  have hinj : Function.Injective fun st : IsCoreArithmeticEqPred2670 → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [tensor_liouville_eq_lem_622, hb, ↓reduceIte]), mul_zero]
  · simp only [tensor_liouville_eq_lem_622]
    simp only [PolynomialRingsNs410, tensorLiouvilleDef_16, Function.comp_apply, h, ↓reduceIte]

def TensorLiouvilleStruct34 (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) (v : Fin 4) (y : MatrixLinearNs1998 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure SchemesCurvesNs180 (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 fun c => S.mask c ch)
  flag : TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 S.flag)
  τ : ∀ v, TensorLiouvilleNs92 V i (S.TensorLiouvilleStruct34 v)

lemma abs_le_lem_1108 [Fintype MatrixLinearNs1998] [Fintype Y] (S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y) {a R : ℕ} (h1 : card MatrixLinearNs1998 + card combinatoricsGraphDef_198 ≤ a)
    (h2 : card MatrixLinearNs1998 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.ConvexMeasureNs74 i φ → S.SchemesCurvesNs180 V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → AbsAbsStruct :=
    Sum.elim (fun ch => { κ := MatrixLinearNs1998 ⊕ E, ψ := matrix_linear_prop_lem_2 fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := MatrixLinearNs1998 ⊕ combinatoricsGraphDef_198, ψ := matrix_linear_prop_lem_2 S.flag }) fun v => { κ := MatrixLinearNs1998 ⊕ Y ⊕ E, ψ := S.TensorLiouvilleStruct34 v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (MatrixLinearNs1998 ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (MatrixLinearNs1998 ⊕ combinatoricsGraphDef_198) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (MatrixLinearNs1998 ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := tensor_liouville_eq_zero_lem_30 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := tensor_liouville_eq_zero_lem_30 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := abs_le_lem_804 (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section h_step_hyp_18432
variable [V : Val] {S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F}

lemma tensor_liouville_eq_lem_212 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) (Q : combinatoricsGraphDef_198 → ℕ → Prop) :
    TensorLiouvilleNs122 (5000 * (card combinatoricsGraphDef_198 + 1) * (card IsCoreArithmeticEqPred2670 + 1)) fun x => propIndicator (S.PolynomialRingsNs410 Q (cd x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_682 (s := card combinatoricsGraphDef_198 * (4000 * (card IsCoreArithmeticEqPred2670 + 1))) hS.flag hc
    (card_eq_lem_458 fun k => tensor_liouville_eq_lem_28 (a := fun z b => z (.inr (b, k))) (fun b => LinearRecurrenceNs152.polynomialRingsDef_42 _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma tensor_liouville_eq_lem_904 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) (v : Fin 4) {y : (ι → F) → IsCoreArithmeticEqPred2670 → Y → F}
    (hy : ∀ b k, LinearRecurrenceNs152 (y · b k)) {d : (ι → F) → IsCoreArithmeticEqPred2670 × E → F} (hd : ∀ p, LinearRecurrenceNs152 (d · p)) :
    TensorLiouvilleNs122 (card IsCoreArithmeticEqPred2670) fun x => S.ArtinGaloisStruct2 i v (cd x) (y x) (d x) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (card_prod_eq_lem_10 fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma tensor_liouville_eq_lem_344 (hS : S.SchemesCurvesNs180 V i) (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) {d : (ι → F) → Fin 4 → IsCoreArithmeticEqPred2670 × E → F}
    (hd : ∀ v p, LinearRecurrenceNs152 (d · v p)) : TensorLiouvilleNs122 (3 * card IsCoreArithmeticEqPred2670 + 51 * card (IsCoreArithmeticEqPred2670 × E)) fun x => propIndicator (IsTensorLiouvilleEqPred (S.tensorLiouvilleDef_48 (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, TensorLiouvilleNs122 (card (IsCoreArithmeticEqPred2670 × E) + (card IsCoreArithmeticEqPred2670 + card (IsCoreArithmeticEqPred2670 × E) * (4 * (4 * 1)))) fun x =>
      propIndicator (∀ (p : IsCoreArithmeticEqPred2670 × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → PolynomialRingsNs1332 ch v v' → d x v p = d x v' p) :=
    fun ch => tensor_liouville_eq_lem_682 (hS.mask ch) hc (card_eq_lem_458 fun p => card_eq_lem_458 fun v => card_eq_lem_458 fun v' =>
      tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr p)) ((hd v p).core_arithmetic_eq_lem_22754 Sum.inl) ((hd v' p).core_arithmetic_eq_lem_22754 Sum.inl)
        fun a b c => a = 1 → PolynomialRingsNs1332 ch v v' → b = c)
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (card_eq_lem_458 H) fun x => core_arithmetic_eq_lem_7614 ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma tensor_liouville_eq_lem_234 [Fintype MatrixLinearNs1998] (hS : S.SchemesCurvesNs180 V i) (Q : combinatoricsGraphDef_198 → ℕ → Prop) {y : (ι → F) → IsCoreArithmeticEqPred2670 → Fin 4 → Y → F}
    (hy : ∀ b v k, LinearRecurrenceNs152 (y · b v k)) : TensorLiouvilleNs122 (card (IsCoreArithmeticEqPred2670 × MatrixLinearNs1998) + 5000 * (card combinatoricsGraphDef_198 + 2) * (card IsCoreArithmeticEqPred2670 + 1) + 55 * card (IsCoreArithmeticEqPred2670 × E))
      fun x => S.abs_sum_exists_of_deg_lem i Q (y x) := by
  have inner := (tensor_liouville_eq_lem_344 hS (cd := fun (z : (ι ⊕ IsCoreArithmeticEqPred2670 × MatrixLinearNs1998) ⊕ Fin 4 × IsCoreArithmeticEqPred2670 × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => LinearRecurrenceNs152.polynomialRingsDef_42 _) (d := fun z v p => z (.inr (v, p))) fun v p => LinearRecurrenceNs152.polynomialRingsDef_42 _).mul
    (card_prod_eq_lem_10 fun v => tensor_liouville_eq_lem_904 hS (fun b k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).core_arithmetic_eq_lem_22754 _)
      (d := fun z p => z (.inr (v, p))) fun p => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have top := tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_212 hS (cd := fun (z : ι ⊕ IsCoreArithmeticEqPred2670 × MatrixLinearNs1998 → F) b k => z (.inr (b, k))) (fun b k => LinearRecurrenceNs152.polynomialRingsDef_42 _) Q).mul
    (tensor_liouville_prop_of_card_sum_lem inner))
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 top fun x => ?_) ?_
  · simp only [abs_sum_exists_of_deg_lem, prod_prop_of_sum_lem_6]
    refine (Fintype.sum_equiv (Equiv.curry IsCoreArithmeticEqPred2670 MatrixLinearNs1998 F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (IsCoreArithmeticEqPred2670 × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end h_step_hyp_18432
end WittSubspaceNs1120
end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
