module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleStruct44
public import Foundations.TensorSpectrum.CoreArithmeticNs636Zmod156

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def convexMeasureDef_372 (u : Fin n ⊕ K → F) : ℕ := matrixDef_726 fun i => u (.inl i)
def core_arithmetic_ne_zero_lem_632 (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ convexMeasureDef_372 u < convexMeasureDef_372 v then u else v
def diff_deriv_eq_lem (u : Fin n ⊕ K → F) := toLex (convexMeasureDef_372 u, Fintype.equivFin _ u)
lemma core_arithmetic_iff_lem_482 {u v : Fin n ⊕ K → F} : diff_deriv_eq_lem u = diff_deriv_eq_lem v ↔ u = v :=
  ⟨fun h => by simpa [diff_deriv_eq_lem] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma core_arithmetic_eq_zero_lem_666 {u} (l : BitHypercube u × Fin u) (it : BitHypercube u → Fin n ⊕ K → F)
    (h : ∀ p, convexMeasureDef_372 (it p) = convexMeasureDef_372 (it (p + l.1)) → it p = it (p + l.1)) :
    bitonicCompareSwap l (fun p => diff_deriv_eq_lem (it p)) = fun p => diff_deriv_eq_lem (core_arithmetic_ne_zero_lem_632 (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [bitonicCompareSwap, core_arithmetic_ne_zero_lem_632]
  rcases lt_trichotomy (convexMeasureDef_372 (it p)) (convexMeasureDef_372 (it (p + l.1))) with k | k | k
  · have : diff_deriv_eq_lem (it p) ≤ diff_deriv_eq_lem (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : diff_deriv_eq_lem (it (p + l.1)) ≤ diff_deriv_eq_lem (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ convexMeasureDef_372 (it p) < convexMeasureDef_372 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma core_arithmetic_iff_lem_458 {a : F} {p : Prop} : a = propIndicator p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, sum_prod_iff_lem]⟩

lemma core_arithmetic_eq_zero_lem_504 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : LinearRecurrenceNs152 b) (hu : ∀ k, LinearRecurrenceNs152 (u · k))
    (core_arithmetic_eq_lem_15176 : ∀ k, LinearRecurrenceNs152 (v · k)) (ho : ∀ k, LinearRecurrenceNs152 (o · k)) : TensorLiouvilleNs122 (13 * (n + card K + 1)) fun x =>
      propIndicator ((convexMeasureDef_372 (u x) = convexMeasureDef_372 (v x) → u x = v x) ∧ o x = core_arithmetic_ne_zero_lem_632 (b x = 0) (u x) (v x)) := by
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have c := fun (c : F) t => PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 n (fun i => (hu (.inl i)).core_arithmetic_eq_lem_22754 Sum.inl)
    (fun i => (core_arithmetic_eq_lem_15176 (.inl i)).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const c) (w t)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (c 0 0) (tensor_liouville_eq_lem_780 (c 1 1) (tensor_liouville_eq_lem_780
    (tensor_liouville_eq_lem_718 (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (tensor_liouville_eq_lem_718 (w 0) (hb.core_arithmetic_eq_lem_22754 Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (card_eq_lem_458 fun k => tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (w 2) ((hu k).core_arithmetic_eq_lem_22754 Sum.inl) ((core_arithmetic_eq_lem_15176 k).core_arithmetic_eq_lem_22754 Sum.inl) fun a b c => a = 1 → b = c) (tensor_liouville_eq_lem_780
      (tensor_liouville_eq_lem_718 (w 3) ((ho k).core_arithmetic_eq_lem_22754 Sum.inl) ((hu k).core_arithmetic_eq_lem_22754 Sum.inl) fun a b c => a = 1 → b = c)
      (tensor_liouville_eq_lem_718 (w 3) ((ho k).core_arithmetic_eq_lem_22754 Sum.inl) ((core_arithmetic_eq_lem_15176 k).core_arithmetic_eq_lem_22754 Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![propIndicator (convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x)), propIndicator (convexMeasureDef_372 (u x) ≤ convexMeasureDef_372 (v x)), propIndicator (convexMeasureDef_372 (u x) = convexMeasureDef_372 (v x)),
      propIndicator (b x = 0 ↔ convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, core_arithmetic_ne_zero_lem_632]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, core_arithmetic_iff_lem_458, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x)) ∧ (_ ↔ convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x) ∨ convexMeasureDef_372 (u x) = convexMeasureDef_372 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize convexMeasureDef_372 (u x) = A, convexMeasureDef_372 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma core_arithmetic_eq_lem_1652 {T σ : ℕ} (ly : List (BitHypercube (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BitHypercube σ → Fin n ⊕ K → F), (∀ q k, LinearRecurrenceNs152 (it · q k)) → ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494,
    TensorLiouvilleNs180 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = propIndicator (bitonicNetworkValid (fun a => (ofLex a).1) ly fun p =>
        diff_deriv_eq_lem (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, tensor_liouville_eq_lem_788.loc tensor_liouville_eq_lem_76, fun x _ => by simp [bitonicNetworkValid]⟩
  | cons l artin_galois_le_lem_820 ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (BitHypercube σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
    let a : BitHypercube T := fun i => l.1 (i.castAdd σ)
    let a' : BitHypercube σ := fun i => l.1 (i.natAdd T)
    have z : LinearRecurrenceNs152 fun x : BitHypercube T × (ι ⊕ Option (BitHypercube σ × (Fin n ⊕ K))) → F => x (0, .inr none) := LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (prod_eq_lem_326 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 z z z fun a _ _ => a = 0)
      (card_eq_lem_458 fun q : BitHypercube σ => core_arithmetic_eq_zero_lem_504 (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).core_arithmetic_eq_lem_22754 fun i => (0, .inl i)) (fun k => (hi (q + a') k).core_arithmetic_eq_lem_22754 fun i => (a, .inl i))
      fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : BitHypercube T → Option (BitHypercube σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, add_zero, Sum.elim_inl, Sum.elim_inr, hx, bitonicNetworkValid, core_arithmetic_iff_lem_482]
    have ap : ∀ p : BitHypercube (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 (fun g o => o.elim 0 fun o =>
      core_arithmetic_ne_zero_lem_632 (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ?_, fun ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_⟩
    · have linear_recurrence_eq_lem_320 := fun p : BitHypercube (T + σ) => (linear_recurrence_eq_lem_486 fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (linear_recurrence_eq_lem_320 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(linear_recurrence_eq_lem_486 g).1, congrFun ((linear_recurrence_eq_lem_486 g).2 q).2 k]
      · rw [core_arithmetic_eq_zero_lem_666 l _ fun p => (linear_recurrence_eq_lem_320 p).1]
        convert linear_recurrence_eq_lem_500 using 3 with p
        rw [(linear_recurrence_eq_lem_320 p).2, ap]; rfl
    · subst linear_recurrence_eq_lem_486
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := linear_recurrence_eq_lem_500 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [core_arithmetic_eq_zero_lem_666 l _ linear_recurrence_eq_lem_500] at linear_recurrence_eq_lem_320
        convert linear_recurrence_eq_lem_320 using 3 with p
        simp only [Option.elim, ap]; rfl

theorem abs_lt_lem_260 : IsTensorLiouvilleExistsPred48 := fun ι J WittSubspaceNs754 Kv _ _ _ σ T ad tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176 => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, tensor_liouville_eq_lem_788.loc tensor_liouville_eq_lem_76, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow matrix_eq_zero_lem_168, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ BitHypercube τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : BitHypercube τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := CoreArithmeticNs636.core_arithmetic_eq_lem_4922 (T + τ)
  let q := (Fintype.equivFin WittSubspaceNs754).symm
  obtain ⟨Θ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_eq_lem_1652 ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, core_arithmetic_eq_lem_15176 _ _])
  refine ⟨Θ, tensor_liouville_eq_lem_788.mono linear_recurrence_eq_lem_486 ?_, fun x hx => (linear_recurrence_eq_lem_500 x hx).trans (core_arithmetic_eq_lem_7614 ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card WittSubspaceNs754 + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card WittSubspaceNs754 + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [core_arithmetic_iff_lem_482]
  simp only [diff_deriv_eq_lem, ofLex_toLex, convexMeasureDef_372, Sum.elim_inl, Comp.inj_eq_lem_192.eq_iff, hd.forall]
  have : ∀ u v : WittSubspaceNs754 → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem core_arithmetic_eq_lem_12736 : IsTensorLiouvilleLePred2 := fun ι J WittSubspaceNs754 Kv _ _ _ σ tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176 => by
  obtain ⟨Θ, h1, h2⟩ := abs_lt_lem_260 ι J WittSubspaceNs754 Kv σ 0 nofun tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_614 (tensor_liouville_eq_lem_290 h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end PlacedTensorLiouville.PlaquetteModels
