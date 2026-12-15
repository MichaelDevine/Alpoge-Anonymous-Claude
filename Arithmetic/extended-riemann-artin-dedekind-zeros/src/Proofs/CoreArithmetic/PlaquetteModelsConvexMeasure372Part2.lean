module

public import Proofs.CoreArithmetic.PlaquetteModelsTensorLiouvilleStruct44
public import Foundations.TensorSpectrum.CoreArithmeticNs636Zmod156Part2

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
lemma core_arithmetic_iff_lem_482 {u v : Fin n ⊕ K → F} : diff_deriv_eq_lem u = diff_deriv_eq_lem v ↔ u = v := by
  simp +contextual [diff_deriv_eq_lem]

private lemma core_arithmetic_iff_lem_904 (u : Fin n ⊕ K → F) : (ofLex (diff_deriv_eq_lem u)).1 = convexMeasureDef_372 u := rfl

private lemma core_arithmetic_iff_lem_892 {T σ : ℕ} (c : BitHypercube (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma core_arithmetic_eq_zero_lem_666 {u} (l : BitHypercube u × Fin u) (it : BitHypercube u → Fin n ⊕ K → F)
    (h : ∀ p, convexMeasureDef_372 (it p) = convexMeasureDef_372 (it (p + l.1)) → it p = it (p + l.1)) :
    bitonicCompareSwap l (fun p => diff_deriv_eq_lem (it p)) = fun p => diff_deriv_eq_lem (core_arithmetic_ne_zero_lem_632 (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [bitonicCompareSwap, core_arithmetic_ne_zero_lem_632]
  rcases lt_trichotomy (convexMeasureDef_372 (it p)) (convexMeasureDef_372 (it (p + l.1))) with e | e | e
  · have : diff_deriv_eq_lem (it p) ≤ diff_deriv_eq_lem (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : diff_deriv_eq_lem (it (p + l.1)) ≤ diff_deriv_eq_lem (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma core_arithmetic_iff_lem_458 {a : F} {p : Prop} : a = propIndicator p ↔ (a = 1 ↔ p) := by
  unfold propIndicator; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma core_arithmetic_eq_zero_lem_504 {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : LinearRecurrenceNs152 b) (hu : ∀ k, LinearRecurrenceNs152 (u · k))
    (core_arithmetic_eq_lem_15176 : ∀ k, LinearRecurrenceNs152 (v · k)) (ho : ∀ k, LinearRecurrenceNs152 (o · k)) : TensorLiouvilleNs122 (13 * (n + card K + 1)) fun x =>
      propIndicator ((convexMeasureDef_372 (u x) = convexMeasureDef_372 (v x) → u x = v x) ∧ o x = core_arithmetic_ne_zero_lem_632 (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, LinearRecurrenceNs152 (f · k)) → ∀ k,
      LinearRecurrenceNs152 fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).core_arithmetic_eq_lem_22754 _
  have W (j : Fin 4) : LinearRecurrenceNs152 fun y : ι ⊕ Fin 4 → F => y (.inr j) := LinearRecurrenceNs152.polynomialRingsDef_42 _
  have c (i : Fin 4) (t : F) :=
    TensorLiouvilleNs80.TensorLiouvilleStruct24 n (fun k => L hu (.inl k)) (fun k => L core_arithmetic_eq_lem_15176 (.inl k)) ((W 0).map fun _ => t) (W i)
  have matrix_linear_le_lem_662 : (0 : F) ≠ 1 := by decide
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780
    (c 0 0) (c 1 1))
    (tensor_liouville_eq_lem_718 (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (tensor_liouville_eq_lem_718 (W 3) (hb.core_arithmetic_eq_lem_22754 Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (card_eq_lem_458 fun k => tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 (W 2) (L hu k) (L core_arithmetic_eq_lem_15176 k) fun r s t => r = 1 → s = t)
      (tensor_liouville_eq_lem_718 (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (tensor_liouville_eq_lem_718 (W 3) (L ho k) (L core_arithmetic_eq_lem_15176 k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![propIndicator (convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x)), propIndicator (convexMeasureDef_372 (u x) ≤ convexMeasureDef_372 (v x)), propIndicator (convexMeasureDef_372 (u x) = convexMeasureDef_372 (v x)),
      propIndicator (b x = 0 ↔ convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [propIndicator, convexMeasureDef_372, matrix_linear_le_lem_662]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ convexMeasureDef_372 (u x) < convexMeasureDef_372 (v x)) <;> simp [propIndicator, matrix_linear_le_lem_662, core_arithmetic_ne_zero_lem_632, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [core_arithmetic_iff_lem_458, convexMeasureDef_372] <;> grind

lemma core_arithmetic_eq_lem_1652 {T σ : ℕ} (ly : List (BitHypercube (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → BitHypercube σ → Fin n ⊕ K → F), (∀ q k, LinearRecurrenceNs152 (it · q k)) → ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494,
    TensorLiouvilleNs180 (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = propIndicator (bitonicNetworkValid (fun a => (ofLex a).1) ly fun p =>
        diff_deriv_eq_lem (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (BitHypercube (T + σ) × Fin (T + σ))) (f : BitHypercube (T + σ) → Fin n ⊕ K → F) :
        bitonicNetworkValid (fun a => (ofLex a).1) ly fun p => diff_deriv_eq_lem (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l artin_galois_le_lem_820 ih => exact ⟨fun p _ => congrArg diff_deriv_eq_lem (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [bitonicCompareSwap, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, tensor_liouville_eq_lem_788.loc tensor_liouville_eq_lem_76, fun x _ => by simp [hP, core_arithmetic_eq_zero_lem_194]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, tensor_liouville_eq_lem_788.loc tensor_liouville_eq_lem_76, fun x _ => by simp [bitonicNetworkValid, core_arithmetic_eq_zero_lem_194]⟩
  | cons l artin_galois_le_lem_820 ih =>
    intro ι ad it core_arithmetic_le_of_exp_norm_lem
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ BitHypercube σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
    obtain ⟨l1, sqrtNormIntegralDef⟩ := l
    have : Nonempty (BitHypercube T × (ι ⊕ BitHypercube σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : BitHypercube σ) : LinearRecurrenceNs152 fun y : BitHypercube T × (ι ⊕ BitHypercube σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q sqrtNormIntegralDef := by
      induction sqrtNormIntegralDef using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.const _]
    set a : BitHypercube T := fun i => l1 (i.castAdd σ)
    set a' : BitHypercube σ := fun i => l1 (i.natAdd T)
    refine ⟨_, tensor_liouville_eq_lem_788.mono (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (prod_eq_lem_326 (card_prod_eq_lem_10 fun q => core_arithmetic_eq_zero_lem_504 (hb q)
      (fun k => (core_arithmetic_le_of_exp_norm_lem q k).core_arithmetic_eq_lem_22754 fun i => (0, .inl i))
      (fun k => (core_arithmetic_le_of_exp_norm_lem (q + a') k).core_arithmetic_eq_lem_22754 fun i => (a, .inl i))
      fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (BitHypercube σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← prod_eq_lem_524, ← sum_prod_iff_lem_12]
    refine TensorLiouvilleNs80.sum_eq_lem_2570 (fun g r => core_arithmetic_ne_zero_lem_632 (Fin.append g r.1 sqrtNormIntegralDef = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : BitHypercube T) (q : BitHypercube σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [bitonicNetworkValid, core_arithmetic_iff_lem_904, core_arithmetic_iff_lem_482, core_arithmetic_iff_lem_892, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, core_arithmetic_eq_zero_lem_666 (l1, sqrtNormIntegralDef)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem abs_lt_lem_260 : IsTensorLiouvilleExistsPred48 := by
  intro ι J WittSubspaceNs754 Kv _ _ _ σ T ad tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176
  rcases isEmpty_or_nonempty J with h_lt_hyp_1466 | h_lt_hyp_1466
  · exact ⟨_, tensor_liouville_eq_lem_788.loc tensor_liouville_eq_lem_76, fun x _ => by simp [core_arithmetic_eq_zero_lem_194]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := BitHypercube τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : BitHypercube τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, h_step_hyp_21018, hs⟩ := CoreArithmeticNs636.core_arithmetic_eq_lem_4922 (T + τ)
  obtain ⟨Θ, hΘ, h_step_hyp_55546⟩ := core_arithmetic_eq_lem_1652 (n := card WittSubspaceNs754) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin WittSubspaceNs754).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, core_arithmetic_eq_lem_15176 _ _]
  refine ⟨Θ, tensor_liouville_eq_lem_788.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      h_step_hyp_21018.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow matrix_eq_zero_lem_168; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card WittSubspaceNs754 + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card WittSubspaceNs754 + card Kv + 1))]
  rw [h_step_hyp_55546 x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine core_arithmetic_eq_lem_7614 ?_
  simp only [core_arithmetic_iff_lem_904, core_arithmetic_iff_lem_482, convexMeasureDef_372, Sum.elim_inl, inj_eq_lem_192.eq_iff, core_arithmetic_iff_lem_892,
    (Fintype.equivFin WittSubspaceNs754).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem core_arithmetic_eq_lem_12736 : IsTensorLiouvilleLePred2 := by
  intro ι J WittSubspaceNs754 Kv _ _ _ σ tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176
  obtain ⟨Θ, hΘ, e⟩ := abs_lt_lem_260 ι J WittSubspaceNs754 Kv σ 0 Fin.elim0 tag val matrix_eq_zero_lem_168 ht core_arithmetic_eq_lem_15176
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 (tensor_liouville_eq_lem_290 hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end PlacedTensorLiouville.PlaquetteModels
