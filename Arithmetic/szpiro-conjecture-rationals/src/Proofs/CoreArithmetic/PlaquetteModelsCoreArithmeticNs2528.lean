module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1976

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

def CoreArithmeticNs2528 {ι κ : Type} (ArtinGaloisNs636 : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred58 s Φ ∧ ∀ x, ArtinGaloisNs636 x → ∀ b, Φ (Sum.elim x b) = propIndicator (b = g x)

variable {ι κ μ : Type} {ArtinGaloisNs636 : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma CoreArithmeticNs2252.on (h : CoreArithmeticNs2252 s a) : CoreArithmeticNs2528 ArtinGaloisNs636 s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma CoreArithmeticNs2528.le {a' : (ι → F) → κ → F} (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (hs : s ≤ s') (e : ∀ x, ArtinGaloisNs636 x → a' x = a x) :
    CoreArithmeticNs2528 ArtinGaloisNs636 s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, tensor_liouville_eq_lem_548 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma CoreArithmeticNs2528.ext (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) {Ψ : (κ ⊕ μ → F) → ConvexMeasureNs1494} (h' : IsTensorLiouvilleEqPred58 s' Ψ)
    (e : ∀ x, ArtinGaloisNs636 x → ∀ b, Ψ (Sum.elim (a x) b) = propIndicator (b = g x)) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (tensor_liouville_eq_lem_614 h1 (Sum.map id .inl)).mul (tensor_liouville_eq_lem_614 h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, core_arithmetic_eq_zero_lem_194 rfl, one_mul]
    exact core_arithmetic_eq_lem_7614 (by simp [funext_iff, ← q])
  · rw [core_arithmetic_eq_zero_lem_742 q, zero_mul, core_arithmetic_eq_zero_lem_742 fun o => q (by rw [o]; rfl)]

lemma CoreArithmeticNs2528.core_arithmetic_eq_lem_22220 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) {f : (κ → F) → μ → F} (h' : CoreArithmeticNs2252 s' f) (e : ∀ x, ArtinGaloisNs636 x → g x = f (a x)) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma CoreArithmeticNs2528.proj [Fintype κ] [Fintype μ] (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (r : μ → κ) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_614 h1 (Sum.map .inl id)).mul (core_arithmetic_eq_lem_4814 (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_exists_lem_338, Sum.elim_inl, Sum.elim_inr]

lemma CoreArithmeticNs2528.tensor_liouville_prop_lem_132 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a)
    (matrix_linear_eq_lem_6312 : (κ → F) → Q → K → F) (det_le_lem_16 : (κ → F) → D → K → F) (matrix_det_le_of_prod_lem_2 : (κ → F) → D → V → F)
    (lq : ∀ j k, LinearRecurrenceNs152 (matrix_linear_eq_lem_6312 · j k)) (ld : ∀ j k, LinearRecurrenceNs152 (det_le_lem_16 · j k)) (lv : ∀ j k, LinearRecurrenceNs152 (matrix_det_le_of_prod_lem_2 · j k))
    {key : Z → K → F} (h_eq_hyp_322 : key.Injective) (val : (ι → F) → Z → V → F) (matrixMatrixDef_106 : (ι → F) → Q → Z)
    (sum_prop_of_coeff_lem : (ι → F) → D → Z) (e1 : ∀ x, ArtinGaloisNs636 x → ∀ j, matrix_linear_eq_lem_6312 (a x) j = key (matrixMatrixDef_106 x j))
    (e2 : ∀ x, ArtinGaloisNs636 x → ∀ j, det_le_lem_16 (a x) j = key (sum_prop_of_coeff_lem x j) ∧ matrix_det_le_of_prod_lem_2 (a x) j = val x (sum_prop_of_coeff_lem x j))
    (matrix_linear_eq_lem_9940 : ∀ x, ArtinGaloisNs636 x → ∀ j, ∃ d, sum_prop_of_coeff_lem x d = matrixMatrixDef_106 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (matrixMatrixDef_106 x p.1) p.2 := by
  refine h.ext (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_876 (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (matrix_linear_eq_lem_6312 fun i => y (.inl i)) (det_le_lem_16 fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (matrix_det_le_of_prod_lem_2 fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).core_arithmetic_eq_lem_22754 _, (ld j k).core_arithmetic_eq_lem_22754 _])
    (by rintro (j | j) k; exacts [.polynomialRingsDef_42 _, (lv j k).core_arithmetic_eq_lem_22754 _])) ?_) fun x hx b => core_arithmetic_eq_lem_7614 ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, h_eq_hyp_322.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := matrix_linear_eq_lem_9940 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma CoreArithmeticNs2528.core_arithmetic_prop_of_matrix_log_lem [Fintype μ] (h : CoreArithmeticNs2528 ArtinGaloisNs636 s g) (hG : CoreArithmeticNs2252 s' fun x (_ : Unit) => propIndicator (ArtinGaloisNs636 x)) :
    CoreArithmeticNs2252 (1 + (s' + (10 * s + 10 * card μ))) fun x k => propIndicator (ArtinGaloisNs636 x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : IsTensorLiouvilleEqPred58 (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => propIndicator ((fun k => y (.inl (.inr k))) = 0) :=
    core_arithmetic_eq_lem_4814 (fun _ => .polynomialRingsDef_42 _) fun _ => .const _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (CoreArithmeticNs2252.use (hG.core_arithmetic_eq_lem_22754 (R := ι ⊕ μ) .inl)
    (core_arithmetic_eq_lem_6644 (.polynomialRingsDef_42 (.inr ())) (tensor_liouville_eq_lem_614 h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_890]
  by_cases q : ArtinGaloisNs636 fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma CoreArithmeticNs2252.core_arithmetic_le_lem_1986 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j))
    (matrix_eq_zero_lem_168 : card J < 2 ^ w) : CoreArithmeticNs2252 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => propIndicator (wt (act x) ≤ n) := by
  have v : ∀ t, LinearRecurrenceNs152 fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hc : ∀ (p : J → Prop) t, matrixDef_726 (normDef_18 w (matrix_linear_le_lem_368 p t)) = matrix_linear_le_lem_368 p t := fun p t => abs_le_lem_134 ((card_le_univ _).trans_lt matrix_eq_zero_lem_168)
  have hn : matrixDef_726 (normDef_18 w (min n (card J))) = min n (card J) := abs_le_lem_134 ((min_le_right ..).trans_lt matrix_eq_zero_lem_168)
  have hw : ∀ x, wt (act x) ≤ n ↔ matrix_linear_le_lem_368 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [abs_eq_lem_686, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (fun j => (ha j).core_arithmetic_eq_lem_22754 fun i => .inl (.inl i)) fun t k => v (t, k))
    (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun k => v (.last _, k)) (fun k => LinearRecurrenceNs152.const (normDef_18 w (min n (card J)) k))
      (LinearRecurrenceNs152.const 1) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inr ()))))) (fun x p => normDef_18 w (matrix_linear_le_lem_368 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, core_arithmetic_iff_lem_458]
  refine ⟨fun h => ⟨funext fun p => congrFun (inj_eq_lem_192 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma CoreArithmeticNs2252.IsMatrixLinearPropPred [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {convexMeasureDef_462 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    CoreArithmeticNs2252 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      propIndicator ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let CoreArithmeticNs2796 := fun j : Fin k × Bool => {r // convexMeasureDef_462 r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (CoreArithmeticNs2796 j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : CoreArithmeticNs2252 (∑ j, 20 * (card (CoreArithmeticNs2796 j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      propIndicator (wt (fun r : CoreArithmeticNs2796 j => x (e r)) ≤ σ) :=
    tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun j => tensor_liouville_eq_lem_614 (CoreArithmeticNs2252.core_arithmetic_le_lem_1986 (w := w) σ (act := fun x (r : CoreArithmeticNs2796 j) => x (e r)) (fun _ => .polynomialRingsDef_42 _)
      (by have := Fintype.card_subtype_le fun r => convexMeasureDef_462 r = some (i₀ + j.1, j.2); simp only [CoreArithmeticNs2796]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_eq_lem_438, funext_iff]
  have h2 := CoreArithmeticNs2252.core_arithmetic_le_lem_1986 (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(LinearRecurrenceNs152.polynomialRingsDef_42 _).map fun a => if ∃ r, e r = p then 0 else a, (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· + 1)])
    (by simp; omega)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (CoreArithmeticNs2252.use (h1.core_arithmetic_eq_lem_22754 (R := ι ⊕ Unit) .inl)
    (tensor_liouville_eq_lem_614 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => core_arithmetic_eq_lem_7614 ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => core_arithmetic_eq_lem_7614 ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : CoreArithmeticNs2796 j => x (e r)) = card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt card_le_of_mvpoly_poly_lem_20
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have mvpoly_poly_eq_lem_1986 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have polynomial_rings_eq_lem_4406 : ∀ p : Prop, (propIndicator p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [card_le_of_mvpoly_poly_lem_20, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end PlacedTensorLiouville.PlaquetteModels
