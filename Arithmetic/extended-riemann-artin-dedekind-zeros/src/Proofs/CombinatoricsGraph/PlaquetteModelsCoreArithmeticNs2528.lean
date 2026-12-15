module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1976Part2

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

lemma CoreArithmeticNs2252.on (h : CoreArithmeticNs2252 s a) : CoreArithmeticNs2528 ArtinGaloisNs636 s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma CoreArithmeticNs2528.le {a' : (ι → F) → κ → F} (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (hs : s ≤ s') (e : ∀ x, ArtinGaloisNs636 x → a' x = a x) :
    CoreArithmeticNs2528 ArtinGaloisNs636 s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, tensor_liouville_eq_lem_548 hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma CoreArithmeticNs2528.ext (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) {Ψ : (κ ⊕ μ → F) → ConvexMeasureNs1494} (h' : IsTensorLiouvilleEqPred58 s' Ψ)
    (e : ∀ x, ArtinGaloisNs636 x → ∀ b, Ψ (Sum.elim (a x) b) = propIndicator (b = g x)) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    TensorLiouvilleNs122.mul (tensor_liouville_eq_lem_614 hΦ _) (tensor_liouville_eq_lem_614 h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [core_arithmetic_eq_zero_lem_194 h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact core_arithmetic_eq_lem_7614 ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [core_arithmetic_eq_zero_lem_742 h2, zero_mul, core_arithmetic_eq_zero_lem_742]
    rintro rfl; exact h2 rfl

lemma CoreArithmeticNs2528.core_arithmetic_eq_lem_22220 (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) {f : (κ → F) → μ → F} (h' : CoreArithmeticNs2252 s' f) (e : ∀ x, ArtinGaloisNs636 x → g x = f (a x)) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma CoreArithmeticNs2528.proj [Fintype κ] [Fintype μ] (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a) (r : μ → κ) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := tensor_liouville_prop_of_card_sum_lem (B := κ) (TensorLiouvilleNs122.mul (tensor_liouville_eq_lem_614 hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (core_arithmetic_eq_lem_4814 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_exists_lem_338 (a x) fun b => (propIndicator (c = fun k => b (r k)) : ConvexMeasureNs1494))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma CoreArithmeticNs2528.tensor_liouville_prop_lem_132 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : CoreArithmeticNs2528 ArtinGaloisNs636 s a)
    (matrix_linear_eq_lem_6312 : (κ → F) → Q → K → F) (det_le_lem_16 : (κ → F) → D → K → F) (matrix_det_le_of_prod_lem_2 : (κ → F) → D → V → F)
    (lq : ∀ j k, LinearRecurrenceNs152 (matrix_linear_eq_lem_6312 · j k)) (ld : ∀ j k, LinearRecurrenceNs152 (det_le_lem_16 · j k)) (lv : ∀ j k, LinearRecurrenceNs152 (matrix_det_le_of_prod_lem_2 · j k))
    {key : Z → K → F} (h_eq_hyp_322 : key.Injective) (val : (ι → F) → Z → V → F) (matrixMatrixDef_106 : (ι → F) → Q → Z)
    (sum_prop_of_coeff_lem : (ι → F) → D → Z) (e1 : ∀ x, ArtinGaloisNs636 x → ∀ j, matrix_linear_eq_lem_6312 (a x) j = key (matrixMatrixDef_106 x j))
    (e2 : ∀ x, ArtinGaloisNs636 x → ∀ j, det_le_lem_16 (a x) j = key (sum_prop_of_coeff_lem x j) ∧ matrix_det_le_of_prod_lem_2 (a x) j = val x (sum_prop_of_coeff_lem x j))
    (matrix_linear_eq_lem_9940 : ∀ x, ArtinGaloisNs636 x → ∀ j, ∃ d, sum_prop_of_coeff_lem x d = matrixMatrixDef_106 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (matrixMatrixDef_106 x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => propIndicator (∀ j j' : Q ⊕ D,
      Sum.elim (matrix_linear_eq_lem_6312 fun i => y (.inl i)) (det_le_lem_16 fun i => y (.inl i)) j =
        Sum.elim (matrix_linear_eq_lem_6312 fun i => y (.inl i)) (det_le_lem_16 fun i => y (.inl i)) j' →
      Sum.elim (fun (combinatoricsGraphDef_306 : Q) v => y (.inr (combinatoricsGraphDef_306, v))) (matrix_det_le_of_prod_lem_2 fun i => y (.inl i)) j =
        Sum.elim (fun (combinatoricsGraphDef_306 : Q) v => y (.inr (combinatoricsGraphDef_306, v))) (matrix_det_le_of_prod_lem_2 fun i => y (.inl i)) j')) ?_ ?_
  · refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_876 _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).core_arithmetic_eq_lem_22754 _
      · exact (ld j k).core_arithmetic_eq_lem_22754 _
    · rintro (j | j) k
      · exact LinearRecurrenceNs152.polynomialRingsDef_42 _
      · exact (lv j k).core_arithmetic_eq_lem_22754 _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (matrix_linear_eq_lem_6312 (a x)) (det_le_lem_16 (a x)) j = key (Sum.elim (matrixMatrixDef_106 x) (sum_prop_of_coeff_lem x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply core_arithmetic_eq_lem_7614
    simp only [Sum.elim_inl, Sum.elim_inr, hz, h_eq_hyp_322.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := matrix_linear_eq_lem_9940 x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') h_step_hyp_38906 <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at h_step_hyp_38906 ⊢ <;> rw [h_step_hyp_38906]

lemma CoreArithmeticNs2528.core_arithmetic_prop_of_matrix_log_lem [Fintype μ] (h : CoreArithmeticNs2528 ArtinGaloisNs636 s g) (hG : CoreArithmeticNs2252 s' fun x (_ : Unit) => propIndicator (ArtinGaloisNs636 x)) :
    CoreArithmeticNs2252 (1 + (s' + (10 * s + 10 * card μ))) fun x k => propIndicator (ArtinGaloisNs636 x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := CoreArithmeticNs2252.use (hG.core_arithmetic_eq_lem_22754 (Sum.inl : ι → ι ⊕ μ))
    (core_arithmetic_eq_lem_6644 (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (tensor_liouville_eq_lem_614 hΦ Sum.inl)
      (core_arithmetic_eq_lem_4814 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
        (fun _ => LinearRecurrenceNs152.const _)))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : ArtinGaloisNs636 fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, core_arithmetic_eq_zero_lem_194 hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, core_arithmetic_eq_zero_lem_742 hg, zero_mul]
    rfl

lemma CoreArithmeticNs2252.core_arithmetic_le_lem_1986 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j))
    (matrix_eq_zero_lem_168 : card J < 2 ^ w) : CoreArithmeticNs2252 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => propIndicator (wt (act x) ≤ n) := by
  have hct : ∀ x t, matrix_linear_le_lem_368 (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using matrix_eq_zero_lem_168)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := card_eq_lem_180 (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, matrixDef_726 (fun i => z (.inr (t, i))) = matrix_linear_le_lem_368 (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ matrixDef_726 (fun i => z (.inr (Fin.last _, i))) < matrixDef_726 (normDef_18 w (min n (card J))) ∨
        matrixDef_726 (fun i => z (.inr (Fin.last _, i))) = matrixDef_726 (normDef_18 w (min n (card J))) ∧ (1 : F) = 1))
    (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (fun j => (ha j).core_arithmetic_eq_lem_22754 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.const _) (LinearRecurrenceNs152.const _) (LinearRecurrenceNs152.polynomialRingsDef_42 _)))
    (fun (y : ι ⊕ Unit → F) convexMeasureDef_126 => normDef_18 w (matrix_linear_le_lem_368 (act (fun i => y (.inl i)) · = 1) convexMeasureDef_126.1) convexMeasureDef_126.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => propIndicator (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine tensor_liouville_eq_lem_548 H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, matrixDef_726 (fun i => b (t, i)) = matrix_linear_le_lem_368 (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun convexMeasureDef_126 => normDef_18 w (matrix_linear_le_lem_368 (act (fun i => y (.inl i)) · = 1) convexMeasureDef_126.1) convexMeasureDef_126.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← core_arithmetic_eq_lem_9354 (H t)]
      · rintro rfl t; exact abs_le_lem_134 (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : matrixDef_726 (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, abs_eq_lem_686]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, abs_le_lem_134 ((min_le_right _ _).trans_lt matrix_eq_zero_lem_168), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [core_arithmetic_eq_zero_lem_194 hp]; exact h2.mpr hp
      · rw [core_arithmetic_eq_zero_lem_742 hp]
        rcases core_arithmetic_eq_zero_lem_560 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), core_arithmetic_iff_lem_890]

lemma CoreArithmeticNs2252.IsMatrixLinearPropPred [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {convexMeasureDef_462 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    CoreArithmeticNs2252 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      propIndicator ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => x (e r)) := by
  classical
  let CoreArithmeticNs2796 : Fin k × Bool → Type := fun matrix_linear_eq_lem_8048 => {r : R // convexMeasureDef_462 r = some (i₀ + matrix_linear_eq_lem_8048.1, matrix_linear_eq_lem_8048.2)}
  have hR : ∑ matrix_linear_eq_lem_8048, card (CoreArithmeticNs2796 matrix_linear_eq_lem_8048) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have h_le_hyp_3170 : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : CoreArithmeticNs2252 (∑ matrix_linear_eq_lem_8048, 20 * (card (CoreArithmeticNs2796 matrix_linear_eq_lem_8048) + 1) * (w + 1))
      fun x (matrix_linear_eq_lem_8048 : Fin k × Bool) => propIndicator (wt (fun r : CoreArithmeticNs2796 matrix_linear_eq_lem_8048 => x (e r.1)) ≤ σ) := by
    refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun matrix_linear_eq_lem_8048 => tensor_liouville_eq_lem_614 (CoreArithmeticNs2252.core_arithmetic_le_lem_1986 (J := CoreArithmeticNs2796 matrix_linear_eq_lem_8048) σ (act := fun x r => x (e r.1))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr matrix_linear_eq_lem_8048)) fun y => ?_
    rw [prod_eq_lem_438]
    exact core_arithmetic_eq_lem_7614 ⟨fun h matrix_linear_eq_lem_8048 => funext fun _ => congrFun h matrix_linear_eq_lem_8048, fun h => funext fun matrix_linear_eq_lem_8048 => congrFun (h matrix_linear_eq_lem_8048) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun matrix_linear_eq_lem_8048 => 1 + z (.inr matrix_linear_eq_lem_8048)
  have h2 := CoreArithmeticNs2252.core_arithmetic_le_lem_1986 0 (act := act') (w := w) (by
      rintro (p | matrix_linear_eq_lem_8048)
      · exact (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr matrix_linear_eq_lem_8048)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := CoreArithmeticNs2252.use (h1.core_arithmetic_eq_lem_22754 (Sum.inl : ι → ι ⊕ Unit)) (tensor_liouville_eq_lem_614 h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have h_step_hyp_51620 : ∀ (κ : R → F) (matrix_linear_eq_lem_8048 : Fin k × Bool),
      card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ (i₀ + matrix_linear_eq_lem_8048.1, matrix_linear_eq_lem_8048.2) = wt (fun r : CoreArithmeticNs2796 matrix_linear_eq_lem_8048 => κ r.1) := by
    intro κ matrix_linear_eq_lem_8048
    unfold card_le_of_mvpoly_poly_lem_20 wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have h_le_hyp_2570 : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have matrix_linear_le_lem_662 : ∀ P : Prop, ¬ (1 + (propIndicator P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [core_arithmetic_eq_zero_lem_194 hP]; simp only [hP, iff_true]; decide
    · rw [core_arithmetic_eq_zero_lem_742 hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun matrix_linear_eq_lem_8048 => propIndicator (wt (fun r : CoreArithmeticNs2796 matrix_linear_eq_lem_8048 => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 σ convexMeasureDef_462 fun r => x (e r)) := by
    intro x
    rw [h_le_hyp_2570, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, matrix_linear_le_lem_662]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases core_arithmetic_eq_zero_lem_560 (x p) with h | h <;> simp [hp, h]
    · unfold CoreArithmeticNs214.CoreArithmeticNs3170
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (h_step_hyp_51620 (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold card_le_of_mvpoly_poly_lem_20; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H matrix_linear_eq_lem_8048; exact (h_step_hyp_51620 (fun r => x (e r)) matrix_linear_eq_lem_8048).symm.trans_le (H _)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 H ?_) fun y => ?_
  · have hs : ∑ matrix_linear_eq_lem_8048, 20 * (card (CoreArithmeticNs2796 matrix_linear_eq_lem_8048) + 1) * (w + 1) = 20 * (∑ matrix_linear_eq_lem_8048, card (CoreArithmeticNs2796 matrix_linear_eq_lem_8048) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans h_le_hyp_3170), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply core_arithmetic_eq_lem_7614
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun matrix_linear_eq_lem_8048 => propIndicator ((wt fun r : CoreArithmeticNs2796 matrix_linear_eq_lem_8048 => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun matrix_linear_eq_lem_8048 => propIndicator ((wt fun r : CoreArithmeticNs2796 matrix_linear_eq_lem_8048 => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, core_arithmetic_eq_lem_7614 (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end PlacedTensorLiouville.PlaquetteModels
