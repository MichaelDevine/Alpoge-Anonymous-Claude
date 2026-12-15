module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart8

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

lemma core_arithmetic_eq_lem_14066 {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hb : ∀ i, LinearRecurrenceNs152 (b · i)) (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs152 v) (ho : LinearRecurrenceNs152 o) :
    TensorLiouvilleNs122 (10 * n + 5) fun x => propIndicator (o x = propIndicator (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : LinearRecurrenceNs152 ci) t => PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 n (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl)
    (fun i => (hb i).core_arithmetic_eq_lem_22754 Sum.inl) h (w t)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (cmp (LinearRecurrenceNs152.const 0) false) (cmp (core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_22754 Sum.inl) true))
    (tensor_liouville_eq_lem_718 (ho.core_arithmetic_eq_lem_22754 Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => propIndicator (matrixDef_726 (a x) < matrixDef_726 (b x) ∨ matrixDef_726 (a x) = matrixDef_726 (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, core_arithmetic_iff_lem_458,
    ← inj_eq_lem_192.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize matrixDef_726 (a x) = A, matrixDef_726 (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace CoreArithmeticNs1872
variable (𝓛 : CoreArithmeticNs1872)
abbrev CombinatoricsGraphNs194 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.CoreArithmeticNs966 ⊕ 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ Fin 𝓛.ArtinGaloisNs2632
abbrev MatrixLinearNs942 := ((𝓛.CombinatoricsGraphNs194 ⊕ Option 𝓛.coreArithmeticDef_90) ⊕ 𝓛.CoreArithmeticNs552) ⊕ Fin 𝓛.T

def IsCoreArithmeticEqPred2662 (y : 𝓛.CombinatoricsGraphNs194 → F) (ok : F) (rw : 𝓛.coreArithmeticDef_90 → F) (ar : 𝓛.CoreArithmeticNs552 → F) (ad : BitHypercube 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.coreArithmeticDef_38 c rw (𝓛.coreArithmeticDef_802 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def coreArithmeticDef_2550 (rw : 𝓛.coreArithmeticDef_90 → F) (ar : 𝓛.CoreArithmeticNs552 → F) (ad : BitHypercube 𝓛.T) :
    𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × 𝓛.CombinatoricsGraphNs544 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.coreArithmeticDef_798 rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.CombinatoricsGraphNs194 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.coreArithmeticDef_90 → F}
  {ar : (ι → F) → 𝓛.CoreArithmeticNs552 → F} {ad : (ι → F) → BitHypercube 𝓛.T}

lemma core_arithmetic_eq_lem_10608 (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) (u k) :
    LinearRecurrenceNs152 fun x => 𝓛.coreArithmeticDef_798 (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, matrix_det_le_of_cont_lem _, LinearRecurrenceNs152.const (𝓛.cn u t)]
lemma core_arithmetic_eq_lem_22522 (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k)) (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) (c i k) :
    LinearRecurrenceNs152 fun x => 𝓛.coreArithmeticDef_802 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, LinearRecurrenceNs152.const _, hrw _]
  exacts [matrix_linear_eq_zero_lem_1486 _, matrix_linear_eq_zero_lem_1486 _, core_arithmetic_eq_lem_10608 hrw matrix_det_le_of_cont_lem _ _]
lemma core_arithmetic_eq_lem_13130 (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k)) (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) (k) :
    LinearRecurrenceNs152 fun x => 𝓛.coreArithmeticDef_2550 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, core_arithmetic_eq_lem_10608 hrw matrix_det_le_of_cont_lem _ _, matrix_linear_eq_zero_lem_1486 _]

lemma core_arithmetic_eq_lem_11922 (c) {d : (ι → F) → 𝓛.MatrixLinearNs2282 → 𝓛.CombinatoricsGraphNs544 → F} {z : (ι → F) → 𝓛.CoreArithmeticNs966 → F} (hrw : ∀ k, LinearRecurrenceNs152 (rw · k))
    (hd : ∀ i k, LinearRecurrenceNs152 (d · i k)) (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (k) :
    TensorLiouvilleNs122 (10 * 𝓛.b + 5) fun x => propIndicator (z x k = 𝓛.coreArithmeticDef_38 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = propIndicator i.isLeft * b) (by omega)
  · exact core_arithmetic_eq_lem_14066 (fun t => hd i (.inl (some t))) (fun t => LinearRecurrenceNs152.const (normDef_18 𝓛.b c t)) (hd _ _) (hz _)
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma core_arithmetic_eq_lem_22698 (hy : ∀ k, LinearRecurrenceNs152 (y · k)) (h_step_hyp_7150 : LinearRecurrenceNs152 ok) (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k))
    (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) :
    TensorLiouvilleNs122 (1 + ((𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 * (10 * 𝓛.b + 5)) + (card 𝓛.coreArithmeticDef_1170 * 𝓛.b + 𝓛.ArtinGaloisNs2632)))
      fun x => propIndicator (𝓛.IsCoreArithmeticEqPred2662 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 h_step_hyp_7150 h_step_hyp_7150 h_step_hyp_7150 fun a _ _ => a = 1) (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun c => card_eq_lem_458 fun k =>
      core_arithmetic_eq_lem_11922 c hrw (core_arithmetic_eq_lem_22522 hrw matrix_linear_eq_zero_lem_1486 matrix_det_le_of_cont_lem c) (fun k => hy (.inr (.inl (c, k)))) k) (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun q => card_eq_lem_458 fun t => tensor_liouville_eq_lem_718 (hy _) (hrw _) h_step_hyp_7150 fun a b _ => a = b)
    (card_eq_lem_458 fun r => tensor_liouville_eq_lem_718 (hy _) (hrw _) h_step_hyp_7150 fun a b _ => a = b)))) (by simp)
end
end CoreArithmeticNs1872

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} {p : WittSubspaceNs422 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.ConvexMeasureSitesNs2)
include hb ok

lemma core_arithmetic_iff_lem_650 (hψ : 𝓛.IsInjAbsLePred4) (g : BitHypercube 𝓛.T) (y : 𝓛.CombinatoricsGraphNs194 → F) :
    𝓛.IsCoreArithmeticEqPred2662 y 1 (p.coreArithmeticDef_102 g) (p.sum_prod_eq_of_mvpoly_poly_lem g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.matrix_linear_prop_of_val_lem_8 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.sum_eq_lem_20 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = propIndicator (p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.coreArithmeticDef_102 g (.inr (u, none)) = propIndicator (p.IsCoreArithmeticExistsPred54 (g, u) ≠ none) := fun u => by
    simp only [coreArithmeticDef_102, Sum.elim_inr]
    rcases p.IsCoreArithmeticExistsPred54 (g, u) with _ | c <;> simp
  simp only [CoreArithmeticNs1872.IsCoreArithmeticEqPred2662, true_and, core_arithmetic_eq_lem_21220 ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.core_arithmetic_iff_lem_254 (core_arithmetic_prop_lem_1652 hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma core_arithmetic_prop_of_abs_lem_32 {Θ : (BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × 𝓛.CombinatoricsGraphNs544 → F) → ConvexMeasureNs1494}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs552 → F) : Θ (fun g => 𝓛.coreArithmeticDef_2550 (p.coreArithmeticDef_102 g) (ar g) g) = propIndicator (ar = p.sum_prod_eq_of_mvpoly_poly_lem) := by
  have key : ∀ (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) t, 𝓛.coreArithmeticDef_2550 (p.coreArithmeticDef_102 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.sum_eq_lem_20 o t :=
    fun o t => core_arithmetic_eq_lem_21220 ok ..
  rw [hΘ _ (by simpa only [key] using abs_le_lem_2398 hb ok) (by simpa only [key] using core_arithmetic_lt_lem_382 hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end WittSubspaceNs422

lemma CoreArithmeticNs1872.card_le_lem_1098 (𝓛 : CoreArithmeticNs1872) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T) : card 𝓛.coreArithmeticDef_90 ≤ (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.IsMatrixLinearExistsPred280 = w, card 𝓛.CoreArithmeticNs428 = l, card 𝓛.PolynomialRingsNs1906 = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.ArtinGaloisNs2632 * 2 + 𝓛.matrix_linear_prop_lem_860)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.CombinatoricsGraphNs470 + (𝓛.ArtinGaloisNs2632 * 2 + 𝓛.matrix_linear_prop_lem_860))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.CombinatoricsGraphNs470 + (𝓛.ArtinGaloisNs2632 * 2 + 𝓛.matrix_linear_prop_lem_860)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma CoreArithmeticNs1872.core_arithmetic_le_lem_424 (𝓛 : CoreArithmeticNs1872) : 𝓛.CombinatoricsGraphNs470 + 𝓛.ArtinGaloisNs2632 ≤ card 𝓛.CoreArithmeticNs966 := by
  have : card 𝓛.MatrixLinearNs2282 * 1 ≤ card 𝓛.MatrixLinearNs2282 * card (Bool ⊕ 𝓛.WittSubspaceNs754) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.CombinatoricsGraphNs470 + 𝓛.ArtinGaloisNs2632 ≤ card 𝓛.MatrixLinearNs2282 := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.MatrixLinearNs2282]; omega

lemma CoreArithmeticNs1872.core_arithmetic_le_lem_3532 {𝓛 : CoreArithmeticNs1872} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.coreArithmeticDef_90) < x ∧ card 𝓛.CoreArithmeticNs552 ≤ x ∧
      c * card 𝓛.coreArithmeticDef_1170 * (card 𝓛.CombinatoricsGraphNs544 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 * (10 * 𝓛.b + 5)) + (card 𝓛.coreArithmeticDef_1170 * 𝓛.b + 𝓛.ArtinGaloisNs2632)) ≤ x := by
  have raw := 𝓛.card_le_lem_1098 core_arithmetic_eq_lem_23628
  have convexMeasureDef_398 : 𝓛.CombinatoricsGraphNs470 + 𝓛.ArtinGaloisNs2632 ≤ (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 := 𝓛.core_arithmetic_le_lem_424.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.CombinatoricsGraphNs544 ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.CoreArithmeticNs552 = (card 𝓛.coreArithmeticDef_1170 + 𝓛.CombinatoricsGraphNs470) * card 𝓛.CombinatoricsGraphNs544 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have matrix_linear_le_lem_512 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have core_arithmetic_iff_lem_736 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 + c * card 𝓛.coreArithmeticDef_1170 + card 𝓛.coreArithmeticDef_1170 + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans core_arithmetic_iff_lem_736)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 + card 𝓛.coreArithmeticDef_1170 + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 = n, card 𝓛.coreArithmeticDef_1170 = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem core_arithmetic_eq_lem_15670 {𝓛 : CoreArithmeticNs1872} {x c : ℕ} (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T) : CoreArithmeticNs1730 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → 𝓛.CombinatoricsGraphNs194 → F) =>
      propIndicator (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).matrix_linear_prop_of_val_lem_8 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).sum_eq_lem_20 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          propIndicator ((P.sum_exists_of_abs_lem fun g k => y g (.inl k)).IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := CoreArithmeticNs1872.core_arithmetic_le_lem_3532 h5 core_arithmetic_eq_lem_23628 h7
  obtain ⟨Θ, hΘ, h_step_hyp_55546⟩ := hn 𝓛.CombinatoricsGraphNs544
  have hrw : ∀ k, LinearRecurrenceNs152 fun z : 𝓛.MatrixLinearNs942 → F => z (.inl (.inl (.inr (some k)))) := fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 fun z : 𝓛.MatrixLinearNs942 → F => z (.inl (.inr k)) := fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 fun z : 𝓛.MatrixLinearNs942 → F => z (.inr k) := fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have loc := CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (T := 𝓛.T) (I := CoreArithmeticNs204 𝓛 x) (tensor_liouville_eq_lem_548 (CoreArithmeticNs1872.core_arithmetic_eq_lem_22698 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl (.inr none)))) hrw matrix_linear_eq_zero_lem_1486 matrix_det_le_of_cont_lem) witt_subspace_eq_lem_3180)
  have psi := (CoreArithmeticNs1730.convexMeasureDef_16 (I := CoreArithmeticNs204 𝓛 x) (matrixMatrixDef_14.mono hΘ witt_subspace_eq_lem_2272)).comp _ (CoreArithmeticNs1872.core_arithmetic_eq_lem_13130 hrw matrix_linear_eq_zero_lem_1486 matrix_det_le_of_cont_lem)
  refine (CoreArithmeticNs1730.polynomial_rings_eq_lem_74 h5 ((psi.mul loc).core_arithmetic_eq_lem_13896 fun _ g => g).core_arithmetic_prop_lem_8 Sum.inl _ (fun P => P.fn) s1 h_dvd_hyp_98).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_eq_lem_438, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, core_arithmetic_eq_zero_lem_910, one_mul, WittSubspaceNs422.core_arithmetic_prop_of_abs_lem_32 hb (P.ok _ hg) h_step_hyp_55546, sum_exists_lem_338, WittSubspaceNs422.core_arithmetic_iff_lem_650 hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, core_arithmetic_iff_lem_920, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [core_arithmetic_eq_zero_lem_742 fun h => zero_ne_one (h 0).1, mul_zero]

end
end PlacedTensorLiouville.PlaquetteModels
