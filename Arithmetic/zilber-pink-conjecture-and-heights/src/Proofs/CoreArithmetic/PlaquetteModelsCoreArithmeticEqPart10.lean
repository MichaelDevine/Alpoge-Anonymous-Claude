module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart13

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
  have hA : ∀ i, LinearRecurrenceNs152 fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl
  have hB : ∀ i, LinearRecurrenceNs152 fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).core_arithmetic_eq_lem_22754 Sum.inl
  have c1 := TensorLiouvilleNs80.TensorLiouvilleStruct24 n hA hB ((Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 0)).map fun _ => 0) (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 0))
  have c2 := TensorLiouvilleNs80.TensorLiouvilleStruct24 n hA hB (core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_22754 Sum.inl) (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 1))
  have matrix_linear_eq_lem_12938 := tensor_liouville_eq_lem_718 (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 0 : ι ⊕ Fin 2)) (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 1)) (ho.core_arithmetic_eq_lem_22754 Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := card_eq_lem_180 (q := fun x => o x = propIndicator (v x = 1 ∧ a x = b x)) (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 c1 c2) matrix_linear_eq_lem_12938)
    (fun x => ![propIndicator (matrixDef_726 (a x) < matrixDef_726 (b x)), propIndicator (matrixDef_726 (a x) < matrixDef_726 (b x) ∨ matrixDef_726 (a x) = matrixDef_726 (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [core_arithmetic_iff_lem_458, core_arithmetic_iff_lem_458, core_arithmetic_iff_lem_458, ← inj_eq_lem_192.eq_iff]
      have matrix_linear_le_lem_662 : ¬ (0 : F) = 1 := zero_ne_one
      generalize matrixDef_726 (a x) = A, matrixDef_726 (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact tensor_liouville_eq_lem_548 this (by simp; omega)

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
  · exact hrw _
  · exact matrix_det_le_of_cont_lem _
  · exact Comp.LinearRecurrenceNs152.const (ι := ι) (𝓛.cn u t)
lemma core_arithmetic_eq_lem_22522 (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k)) (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) (c i k) :
    LinearRecurrenceNs152 fun x => 𝓛.coreArithmeticDef_802 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.LinearRecurrenceNs152.const (ι := ι) (normDef_18 𝓛.b c t)
    · exact hrw _
  · exact matrix_linear_eq_zero_lem_1486 _
  · exact matrix_linear_eq_zero_lem_1486 _
  · exact core_arithmetic_eq_lem_10608 hrw matrix_det_le_of_cont_lem _ _
lemma core_arithmetic_eq_lem_13130 (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k)) (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) (k) :
    LinearRecurrenceNs152 fun x => 𝓛.coreArithmeticDef_2550 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact core_arithmetic_eq_lem_10608 hrw matrix_det_le_of_cont_lem _ _
  · exact matrix_linear_eq_zero_lem_1486 _

lemma core_arithmetic_eq_lem_11922 (c) {d : (ι → F) → 𝓛.MatrixLinearNs2282 → 𝓛.CombinatoricsGraphNs544 → F} {z : (ι → F) → 𝓛.CoreArithmeticNs966 → F} (hrw : ∀ k, LinearRecurrenceNs152 (rw · k))
    (hd : ∀ i k, LinearRecurrenceNs152 (d · i k)) (hz : ∀ k, LinearRecurrenceNs152 (z · k)) (k) :
    TensorLiouvilleNs122 (10 * 𝓛.b + 5) fun x => propIndicator (z x k = 𝓛.coreArithmeticDef_38 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (propIndicator (i.isLeft = true) : F) * w) (by omega)
    · exact core_arithmetic_eq_lem_14066 (a := fun x t => d x i (.inl (some t))) (b := fun _ => normDef_18 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.LinearRecurrenceNs152.const (ι := ι) _) (hd i _) (hz _)
  · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma core_arithmetic_eq_lem_22698 (hy : ∀ k, LinearRecurrenceNs152 (y · k)) (h_step_hyp_7150 : LinearRecurrenceNs152 ok) (hrw : ∀ k, LinearRecurrenceNs152 (rw · k)) (matrix_linear_eq_zero_lem_1486 : ∀ k, LinearRecurrenceNs152 (ar · k))
    (matrix_det_le_of_cont_lem : ∀ k, LinearRecurrenceNs152 (ad · k)) :
    TensorLiouvilleNs122 (1 + ((𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 * (10 * 𝓛.b + 5)) + (card 𝓛.coreArithmeticDef_1170 * 𝓛.b + 𝓛.ArtinGaloisNs2632)))
      fun x => propIndicator (𝓛.IsCoreArithmeticEqPred2662 (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 h_step_hyp_7150 h_step_hyp_7150 h_step_hyp_7150 fun u _ _ => u = 1) (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun c => card_eq_lem_458 fun k => core_arithmetic_eq_lem_11922 c (d := fun x => 𝓛.coreArithmeticDef_802 c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => core_arithmetic_eq_lem_22522 hrw matrix_linear_eq_zero_lem_1486 matrix_det_le_of_cont_lem c i k) (fun _ => hy _) k)
    (tensor_liouville_eq_lem_780 (card_eq_lem_458 fun q => card_eq_lem_458 fun t => tensor_liouville_eq_lem_718 (hy _) (hrw _) h_step_hyp_7150 fun u w _ => u = w)
      (card_eq_lem_458 fun r => tensor_liouville_eq_lem_718 (hy _) (hrw _) h_step_hyp_7150 fun u w _ => u = w)))) ?_
  simp
end
end CoreArithmeticNs1872

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} {p : WittSubspaceNs422 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.ConvexMeasureSitesNs2)
include hb ok

lemma core_arithmetic_iff_lem_650 (hψ : 𝓛.IsInjAbsLePred4) (g : BitHypercube 𝓛.T) (y : 𝓛.CombinatoricsGraphNs194 → F) :
    𝓛.IsCoreArithmeticEqPred2662 y 1 (p.coreArithmeticDef_102 g) (p.sum_prod_eq_of_mvpoly_poly_lem g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.matrix_linear_prop_of_val_lem_8 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.sum_eq_lem_20 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = propIndicator (p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.coreArithmeticDef_102 g (.inr (.inr (.inl (r, false)), none)) = propIndicator (p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [WittSubspaceNs422.coreArithmeticDef_102, Sum.elim_inr]
    cases p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) <;> simp [propIndicator]
  simp only [CoreArithmeticNs1872.IsCoreArithmeticEqPred2662, true_and, core_arithmetic_eq_lem_21220 ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.core_arithmetic_iff_lem_254 (core_arithmetic_prop_lem_1652 hb ok hψ c g) _)

lemma core_arithmetic_prop_of_abs_lem_32 {Θ : (BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × 𝓛.CombinatoricsGraphNs544 → F) → ConvexMeasureNs1494}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs552 → F) : Θ (fun g => 𝓛.coreArithmeticDef_2550 (p.coreArithmeticDef_102 g) (ar g) g) = propIndicator (ar = p.sum_prod_eq_of_mvpoly_poly_lem) := by
  have hk : ∀ (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) t, 𝓛.coreArithmeticDef_2550 (p.coreArithmeticDef_102 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.sum_eq_lem_20 o t :=
    fun o t => core_arithmetic_eq_lem_21220 ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using abs_le_lem_2398 hb ok γ) (fun o => by simpa only [hk] using core_arithmetic_lt_lem_382 hb ok o)]
  refine core_arithmetic_eq_lem_7614 ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end WittSubspaceNs422

lemma CoreArithmeticNs1872.card_le_lem_1098 (𝓛 : CoreArithmeticNs1872) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T) : card 𝓛.coreArithmeticDef_90 ≤ (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 := by
  simp only [CoreArithmeticNs1872.coreArithmeticDef_90, CoreArithmeticNs1872.CoreArithmeticNs966, CoreArithmeticNs1872.MatrixLinearNs2282, CoreArithmeticNs1872.ArtinGaloisNs452, CoreArithmeticNs1872.WittSubspaceNs754, CoreArithmeticNs1872.coreArithmeticDef_1170, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.ArtinGaloisNs2632 * 2 + 𝓛.matrix_linear_prop_lem_860) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.CombinatoricsGraphNs470 + 𝓛.ArtinGaloisNs2632 * 2 + 𝓛.matrix_linear_prop_lem_860)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906)]
lemma CoreArithmeticNs1872.core_arithmetic_le_lem_424 (𝓛 : CoreArithmeticNs1872) : 𝓛.CombinatoricsGraphNs470 + 𝓛.ArtinGaloisNs2632 ≤ card 𝓛.CoreArithmeticNs966 := by
  simp only [CoreArithmeticNs1872.CoreArithmeticNs966, CoreArithmeticNs1872.MatrixLinearNs2282, CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.CoreArithmeticNs428), Nat.zero_le (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906)]

lemma CoreArithmeticNs1872.core_arithmetic_le_lem_3532 {𝓛 : CoreArithmeticNs1872} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.coreArithmeticDef_90) < x ∧ card 𝓛.CoreArithmeticNs552 ≤ x ∧
      c * card 𝓛.coreArithmeticDef_1170 * (card 𝓛.CombinatoricsGraphNs544 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 * (10 * 𝓛.b + 5)) + (card 𝓛.coreArithmeticDef_1170 * 𝓛.b + 𝓛.ArtinGaloisNs2632)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.card_le_lem_1098 core_arithmetic_eq_lem_23628
  have hB := 𝓛.core_arithmetic_le_lem_424
  have coeffSumPolyDef : card 𝓛.CombinatoricsGraphNs544 ≤ 4 * 𝓛.T := by
    simp only [CoreArithmeticNs1872.CombinatoricsGraphNs544, CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have val_fld_1524 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 + card 𝓛.coreArithmeticDef_1170 + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem core_arithmetic_eq_lem_15670 {𝓛 : CoreArithmeticNs1872} {x c : ℕ} (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T) : CoreArithmeticNs1730 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → 𝓛.CombinatoricsGraphNs194 → F) =>
      propIndicator (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).matrix_linear_prop_of_val_lem_8 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).sum_eq_lem_20 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          propIndicator ((P.sum_exists_of_abs_lem fun g k => y g (.inl k)).IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, h_ne_zero_hyp_1552⟩ := hn 𝓛.CombinatoricsGraphNs544
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := 𝓛.core_arithmetic_le_lem_3532 h5 core_arithmetic_eq_lem_23628 h7
  have hl := CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (I := CoreArithmeticNs204 𝓛 x) (T := 𝓛.T) (CoreArithmeticNs1872.core_arithmetic_eq_lem_22698 (ι := 𝓛.MatrixLinearNs942)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _))
  have hp := (CoreArithmeticNs1730.convexMeasureDef_16 (I := CoreArithmeticNs204 𝓛 x) hΘ).comp
    (fun (z : 𝓛.MatrixLinearNs942 → F) k => 𝓛.coreArithmeticDef_2550 (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (CoreArithmeticNs1872.core_arithmetic_eq_lem_13130 (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _))
  have h4 := (((hl.mul hp).core_arithmetic_eq_lem_13896 fun _ g => g).core_arithmetic_prop_lem_8).polynomial_rings_eq_lem_74 h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.CombinatoricsGraphNs194))
    (fun (P : CoreArithmeticNs204 𝓛 x) κ p => propIndicator (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.sum_exists_of_abs_lem fun g k => κ (g, k)).coreArithmeticDef_102 p.1))
    (fun P => P.fn) (by simpa using s1) h_dvd_hyp_98
  refine CoreArithmeticNs1730.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have h_step_hyp_7150 := P.ok _ hg
      simp only [core_arithmetic_eq_zero_lem_194 hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [WittSubspaceNs422.core_arithmetic_prop_of_abs_lem_32 hb h_step_hyp_7150 h_ne_zero_hyp_1552 b, mul_comm], sum_exists_lem_338, prod_eq_lem_438]
      exact core_arithmetic_eq_lem_7614 ⟨fun h => ⟨hg, fun g => (WittSubspaceNs422.core_arithmetic_iff_lem_650 hb h_step_hyp_7150 hψ g (y g)).1 (h g)⟩,
        fun h g => (WittSubspaceNs422.core_arithmetic_iff_lem_650 hb h_step_hyp_7150 hψ g (y g)).2 (h.2 g)⟩
    · simp only [core_arithmetic_eq_zero_lem_742 hg, zero_mul]
      rw [core_arithmetic_eq_zero_lem_742 fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact core_arithmetic_eq_zero_lem_742 fun h => zero_ne_one h.1

end
end PlacedTensorLiouville.PlaquetteModels
