module

public import Proofs.CoreArithmetic.MatrixLinearNs2450CoreArithmeticEq
public import Proofs.CoreArithmetic.MatrixLinearNs2450CoreArithmeticLt
public import Proofs.CoreArithmetic.MatrixLinearNs2450SumLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma tensor_liouville_le_lem_278 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (hd : ∀ i, LinearRecurrenceNs152 (ad · i)) :
    ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, matrixDef_726 (y (x g) c) ≤ m) →
        Θ x = mvpolyPolyIdealDef H D vr fun g c => matrixDef_726 (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : BitHypercube T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, IsSumLePred vr n j < 2 ^ w := fun n hn j =>
    (core_arithmetic_le_lem_1028 vr hn j).trans_lt (by simpa using hm)
  let off := IsSumLePred vr fun (_ : BitHypercube T) _ => D
  have sums := sum_le_lem_654 (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).core_arithmetic_eq_lem_22754 Sum.inl) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have prodDef_102 := core_arithmetic_eq_lem_23936 (T := T) (card_eq_lem_458 fun j : Fin (r + 1) =>
    core_arithmetic_le_lem_6292 (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := core_arithmetic_le_lem_1046 (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (fun i => (hd i).core_arithmetic_eq_lem_22754 Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, matrixMatrixDef_14.mono (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 sums (matrix_eq_lem_692 prodDef_102 hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => matrixDef_726 (y (x g) c)
  let b₀ : BitHypercube T → B → F := fun _ p => normDef_18 w (IsSumLePred vr n p.1) p.2
  have hb : ∀ g j, matrixDef_726 (fun i => b₀ g (j, i)) = IsSumLePred vr n j := fun g j => abs_le_lem_134 (small n hy j)
  have h_step_hyp_39246 : ∀ b : BitHypercube T → B → F, (∀ j g, matrixDef_726 (fun i => b g (j, i)) = IsSumLePred vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (core_arithmetic_eq_lem_9354 (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 (h_step_hyp_39246 b))).trans ((sum_exists_lem_338 _ _).trans ?_)
  simp only [hb, forall_const]
  change propIndicator (ConvexMeasureNs1968 H D vr n) * _ = ((mvpolyPolyIdealDef H D vr n : ℤ) : ConvexMeasureNs1494)
  rw [mvpolyPolyIdealDef]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [core_arithmetic_eq_zero_lem_194 hw, one_mul, e _ (IsSumLePred vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [core_arithmetic_eq_zero_lem_742 hw]

structure TensorLiouvilleNs92 (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  prop_fld_2146 : ∀ c, IsTensorLiouvilleEqPred58 1 fun x => (sg c x : ConvexMeasureNs1494)
  prop_fld_926 : ∀ c k, IsTensorLiouvilleEqPred58 1 fun x : R ⊕ Unit → F => propIndicator (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  core_arithmetic_le_lem_2048 : ∀ c x, matrixDef_726 (nb c x) ≤ m

lemma prod_eq_lem_86 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : TensorLiouvilleNs92 C R (r + 1) v m) (arg : C → R → BitHypercube T × ι) (ad : Fin T → ι) :
    ∃ Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          mvpolyPolyIdealDef H D K.var fun g c => matrixDef_726 (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : ConvexMeasureNs1494) := by
  have core_arithmetic_eq_lem_25058 := prod_eq_lem_326 (card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_614 (K.prop_fld_2146 c).lift (arg c))
  have card_eq_lem_300 := core_arithmetic_eq_lem_10770 (card_eq_lem_458 fun p : C × Fin v => tensor_liouville_eq_lem_614 (κ := BitHypercube T × (ι ⊕ C × Fin v))
    (K.prop_fld_926 p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := tensor_liouville_le_lem_278 (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ⟨_, matrixMatrixDef_14.mono (matrix_eq_lem_692 core_arithmetic_eq_lem_25058 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 card_eq_lem_300 hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : BitHypercube T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have h_step_hyp_39246 : ∀ b : BitHypercube T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 (h_step_hyp_39246 b))).trans ((sum_exists_lem_338 _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.core_arithmetic_le_lem_2048 c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def TensorLiouvilleNs92.tensorLiouvilleDef_10 {C' : Type} (K : TensorLiouvilleNs92 C R r v m) (f : C' → C) : TensorLiouvilleNs92 C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.prop_fld_2146 _, fun _ => K.prop_fld_926 _,
    fun _ => K.core_arithmetic_le_lem_2048 _⟩

omit [Val] in
theorem tensor_liouville_prop_lem_216 {V : Val} {s α : ℕ} {I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : TensorLiouvilleNs92 (@CoreArithmeticNs638 V) (@ArtinGaloisNs1916 V) (r + 1) v m) (hK : ∀ f x, @CoreArithmeticNs638.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((matrixDef_726 (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @CoreArithmeticNs1730 V _ _ _ s α Φ) : ∃ Ψ : I → (BitHypercube T → ι → F) → ℤ,
      @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : ConvexMeasureNs1494)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * abs_le_lem_984 H (r + 1) (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.witt_subspace_exists_lem_2
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, e⟩ := prod_eq_lem_86 hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.tensorLiouvilleDef_10 rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (BitHypercube T → ι → F) → (BitHypercube T → A → F) → BitHypercube T → C → @ArtinGaloisNs1916 V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    mvpolyPolyIdealDef H D (fun c => K.var (rel c)) fun g c => matrixDef_726 (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      matrixMatrixDef_14.mono (tensor_liouville_eq_of_sum_lem_2 h_ne_zero_hyp_1552) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have statement_type_bridge : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [statement_type_bridge, TensorLiouvilleNs92.tensorLiouvilleDef_10]
  · rw [← hΦ, hΘ, mul_sum, abs_le_lem_984, sum_mem_lem_56, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (prod_eq_lem_336 hH _ _ _).symm

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
