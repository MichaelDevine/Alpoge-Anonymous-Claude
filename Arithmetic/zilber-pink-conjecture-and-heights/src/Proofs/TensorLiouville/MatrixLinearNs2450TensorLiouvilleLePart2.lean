module
public import Proofs.CoreArithmetic.MatrixLinearNs2450CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs2450CoreArithmeticLtPart2
public import Proofs.CoreArithmetic.MatrixLinearNs2450SumLePart2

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
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, LinearRecurrenceNs152 fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).core_arithmetic_eq_lem_22754 _
  have ho : ∀ j k, LinearRecurrenceNs152 fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hd' : ∀ i, LinearRecurrenceNs152 fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).core_arithmetic_eq_lem_22754 _
  have hB : card (BitHypercube T) = 2 ^ T := by simp [BitHypercube]
  have hoff : ∀ j, IsSumLePred vr (fun (_ : BitHypercube T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using core_arithmetic_le_lem_1028 vr (n := fun (_ : BitHypercube T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨h_step_hyp_13222, h3, matrix_linear_eq_lem_9940⟩ := core_arithmetic_le_lem_1046 (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := IsSumLePred vr (fun (_ : BitHypercube T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := sum_le_lem_654 (T := T) vr hy' ho
  have h2 := core_arithmetic_eq_lem_23936 (T := T) (card_eq_lem_458 fun j => core_arithmetic_le_lem_6292 (fun k => ho j k) (H 0)
    (IsSumLePred vr (fun (_ : BitHypercube T) _ => D) j) (H j))
  refine ⟨_, tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (matrix_eq_lem_692 h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : BitHypercube T → C → ℕ := fun g c => matrixDef_726 (y (x g) c) with hn
    have hN : ∀ j, IsSumLePred vr n j < 2 ^ w := fun j => by
      have := core_arithmetic_le_lem_1028 vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let matrix_linear_eq_lem_4104 : BitHypercube T → Fin (r + 1) × Fin w → F := fun _ q => normDef_18 w (IsSumLePred vr n q.1) q.2
    have polynomial_rings_eq_lem_496 : ∀ g j, matrixDef_726 (fun k => matrix_linear_eq_lem_4104 g (j, k)) = IsSumLePred vr n j := fun g j => abs_le_lem_134 (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single matrix_linear_eq_lem_4104 (fun b _ hb => ?_) (by simp)]
    · rw [core_arithmetic_eq_zero_lem_194 (fun j g => by rw [polynomial_rings_eq_lem_496 g]; rfl), one_mul]
      by_cases hW : ConvexMeasureNs1968 H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [core_arithmetic_eq_zero_lem_194 (fun g j => by rw [polynomial_rings_eq_lem_496 g]; exact hW j), one_mul,
          matrix_linear_eq_lem_9940 _ (IsSumLePred vr n (Fin.last r)) (fun g => hx g) (fun g => polynomial_rings_eq_lem_496 g _) (by omega) (by rw [h0] at hl; omega)]
        simp [mvpolyPolyIdealDef, hW]
      · rw [core_arithmetic_eq_zero_lem_742 (fun h => hW fun j => by simpa [polynomial_rings_eq_lem_496] using h 0 j), zero_mul]
        simp [mvpolyPolyIdealDef, hW]
    · rw [core_arithmetic_eq_zero_lem_742, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (inj_eq_lem_192 ((hP q.1 g).trans (polynomial_rings_eq_lem_496 g q.1).symm)) q.2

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
  classical
  have hy : ∀ c i, LinearRecurrenceNs152 fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hd : ∀ i, LinearRecurrenceNs152 fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
  obtain ⟨h_step_hyp_12724, h_step_hyp_24050, em⟩ := tensor_liouville_le_lem_278 (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : TensorLiouvilleNs122 (card C * (card (Fin v) * 1)) fun q : BitHypercube T × (ι ⊕ C × Fin v) → F =>
      propIndicator (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    card_eq_lem_458 fun c => card_eq_lem_458 fun k => tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_614 (TensorLiouvilleNs122.lift (K.prop_fld_926 c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : TensorLiouvilleNs122 (card C * 1) fun q : BitHypercube T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : ConvexMeasureNs1494) :=
    card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_614 (TensorLiouvilleNs122.lift (K.prop_fld_2146 c)) (arg c)
  refine ⟨_, tensor_liouville_eq_lem_310 (matrix_eq_lem_692 (prod_eq_lem_326 hs) (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (core_arithmetic_eq_lem_10770 hc) h_step_hyp_24050))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let matrix_linear_eq_lem_4104 : BitHypercube T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single matrix_linear_eq_lem_4104 (fun b _ hb => ?_) (by simp)]
    · rw [core_arithmetic_eq_zero_lem_194 (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.core_arithmetic_le_lem_2048 c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [core_arithmetic_eq_zero_lem_742, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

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
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, ArtinGaloisNs2926, _, _, arg, rel, hA, h_le_hyp_2696, hΘ⟩, hd⟩ := h
  have h_lt_hyp_1426 : 2 ^ T * (card ArtinGaloisNs2926 * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_le_hyp_2696)) hm
  obtain ⟨h_step_hyp_31126, h_le_hyp_14390, measurableDef_2⟩ := @prod_eq_lem_86 Val.witt_subspace_exists_lem_2 (((E ⊕ Fin T) ⊕ ι) ⊕ A) ArtinGaloisNs2926 (@ArtinGaloisNs1916 V) _ T r v w m D h₀ H hH h0 hw h_lt_hyp_1426 hD
    (K.tensorLiouvilleDef_10 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : BitHypercube T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      mvpolyPolyIdealDef H D (fun c => K.var (rel c)) fun g c => matrixDef_726 (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : BitHypercube T → A → F, h_step_hyp_31126 fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @tensor_liouville_eq_lem_310 Val.witt_subspace_exists_lem_2 _ _ _ _ _ _ (@tensor_liouville_eq_of_sum_lem_2 Val.witt_subspace_exists_lem_2 _ _ _ A _ _ h_le_hyp_14390) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) h_le_hyp_2696
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [measurableDef_2 _ fun g j => rfl]
    simp only [key, TensorLiouvilleNs92.tensorLiouvilleDef_10]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, abs_le_lem_984, sum_mem_lem_56, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← abs_le_lem_984, prod_eq_lem_336 hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
