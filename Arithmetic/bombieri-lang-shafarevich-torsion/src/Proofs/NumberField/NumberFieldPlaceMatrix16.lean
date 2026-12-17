import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

namespace AuxNs4108

theorem of_finset_lem_65 {A B : Type} (below : A → B) (h_step_23817 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := h_step_23817 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_sum_le_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (aux_sym_7170 : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (aux_sym_7170 (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have aux_sym_2099 : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (aux_sym_2099 a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (aux_sym_2099 a).ne', Real.log_exp]

theorem log_sum_le_of_place_lem_7 {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (h_step_18726 : ∀ a, z a ≠ 0) (aux_sym_10234 : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have aux_sym_2099 : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (h_step_18726 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (aux_sym_10234 a).symm))
  have aux_sym_8200 : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => aux_sym_2099 a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (aux_sym_2099 a).ne', ← Real.log_mul hc aux_sym_8200.ne']
  exact Real.log_le_log hy h

theorem log_lem_35 (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have aux_sym_5406 : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) aux_sym_5406, Real.log_pow]
  push_cast
  ring

end AuxNs4108

theorem aux_lem_15100 : AuxNs4108 := by
  intro h_step_49277 h_step_54029 h_step_21275 aux_sym_7634 h_step_5444 h_step_8254 h_step_21292 h_step_37416 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 aux_sym_8385 h_step_47011 hsym
  have hyp : numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V := ⟨hd, hx0, hx1, aux_sym_8385, h_step_47011, hsym⟩
  have h_step_38998 : ∀ b, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := h_step_47011 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have aux_sym_4289 : s ≤ d := by simpa using aux_sym_8385.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := h_step_49277 k F d s x₀ v hd aux_sym_8385 h_step_38998
  have h_step_35176 : ∀ C : Matrix (Fin s) (Fin s) k,
      numberFieldMatrixDetDef_22 x₀ ψ (C * v) = algebraMap k L C.det * numberFieldMatrixDetDef_22 x₀ ψ v := hC
  obtain ⟨S, aux_sym_7170, hS, hsum, h_step_13651⟩ := h_step_21275 k F d x₀ hd hx0 hx1
  have aux_sym_10077 : numberFieldPlaceMvpolyDef_32 k d x₀ aux_sym_7170 := h_step_13651
  choose below m aux_sym_4348 h_step_23817 using fun a : Fin s => (h_step_54029 F L (ψ a).toRingHom).1
  have h_step_37067 : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := aux_sym_4348
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (aux_sym_7170 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => AuxNs4108.of_finset_lem_65 (below a)
      (fun w => (h_step_23817 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨h_step_49188, h0⟩, h1⟩ := h
    rw [hS _ h_step_49188, h0, h1, min_self, Real.log_one]
    simp
  refine h_step_8254 k L (Fin s) ι x V (numberFieldMatrixDetDef_22 x₀ ψ v) β β' _ hM hfin (fun C h_step_11941 => ?_) ?_
  · have aux_sym_8036 : algebraMap k L C.det * numberFieldMatrixDetDef_22 x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h_step_11941) hM
    refine ⟨fun w W hW h_step_6662 => ?_, fun W h_step_6662 => ?_⟩
    · have h := aux_sym_7634 k F L ι d s e x₀ v x V ψ aux_sym_7170 W w (fun a => below a W) (fun a => m a W) C hyp aux_sym_10077 hW
        (fun a z => (h_step_37067 a W).2 z) h_step_6662
      rw [h_step_35176] at h
      rw [hβ]
      exact neg_le_neg (AuxNs4108.log_sum_le_of_number_field_lem_2 x₀ hx0 hx1 aux_sym_7170 _ _ (FinitePlace.pos_iff.2 aux_sym_8036) h)
    · have h := h_step_5444 k F L ι d s e x₀ v x V ψ W C hyp h_step_6662
      rw [h_step_35176] at h
      have h' := AuxNs4108.log_sum_le_of_place_lem_7 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 aux_sym_8036) h
      rw [hβ']
      linarith
  · have h_step_25190 := h_step_21292 k F L s x₀ ψ aux_sym_7170 S _ below m hx0 hx1 hS hsum h_step_37067 h_step_23817
    have aux_sym_6822 : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (aux_sym_7170 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have h_step_5457 : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, h_step_5457]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := h_step_37416 d s aux_sym_4289
    have key : (s * aux_sym_5624 x₀ - aux_sym_471 d : ℝ) ≤
        -(s * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [AuxNs4108.log_lem_35, aux_sym_5624]
      nlinarith
    rw [hB] at h_step_25190
    rw [aux_sym_6822, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end aux_sym_5167.AuxNs108
