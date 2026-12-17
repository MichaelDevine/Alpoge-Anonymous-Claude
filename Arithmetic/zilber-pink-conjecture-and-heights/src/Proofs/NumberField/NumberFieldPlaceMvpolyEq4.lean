import Proofs.NumberField.NumberFieldPlaceMvpoly40
import Proofs.NumberField.NumberFieldFinrankRingHomLe
import Proofs.NumberField.NumberFieldPlaceFinrankEq14

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

private theorem eval_eq_of_mvpoly_lem_53 {R : Type} [CommRing R] {r : ℕ} (z : auxDef_13814 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : auxDef_13814 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : auxDef_13814 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem prod_le_of_number_field_place_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem le_of_number_field_place_lem_15 (hL : AuxNs1995) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ aux_sym_4393 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have aux_sym_5417 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [aux_sym_5417] at key
  nlinarith

theorem aux_lem_10615 : ∀ (_ : numberFieldFinrankLogDef_63) (_ : AuxNs1995) (_ : numberFieldPlaceMvpolyDef_26) (_ : numberFieldDef_192)
    (_ : AuxNs2699) (_ : AuxNs936) (_ : AuxNs4715), numberFieldMvpolyFinrankDef_117 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_step_36023 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_step_13788, h_step_18595, hnorm, h_step_5984, h_step_3470, h_step_53808⟩ :=
    hP F q G H a b hG hH h_step_36023 hb hab hh
  set Y := eval ![x, y] (mvpolyAevalDef_6 j G) with h_step_47949
  obtain ⟨β, ζ, s₀, h_step_4607, hs₀, h_step_44107, h_step_13748, h_step_50320⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_step_53096, h_step_44340, hlu, h_step_9456, h_step_9445, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_step_43690 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_step_1004 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_step_43690
  have h_step_37626 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    prod_le_of_number_field_place_lem_2 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_step_23995, h_step_30245⟩ := hS F β ζ s₀ (x ^ K * ψ) h_step_4607 h_step_1004 h_step_37626
  obtain ⟨s', t', M, h_step_20222, aux_sym_7333, h_step_5770, hlt', h_step_5071⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_step_51966 : aux_sym_4157.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4393 x :=
    le_of_number_field_place_lem_15 hL x hx0 _ fun w => (hw w).2
  have hlφ : aux_sym_4393 (x ^ K * ψ) = K * aux_sym_4393 x + aux_sym_4393 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_step_43690).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_step_15458 : aux_sym_2211 (x ^ K * ψ) ≤ K * aux_sym_2211 x + aux_sym_2211 ψ := by
    linarith [(aux_sym_5167.F.aux_lem_7820 F (x ^ K) ψ).1, aux_sym_5167.F.aux_le_lem_8553 aux_sym_5167.F.aux_lem_7820 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      aux_sym_6685 := hY
      ne := ⟨hs₀, hn₀, aux_sym_7333, hx0, h_step_1004⟩
      coeff := h_step_53808
      const := ⟨h_step_44107, h_step_53096, h_step_5770⟩
      value := h_step_5984
      point := ⟨h_step_13788, h_step_18595, h_step_51966⟩
      unit := ⟨h_step_13748, h_step_50320⟩
      aux_sym_5421 := ?_
      fld_2701 := ?_
      sizes := ⟨h_step_23995, (by linarith : aux_sym_2211 ρ' ≤ aux_sym_2211 β + 3 * numberFieldLogDef_15 F), h_step_44340, h_step_5071, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvpolyDef_215, eval_eq_of_mvpoly_lem_53, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_step_47949]
    · rw [← h_step_4607]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_step_20222
  · show K * aux_sym_4393 x + ((1 - 2 / (r : ℝ)) * aux_sym_4393 Y - numberFieldMvpolyFinrankDef_55 q G a b - numberFieldLogDef_15 F) ≤
      aux_sym_4393 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show aux_sym_2211 (x ^ K * ψ) ≤ K * aux_sym_2211 x + aux_sym_4393 Y + r ^ 4 * numberFieldLogDef_15 F
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
