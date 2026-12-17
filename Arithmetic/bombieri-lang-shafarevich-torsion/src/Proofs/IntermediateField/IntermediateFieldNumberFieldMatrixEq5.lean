import Proofs.NumberField.NumberFieldMatrixFinrank2
import Proofs.Polynomial.PolyMatrixDet4
import Proofs.NumberField.NumberFieldFinrankRingHomNeZero
import Proofs.NumberField.NumberFieldMatrixComplexEq

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315 Height Module

private theorem number_field_ring_hom_eq_lem_5 {L ι : Type} [Field L] [NumberField L] [Finite ι] (i : L →+* ℂ) {φ : ι → ℂ} {n : ℕ}
    (hn : n ≠ 0) (h : ∀ b, φ b ^ n = 1) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ)
      (η : ι → K), (∀ x, j (f x) = i x) ∧ (∀ b, j (η b) = φ b) ∧ ∀ (v : AbsoluteValue K ℝ) b, v (η b) = 1 := by
  let _ : Algebra L ℂ := i.toAlgebra
  have := (Set.finite_range φ).to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L (Set.range φ)) :=
    IntermediateField.finiteDimensional_adjoin fun x ⟨b, hb⟩ =>
      IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [← hb, h b]; exact isIntegral_one)
  refine ⟨IntermediateField.adjoin L (Set.range φ), inferInstance, NumberField.of_module_finite L _, algebraMap L _,
    (IntermediateField.adjoin L (Set.range φ)).subtype,
    fun b => ⟨φ b, IntermediateField.subset_adjoin L _ ⟨b, rfl⟩⟩, fun _ => rfl, fun _ => rfl, fun v b => ?_⟩
  refine (pow_eq_one_iff_of_nonneg (v.nonneg _) hn).1 ?_
  rw [← v.map_pow, ← v.map_one]
  exact congrArg v (Subtype.ext (h b))

private theorem finrank_eq_of_number_field_ring_hom_lem_2 {L K ι : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Fintype ι]
    (f : L →+* K) {η : ι → K} (h : ∀ (v : AbsoluteValue K ℝ) b, v (η b) = 1) (y : ι → L) :
    logHeight (fun b => η b * f (y b)) = logHeight y / finrank ℚ L * finrank ℚ K := by
  have h2 : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [← aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem f, div_mul_cancel₀ _ h2]
  exact eq_of_number_field_lem_40 fun v b => by rw [v.map_mul, h, one_mul]

private theorem computable_lem_816 :
    Computable fun p : ℕ × ℕ => auxDef_6241 (aux_decl_772 p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable auxDef_10090 := by
    unfold auxDef_10090
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => aux_decl_772 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (aux_sym_6589 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold aux_decl_772
    generalize auxDef_10090 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => auxDef_6241 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold auxDef_6241
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

theorem aux_sym_5421 : AuxNs6593 := by
  refine ⟨fun g N => auxDef_629 (auxDef_6241 (aux_decl_772 g N) 8 (4 * (g + 1)) (4 ^ g)),
    computable_lem_870.comp computable_lem_816, fun g N hN h₄ => ?_⟩
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, aux_sym_9646, s, n, hX⟩ :=
    complex_option_lt_lem hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, aux_sym_5201 Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := complex_norm_le_of_matrix_lem_4 (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, aux_sym_6589⟩ :=
    number_field_ring_hom_eq_lem_5 i (n := 2 * N ^ 2) (by positivity) (aux_eq_lem_14490 (g := g) (M := N))
  have card : Fintype.card (aux_sym_6119 (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.aux_lem_1237 hA (decay χ hχ) aux_sym_9646 (by exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : aux_sym_4578 Ω (aux_sym_283 b) = α * i (y b) := congrFun hy b
      simp only [aux_eq_lem_6215 h.1, e, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul, map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, aux_eq_lem_6215 h.1]
      exact mul_ne_zero (ne_zero_of_complex_lem_37 _) (ne o)
  rw [logHeight_pow, finrank_eq_of_number_field_ring_hom_lem_2 f aux_sym_6589, finrank_eq_of_number_field_ring_hom_lem_2 f aux_sym_6589,
    finrank_eq_of_number_field_ring_hom_lem_2 f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => aux_sym_6589 v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  beta_reduce
  generalize auxDef_629 (auxDef_6241 (aux_decl_772 g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have aux_sym_10106 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne', mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 aux_sym_10106]

end AuxNs4304
