import Proofs.NumberField.NumberFieldFinrankAlgHomEqZero3

noncomputable section
namespace aux_sym_5167.AuxNs391
open NumberField IsDedekindDomain Height Module WithZero IntermediateField aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field AuxNs1900
open aux_sym_5167.aux_sym_6426.Field.aux_sym_9806

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem finrank_le_lem_2 (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem finrank_le_lem_48 (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := finrank_le_lem_2 (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem finrank_le_lem_31 (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := finrank_le_lem_48 n

theorem finrank_le_lem_11 {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := finrank_le_lem_2 (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem sum_le_lem_16 (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem finrank_le_lem_72 (x y : M) (j : Fin 4) :
    logHeight₁ (auxDef_8488 x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := finrank_le_lem_31 (M := M) 2
  have a1 := finrank_le_lem_2 x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have aux_sym_6438 := logHeight₁_mul_le 2 (y ^ 2)
  have aux_sym_6135 := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 aux_sym_6438 aux_sym_6135
  fin_cases j <;> simp [auxDef_8488, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem finrank_le_lem_43 (hx : x ≠ 0) (hy : y ≠ 0) (g : aux_decl_973 x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold aux_decl_973 at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := finrank_le_lem_31 (M := M) 2
  have a1 := finrank_le_lem_11 (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := finrank_le_lem_11 (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := finrank_le_lem_2 (2 * x / (x + 1) ^ 2) (-2)
  have aux_sym_6438 := finrank_le_lem_2 (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have aux_sym_6135 := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have aux_sym_1912 := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := finrank_le_lem_2 x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 aux_sym_6438 aux_sym_1912 a7
  rw [logHeight₁_inv] at aux_sym_6135
  rw [← div_eq_mul_inv] at aux_sym_1912
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem finrank_le_lem_5 (hx : x ≠ 0) (hy : y ≠ 0) (g : aux_decl_973 x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := finrank_le_lem_31 (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := finrank_le_lem_43 hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := finrank_le_lem_11 (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [finrank_le_lem_11 (x := w) (a := 4) (b := 8) (by linear_combination h), finrank_le_lem_31 (M := M) 4, finrank_le_lem_31 (M := M) 8]
    · have := finrank_le_lem_11 (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (finrank_le_lem_43 hy hx (aux_lem_25220 x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem finrank_le_lem_7 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : aux_decl_973 x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (h_step_21241 : numberFieldExpFinsetDef_2 S (auxDef_8488 x y)) : (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + aux_decl_297 (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := finrank_le_lem_2 ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [finrank_le_lem_2 (4 * x) 3, logHeight₁_mul_le 4 x, finrank_le_lem_31 (M := F) 3, finrank_le_lem_31 (M := F) 4, finrank_le_lem_31 (M := F) 7,
      finrank_le_lem_31 (M := F) 8]
  have f2 := ne_of_number_field_lem_2 (2 : F) two_ne_zero
  have c1 := le_of_number_field_lem_32 (· ∈ S) _ hS f2
  have c2 := (le_of_number_field_exp_lem (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := exp_eq_of_number_field_lem_3 v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (finrank_le_lem_31 2)
  have h_step_275 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      aux_decl_297 A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace h_step_275 : {v | A v}.Finite := h_step_275.subset fun v aux_sym_6589 => (hA v).1 aux_sym_6589
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v aux_sym_6589 => by
    rw [hA, not_or, not_not] at aux_sym_6589; exact aux_sym_6589
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨aux_sym_10880, h_step_7652⟩ : ∃ aux_sym_10880 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, aux_sym_10880 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_step_2853 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v aux_sym_6589
    obtain ⟨h_step_3190, hlt⟩ := (aux_sym_5944 v).1 aux_sym_6589
    obtain ⟨h_step_36671, h2⟩ := hoff v h_step_3190
    obtain ⟨m, hm, hxm, h_step_19103⟩ := (exp_finset_lt_of_number_field_lem v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_step_19103
      exact h_step_21241 v h_step_36671 h_step_19103
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v aux_sym_6589
    obtain ⟨h_step_3190, hlt⟩ := (hPl v).1 aux_sym_6589
    obtain ⟨h_step_36671, h2⟩ := hoff v h_step_3190
    obtain ⟨m, hm, hxm⟩ := (exp_finset_lt_of_number_field_lem v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have h_step_4260 : ∀ v, aux_sym_10880 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v aux_sym_6589
    obtain ⟨h_step_3190, hlt⟩ := (h_step_7652 v).1 aux_sym_6589
    obtain ⟨h_step_36671, h2⟩ := hoff v h_step_3190
    obtain ⟨m, hm, hgm⟩ := (exp_finset_lt_of_number_field_lem v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_step_12891 := le_of_number_field_exp_lem x 4 Z hx h_step_2853
  have h_step_48520 := le_of_number_field_exp_lem x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have aux_sym_4071 := le_of_number_field_exp_lem _ 2 aux_sym_10880 hg h_step_4260
  rw [logHeight₁_inv] at h_step_48520
  have hxf := ne_of_number_field_lem_2 x hx
  have h_step_10056 : {v | Z v}.Finite := hxf.subset fun v aux_sym_6589 => ne_of_lt ((aux_sym_5944 v).1 aux_sym_6589).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v aux_sym_6589 => ne_of_gt ((hPl v).1 aux_sym_6589).2
  have hGf : {v | aux_sym_10880 v}.Finite :=
    (ne_of_number_field_lem_2 _ hg).subset fun v aux_sym_6589 => ne_of_lt ((h_step_7652 v).1 aux_sym_6589).2
  have h_step_45016 : {v | Pl v ∨ aux_sym_10880 v}.Finite := (hPf.union hGf).subset fun v aux_sym_6589 => aux_sym_6589
  have h_step_46953 : {v | Z v ∨ (Pl v ∨ aux_sym_10880 v)}.Finite := (h_step_10056.union h_step_45016).subset fun v aux_sym_6589 => aux_sym_6589
  have h_step_46833 : {v | A v ∨ (Z v ∨ (Pl v ∨ aux_sym_10880 v))}.Finite := (h_step_275.union h_step_46953).subset fun v aux_sym_6589 => aux_sym_6589
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ aux_sym_10880 v)) := by
    intro v aux_sym_6589
    by_cases h_step_3190 : A v
    · exact Or.inl h_step_3190
    right
    rcases aux_sym_6589 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_step_3190, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((aux_sym_5944 v).2 ⟨h_step_3190, hx1⟩)
      · refine Or.inr (Or.inr ((h_step_7652 v).2 ⟨h_step_3190, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := le_of_number_field_lem_3 _ _ h_step_46833 hcov
  have h2 := le_of_number_field_lem_32 A _ h_step_275 h_step_46953
  have h3 := le_of_number_field_lem_32 Z _ h_step_10056 h_step_45016
  have h4 := le_of_number_field_lem_32 Pl aux_sym_10880 hPf hGf
  push_cast at h_step_12891 h_step_48520 aux_sym_4071
  linarith

theorem finrank_log_le_of_alg_hom_lem_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : polyCoeffDef_18 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : auxDef_8992 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (h_step_21241 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * aux_decl_297 (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_step_43083 : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ aux_decl_297 (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le h_step_43083
  push_cast
  obtain ⟨σ, X, Y, l, hX, h_step_33655, hl, hG, hs⟩ := aux_ne_zero_lem_722 _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := finrank_le_lem_5 (x := X) (y := Y) (by simpa using hX) (by simpa using h_step_33655) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((auxDef_8488 X Y j : M) : AlgebraicClosure F) = auxDef_8488 (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := aux_lem_14544 F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (auxDef_8488 X Y 0)⁻¹ * auxDef_8488 X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((auxDef_8488 X Y 0 : M) : AlgebraicClosure F)⁻¹ * (auxDef_8488 X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (auxDef_8488 X Y 0)⁻¹ (auxDef_8488 X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [finrank_le_lem_72 X Y 0, finrank_le_lem_72 X Y j]
    have t := sum_le_lem_16 ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * auxDef_8488 X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := eq_of_ring_hom_lem_434 _ X Y l hX h_step_33655 hl hG hF ((aux_sym_9552 _ X Y l hX h_step_33655 hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := ne_zero_of_ring_hom_lem_8 _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map h_step_33655) hl
    hG hs i
  have t := sum_le_lem_16 (auxDef_8488 x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • auxDef_8488 x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (aux_decl_297 (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := finrank_le_lem_11 (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [finrank_le_lem_31 (M := F) 2, finrank_le_lem_31 (M := F) 3]
    have h1 := finrank_le_lem_7 hS hx hy g q (of_number_field_exp_lem S s π c x y i hπ hc e' h_step_21241)
    have h2 := mul_le_mul_of_nonneg_right (hA _ aux_lem_1018 3 _ 8 coeff_le_lem_26 F rfl x
      (by rw [poly_aeval_eq_lem_6]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int polyDef_89,
      poly_eq_lem_73, poly_aeval_eq_lem_6, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [finrank_le_lem_72 x y 0, finrank_le_lem_72 x y 1, finrank_le_lem_72 x y 2, finrank_le_lem_72 x y 3, (finrank_le_lem_43 hx hy g).1]

open aux_sym_5167.V.aux_sym_7037 AuxNs3019 AuxNs5844.aux_sym_223 aux_sym_6426.AuxNs3439 in
theorem finrank_log_le_of_exp_lem {s : Fin 4 → F} (p : auxDef_210 s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * aux_decl_297 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : numberFieldExpDef_8 s ≤ aux_decl_297 (· ∈ S) := le_of_number_field_lem_3 _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have h_step_21241 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v aux_sym_6589 e => by
      obtain ⟨k, -, aux_sym_6527⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v aux_sym_6589 k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq aux_sym_6527).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← aux_sym_6527]
  refine (finrank_alg_hom_le_of_number_field_lem F s p).elim (fun y => (finrank_log_le_of_alg_hom_lem_2 hS (aux_lem_26544 (aux_lem_4253 aux_lem_23775)) i p.2.1 y h_step_21241).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((aux_le_lem_7694 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * auxDef_13606 auxDef_5491 auxDef_8750 E.aux_sym_2105 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (auxDef_13606 auxDef_5491 auxDef_8750 E.aux_sym_2105 e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := aux_lem_7311 (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (auxDef_5491 e e n) := .aux_lem_217 (a.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
      have b : Le 5 5 x (auxDef_8750 e e n) := .aux_lem_217 (b.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
      have c : Le 5 10 x (E.aux_sym_2105 d (auxDef_5491 e e n)) :=
        .aux_lem_217 ((E.aux_le_lem_4299 _ _).trans (aux_le_lem_10278 9 _)) (by omega) (by aux_sym_9406)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize auxDef_13606 auxDef_5491 auxDef_8750 E.aux_sym_2105 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by aux_sym_9406
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (aux_le_lem_991 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (aux_le_lem_7694 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem finrank_log_le_lem_16 (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (h_step_21241 : ∃ i, n i ≠ 8)
    (p : auxDef_210 fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * aux_decl_297 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := h_step_21241
  refine finrank_log_le_of_exp_lem hS p i fun v aux_sym_6589 k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v aux_sym_6589
  have g := fun j => aux_sym_1022.aux_sym_4893 _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem finrank_log_le_lem_22 (N : ℕ) (h7 : 7 ≤ N) (h_step_21241 : N ≠ 8) (c x : Fin 4 → F) (p : auxDef_210 fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (finrank_log_le_of_exp_lem (aux_lem_30179 c0) p 0 fun v aux_sym_6589 k hk => ?_))
  have g := fun j => aux_sym_177 h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) aux_sym_6589
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 h_step_21241, fun j => (g j).1⟩

end aux_sym_5167.AuxNs391
