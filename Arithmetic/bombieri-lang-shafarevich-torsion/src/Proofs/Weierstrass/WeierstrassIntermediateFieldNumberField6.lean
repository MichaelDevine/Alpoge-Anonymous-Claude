import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392

open Polynomial IntermediateField

noncomputable section

namespace AuxNs3487

theorem aux_lem_33041 : logDef_97 := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem aux_le_lem_7207 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ aux_decl_372 x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem aux_lem_12229 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (aux_sym_8690 : WeierstrassCurve.VariableChange F), aux_sym_8690 • E = aux_sym_7379 l := by
  have h_step_56180 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [h_step_56180]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have aux_sym_5488 : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, aux_sym_5187⟩ := IsAlgClosed.exists_root _ (by rw [aux_sym_5488]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at aux_sym_5187
  obtain ⟨aux_sym_7858, h_step_9279⟩ : ∃ aux_sym_7858 : F, aux_sym_7858 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have aux_sym_2090 : E.a₂ = -(e1 + e2 + aux_sym_7858) - E.a₁ ^ 2 / 4 := by rw [h_step_9279]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) - E.a₁ * E.a₃ / 2 := by
    rw [h_step_9279]; linear_combination aux_sym_5187
  have h_step_33918 : E.a₆ = -(e1 * e2 * aux_sym_7858) - E.a₃ ^ 2 / 4 := by
    rw [h_step_9279]; linear_combination he1 - e1 * aux_sym_5187
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - aux_sym_7858) * (e2 - aux_sym_7858)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, aux_sym_2090, ha4, h_step_33918]
    ring
  have h_step_36501 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply h_step_36501
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have h_step_48250 : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst h_step_48250
  refine ⟨(aux_sym_7858 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, aux_sym_7379]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, aux_sym_7379, aux_decl_67, Units.val_inv_eq_inv_val,
      Units.val_mk0, aux_sym_2090]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, aux_sym_7379]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, aux_sym_7379, Units.val_inv_eq_inv_val,
      Units.val_mk0, aux_sym_2090, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, aux_sym_7379, Units.val_inv_eq_inv_val,
      Units.val_mk0, aux_sym_2090, ha4, h_step_33918]
    field_simp
    ring

theorem aux_le_lem_8251 (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ logDef_26 d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with h_step_47152
  have h_step_17414 : (d : ℝ) ≤ X := by rw [h_step_47152]; nlinarith
  have hX : 1 ≤ X := le_trans hd' h_step_17414
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | h_step_7190
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have h_step_6198 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have aux_sym_5417 : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have h_step_45997 : 1 ≤ X * u := by nlinarith
  have h_step_590 : A ≤ 1011960000 * (X * u) := by
    have aux_sym_8407 : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have aux_sym_6691 : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left aux_sym_8407 (by positivity)
    have aux_sym_5404 : (d : ℝ) * u ≤ X * u := by nlinarith
    have aux_sym_9087 : X ≤ X * u := by nlinarith
    have aux_sym_7089 : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [h_step_47152]; ring
    linarith
  have hell : ((logDef_26 d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((logDef_26 d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold logDef_26
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le h_step_590 (by positivity)
    nlinarith
  have aux_sym_3331 : (N : ℝ) ≤ ((logDef_26 d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [h_step_6198]; exact le_trans aux_sym_3331 (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := h_step_6198.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem exists_of_weierstrass_lem_5 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, weierstrassDef_63 W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, aux_sym_8690, h⟩ := aux_lem_12229 (W.baseChange (AlgebraicClosure K))
  exact ⟨l, aux_sym_8690, h⟩

end AuxNs3487

theorem aux_lem_20876 : logDef_97 := AuxNs3487.aux_lem_33041

theorem AuxNs532 : AuxNs57 := by
  intro hIE h_step_27164 _ K _ _ W _ N aux_sym_7610 aux_sym_9897
  obtain ⟨l, h_step_3829⟩ := AuxNs3487.exists_of_weierstrass_lem_5 W
  exact AuxNs3487.aux_le_lem_8251 _ _ _ _ Module.finrank_pos (AuxNs3487.aux_le_lem_7207 _)
    (h_step_27164 K W l h_step_3829) (hIE K W N l h_step_3829 aux_sym_7610 aux_sym_9897)

end

end aux_sym_8266.aux_sym_6392
