module
public import Proofs.AbelianHeights.CorollariesDiscrPrimeCoeff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs76Abs358

@[expose] public section

namespace Corollaries

open AbcStatement UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open CombinatoricsGraphNs76


private lemma CombinatoricsGraphNs76.CombinatoricsGraphNs516.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : CombinatoricsGraphNs516 R f)
    (hfg : ∀ x, f x = g x) : CombinatoricsGraphNs516 R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev zmodDef_408 (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma core_arithmetic_mem_lem_784 (p : ℕ) [Fact p.Prime] : zmodDef_408 p ∈ matrixZmodPrimeDef p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma prime_norm_zmod_eq_lem (p : ℕ) [Fact p.Prime] : ‖zmodDef_408 p‖ = 1 := by
  rw [zmodDef_408, ZMod.stdAddChar_apply]
  simp

private lemma zmod_eq_lem_588 (p : ℕ) [Fact p.Prime] : zmodDef_408 p ^ p = 1 := by
  rw [zmodDef_408, zmod_eq_of_prime_lem_36, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def injDef_28 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (discrProdDef (x ^ p) ^ (24 * p) * (discrProdDef (x ^ (p * p)) ^ 24)⁻¹)
  else zmodDef_408 p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    discrProdDef (x ^ p) ^ (24 * p) *
      (discrProdDef (zmodDef_408 p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma matrix_linear_eq_of_prime_zmod_lem_8 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    CombinatoricsGraphNs516 (matrixZmodPrimeDef p) (fun x => (p : ℂ) ^ 12 * injDef_28 p a x) := by
  set R := matrixZmodPrimeDef p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := norm_ne_zero_lem_66 R hp1
  have hP2 := norm_ne_zero_lem_66 R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have h_eq_hyp_7056 : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).core_arithmetic_eq_lem_90 (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [injDef_28, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := zmodDef_408 p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (core_arithmetic_mem_lem_784 p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, prime_norm_zmod_eq_lem, one_pow]
    have hQ := norm_ne_zero_lem_16 hζ hζ1
    have hinv := (hQ.1.pow 24).core_arithmetic_eq_lem_90 (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show discrProdDef (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ h_eq_hyp_7056 (Subring.pow_mem _ (core_arithmetic_mem_lem_784 p) _)
    refine ((((combinatorics_graph_eq_lem_518 hc).mul (combinatorics_graph_eq_lem_732 R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [injDef_28, ite_eq_right ha]
    ring

private lemma has_sum_norm_eq_zero_of_prime_zmod_lem (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (injDef_28 p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ matrixZmodPrimeDef p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := matrix_linear_eq_of_prime_zmod_lem_8 p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * absDef_358 (fun x => (p : ℂ) ^ 12 * injDef_28 p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.has_sum_coeff_eq_of_has_prod_norm_lem hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [absDef_358, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, injDef_28]
    split_ifs with ha
    · simp [(norm_ne_zero_lem_66 ⊥ (by omega : 1 ≤ p)).2.2,
        (norm_ne_zero_lem_66 ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma matrix_linear_eq_of_prime_lem_62 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma matrix_linear_eq_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((IsPrimePrimeLtPred2 p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, IsPrimePrimeLtPred2]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma matrix_linear_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((IsPrimeZmodPrimeLtPred p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      zmodDef_408 p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, zmodDef_408, zmod_eq_of_prime_lem_36]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, IsPrimeZmodPrimeLtPred]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma deriv_eq_of_mvpoly_poly_lem_212 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * discrZmodZmodDef τ a =
      injDef_28 p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := discr_eq_lem_52 τ
  rw [matrix_linear_eq_of_prime_lem_62 p τ] at hΔ
  have val_fld_2826 := (norm_ne_zero_lem_66 ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold discrZmodZmodDef injDef_28
  split_ifs with ha
  · have h_mvpoly_poly_hyp_142 := discr_eq_lem_52 (IsPrimePrimeLtPred2 p • τ)
    rw [matrix_linear_eq_of_prime_lem_18 p τ] at h_mvpoly_poly_hyp_142
    have val_fld_1674 := (norm_ne_zero_lem_66 ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, h_mvpoly_poly_hyp_142, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (discrProdDef (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have h_step_hyp_30862 := discr_eq_lem_52 (IsPrimeZmodPrimeLtPred p • ((b : ℝ) +ᵥ τ))
    rw [matrix_linear_eq_of_prime_lem_8 p τ b] at h_step_hyp_30862
    have hζ1 : ‖zmodDef_408 p ^ b‖ = 1 := by rw [norm_pow, prime_norm_zmod_eq_lem, one_pow]
    have val_fld_2138 := (norm_ne_zero_lem_16 (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have prop_fld_972 : zmodDef_408 p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, h_step_hyp_30862, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (discrProdDef (x ^ p)) 24 p]
    have hw : zmodDef_408 p ^ b * zmodDef_408 p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, zmod_eq_lem_588, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma discr_eq_lem_8 (M : SL(2, ℤ)) {w z : ℍ}
    (h : (w : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1) :
    ModularForm.discriminant w = ((M 1 0 : ℂ) * z + M 1 1) ^ 12 * ModularForm.discriminant z := by
  have hd : ((M 1 0 : ℂ) * z + M 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : w = M • z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, eq_div_iff (by simpa using hd)]
    simpa using h
  have hinv : (⇑CuspForm.discriminant ∣[(12 : ℤ)] M) = ⇑CuspForm.discriminant :=
    SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩
  have hz := congr_fun hinv z
  rw [ModularForm.SL_slash_apply] at hz
  simp only [CuspForm.coe_discriminant] at hz
  rw [hw]
  have hd' : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + M 1 1 := by
    simp [UpperHalfPlane.denom]
  rw [hd', _root_.zpow_neg, zpow_ofNat] at hz
  rw [← hz]
  field_simp

private lemma discr_eq_lem_80 {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := discr_eq_lem_8 (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma matrix_linear_eq_of_prime_lem_72 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((IsPrimePrimeLtPred2 p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [IsPrimePrimeLtPred2, Complex.real_smul]

private lemma matrix_linear_eq_of_prime_lem_66 (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((IsPrimeZmodPrimeLtPred p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [IsPrimeZmodPrimeLtPred, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def zmodZmodDef_22 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * discrZmodZmodDef τ a

private lemma zmod_dvd_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    zmodZmodDef_22 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have core_arithmetic_eq_lem_15176 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, core_arithmetic_eq_lem_15176]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    discr_eq_lem_80 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [zmodZmodDef_22, discrZmodZmodDef, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [discr_eq_lem_80 (w := IsPrimePrimeLtPred2 p • ((1 : ℝ) +ᵥ τ)) (z := IsPrimePrimeLtPred2 p • τ) p
      (by simp only [matrix_linear_eq_of_prime_lem_72, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [zmodZmodDef_22, discrZmodZmodDef, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
    set b := (a 1 / a 0).val
    set b' := ((a 0 + a 1) / a 0).val
    have hb : ((b + 1 : ℕ) : ZMod p) = (b' : ZMod p) := by
      simp only [b, b', ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hdvd : (p : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - (b' : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hb ⊢
      rw [hb, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    rw [discr_eq_lem_80 (w := IsPrimeZmodPrimeLtPred p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := IsPrimeZmodPrimeLtPred p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [matrix_linear_eq_of_prime_lem_66, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma matrix_linear_eq_lem_8548 {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma zmod_dvd_of_prime_lem (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    zmodZmodDef_22 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have core_arithmetic_eq_lem_15176 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, core_arithmetic_eq_lem_15176]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have h_tot_deg_le_hyp_72 : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := discr_eq_lem_8 ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [zmodZmodDef_22, discrZmodZmodDef, h_tot_deg_le_hyp_72, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, polynomial_rings_lt_lem_106, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine matrix_linear_eq_lem_8548 hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := IsPrimeZmodPrimeLtPred p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [matrix_linear_eq_of_prime_lem_66]; simp
    have := discr_eq_lem_8 ModularGroup.S (w := IsPrimePrimeLtPred2 p • ModularGroup.S • τ) (z := z)
      (by rw [matrix_linear_eq_of_prime_lem_72, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases polynomial_rings_lt_lem_106 : a 1 = 0
    · simp only [polynomial_rings_lt_lem_106, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine matrix_linear_eq_lem_8548 hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := discr_eq_lem_8 ModularGroup.S
        (w := IsPrimeZmodPrimeLtPred p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := IsPrimePrimeLtPred2 p • τ)
        (by
          rw [matrix_linear_eq_of_prime_lem_66, matrix_linear_eq_of_prime_lem_72, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [matrix_linear_eq_of_prime_lem_72]
      simp
      ring
    · simp only [polynomial_rings_lt_lem_106, ite_false]
      set b := (a 1 / a 0).val
      set b' := (-a 0 / a 1).val
      have hb : ((b * b' + 1 : ℕ) : ZMod p) = 0 := by
        simp only [b, b', Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
          Nat.cast_one]
        field_simp
        ring
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hM : ((b : ℤ) * -(b' : ℤ)) - (-(t : ℤ)) * p = 1 := by
        have : ((b * b' + 1 : ℕ) : ℤ) = p * t := by exact_mod_cast ht
        push_cast at this
        linarith
      let M : SL(2, ℤ) := ⟨!![(b : ℤ), -(t : ℤ); (p : ℤ), -(b' : ℤ)], by
        simp [Matrix.det_fin_two]; linarith⟩
      refine matrix_linear_eq_lem_8548 hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((IsPrimeZmodPrimeLtPred p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [matrix_linear_eq_of_prime_lem_66]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := discr_eq_lem_8 M (w := IsPrimeZmodPrimeLtPred p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := IsPrimeZmodPrimeLtPred p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [matrix_linear_eq_of_prime_lem_66, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma zmod_eq_lem_1098 {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma prime_zmod_ne_zero_lem_4 {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma zmod_ne_zero_of_prime_lem_10 (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← zmod_eq_lem_1098, mul_inv_cancel, prime_zmod_ne_zero_lem_4, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def primeDef_92 (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    zmodZmodDef_22 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (zmod_ne_zero_of_prime_lem_10 p ha γ), map_mul,
      zmod_eq_lem_1098, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← zmod_eq_lem_1098, ← map_mul, inv_mul_cancel, map_one, prime_zmod_ne_zero_lem_4,
        Matrix.vecMul_one]
    have h := hγ a' (zmod_ne_zero_of_prime_lem_10 p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma abs_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] : primeDef_92 p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => zmod_dvd_of_prime_lem p a ha
  · exact fun a _ => zmod_dvd_of_prime_lem_4 p a

theorem matrix_linear_eq_lem_3510 : IsAbelianHeightsEqPred868 := by
  intro h_step_hyp_63424 p _ prop_fld_1748
  have matrix_linear_eq_lem_5150 := fun a => has_sum_norm_eq_zero_of_prime_zmod_lem p a
  choose c h_step_hyp_54984 h_step_hyp_49822 hc0 using matrix_linear_eq_lem_5150
  have h_step_hyp_4030 : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      zmodZmodDef_22 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (abs_eq_of_prime_lem_2 p ▸ Subgroup.mem_top γ : γ ∈ primeDef_92 p) a ha
  have sumDef_264 : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = zmodZmodDef_22 p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [zmodZmodDef_22, deriv_eq_of_mvpoly_poly_lem_212]
      exact h_step_hyp_54984 _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have h_step_hyp_16958 : ∀ γ δ : SL(2, ℤ),
        zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [h_step_hyp_4030 _ _ (zmod_ne_zero_of_prime_lem_10 p ha γ), map_mul, zmod_eq_lem_1098, Matrix.vecMul_vecMul]
    have h_step_hyp_33556 : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := h_step_hyp_63424 p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => zmodZmodDef_22 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum h_step_hyp_16958 h_step_hyp_33556
    refine ⟨g, fun _ => ⟨by simpa [prime_zmod_ne_zero_lem_4] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [prime_zmod_ne_zero_lem_4] using this
  choose e he using sumDef_264
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (zmod_ne_zero_of_prime_lem_10 p ha γ)).1]
    exact h_step_hyp_4030 a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact h_step_hyp_49822 a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end Corollaries
