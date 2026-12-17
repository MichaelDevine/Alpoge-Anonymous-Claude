module
public import Proofs.NumberField.NumberFieldMatrixRingHom8
public import Proofs.Calculus.SubringZmodPrime

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open AuxNs645


private lemma AuxNs645.AuxNs3419.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : AuxNs3419 R f)
    (hfg : ∀ x, f x = g x) : AuxNs3419 R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev zmodComplexDef_20 (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma aux_mem_lem_1657 (p : ℕ) [Fact p.Prime] : zmodComplexDef_20 p ∈ aux_sym_540 p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma norm_eq_of_prime_lem_20 (p : ℕ) [Fact p.Prime] : ‖zmodComplexDef_20 p‖ = 1 := by
  rw [zmodComplexDef_20, ZMod.stdAddChar_apply]
  simp

private lemma aux_eq_lem_8583 (p : ℕ) [Fact p.Prime] : zmodComplexDef_20 p ^ p = 1 := by
  rw [zmodComplexDef_20, zmod_complex_eq_of_prime_lem_4, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def auxDef_2032 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (complexProdDef_6 (x ^ p) ^ (24 * p) * (complexProdDef_6 (x ^ (p * p)) ^ 24)⁻¹)
  else zmodComplexDef_20 p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    complexProdDef_6 (x ^ p) ^ (24 * p) *
      (complexProdDef_6 (zmodComplexDef_20 p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma complex_of_zmod_prime_lem_5 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    AuxNs3419 (aux_sym_540 p) (fun x => (p : ℂ) ^ 12 * auxDef_2032 p a x) := by
  set R := aux_sym_540 p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := complex_norm_ne_zero_of_subring_lem_3 R hp1
  have hP2 := complex_norm_ne_zero_of_subring_lem_3 R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have h_step_40546 : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).aux_decl_130 (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [auxDef_2032, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := zmodComplexDef_20 p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (aux_mem_lem_1657 p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, norm_eq_of_prime_lem_20, one_pow]
    have hQ := complex_norm_ne_zero_of_subring_lem hζ hζ1
    have hinv := (hQ.1.pow 24).aux_decl_130 (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show complexProdDef_6 (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ h_step_40546 (Subring.pow_mem _ (aux_mem_lem_1657 p) _)
    refine ((((of_subring_complex_lem_2 hc).mul (of_subring_complex_lem_4 R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [auxDef_2032, ite_eq_right ha]
    ring

private lemma complex_norm_eq_zero_of_zmod_lem (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (auxDef_2032 p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ aux_sym_540 p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := complex_of_zmod_prime_lem_5 p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * auxDef_8631 (fun x => (p : ℂ) ^ 12 * auxDef_2032 p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.aux_sym_132 hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [auxDef_8631, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, auxDef_2032]
    split_ifs with ha
    · simp [(complex_norm_ne_zero_of_subring_lem_3 ⊥ (by omega : 1 ≤ p)).2.2,
        (complex_norm_ne_zero_of_subring_lem_3 ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma complex_eq_of_prime_lem_11 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma complex_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((primeDef_122 p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, primeDef_122]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma complex_of_prime_lem (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((primeDef_104 p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      zmodComplexDef_20 p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, zmodComplexDef_20, zmod_complex_eq_of_prime_lem_4]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, primeDef_104]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma aux_lem_31420 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * zmodComplexDef_5 τ a =
      auxDef_2032 p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := aux_lem_19043 τ
  rw [complex_eq_of_prime_lem_11 p τ] at hΔ
  have aux_sym_4735 := (complex_norm_ne_zero_of_subring_lem_3 ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold zmodComplexDef_5 auxDef_2032
  split_ifs with ha
  · have h_step_49276 := aux_lem_19043 (primeDef_122 p • τ)
    rw [complex_of_prime_lem_3 p τ] at h_step_49276
    have aux_sym_2947 := (complex_norm_ne_zero_of_subring_lem_3 ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, h_step_49276, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (complexProdDef_6 (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have h_step_27241 := aux_lem_19043 (primeDef_104 p • ((b : ℝ) +ᵥ τ))
    rw [complex_of_prime_lem p τ b] at h_step_27241
    have hζ1 : ‖zmodComplexDef_20 p ^ b‖ = 1 := by rw [norm_pow, norm_eq_of_prime_lem_20, one_pow]
    have aux_sym_3652 := (complex_norm_ne_zero_of_subring_lem (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have aux_sym_4691 : zmodComplexDef_20 p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, h_step_27241, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (complexProdDef_6 (x ^ p)) 24 p]
    have hw : zmodComplexDef_20 p ^ b * zmodComplexDef_20 p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, aux_eq_lem_8583, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma complex_eq_lem_85 (M : SL(2, ℤ)) {w z : ℍ}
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

private lemma eq_of_complex_lem_908 {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := complex_eq_lem_85 (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma complex_eq_of_prime_lem_17 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((primeDef_122 p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [primeDef_122, Complex.real_smul]

private lemma complex_eq_of_prime_lem_13 (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((primeDef_104 p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [primeDef_104, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def auxDef_618 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * zmodComplexDef_5 τ a

private lemma zmod_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    auxDef_618 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have aux_sym_6589 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, aux_sym_6589]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    eq_of_complex_lem_908 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [auxDef_618, zmodComplexDef_5, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [eq_of_complex_lem_908 (w := primeDef_122 p • ((1 : ℝ) +ᵥ τ)) (z := primeDef_122 p • τ) p
      (by simp only [complex_eq_of_prime_lem_17, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [auxDef_618, zmodComplexDef_5, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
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
    rw [eq_of_complex_lem_908 (w := primeDef_104 p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := primeDef_104 p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [complex_eq_of_prime_lem_13, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma of_complex_lem_546 {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma zmod_of_prime_lem (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    auxDef_618 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have aux_sym_6589 : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, aux_sym_6589]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have h_step_43856 : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := complex_eq_lem_85 ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [auxDef_618, zmodComplexDef_5, h_step_43856, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have aux_sym_4153 : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, aux_sym_4153, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine of_complex_lem_546 hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := primeDef_104 p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [complex_eq_of_prime_lem_13]; simp
    have := complex_eq_lem_85 ModularGroup.S (w := primeDef_122 p • ModularGroup.S • τ) (z := z)
      (by rw [complex_eq_of_prime_lem_17, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases aux_sym_4153 : a 1 = 0
    · simp only [aux_sym_4153, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine of_complex_lem_546 hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := complex_eq_lem_85 ModularGroup.S
        (w := primeDef_104 p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := primeDef_122 p • τ)
        (by
          rw [complex_eq_of_prime_lem_13, complex_eq_of_prime_lem_17, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [complex_eq_of_prime_lem_17]
      simp
      ring
    · simp only [aux_sym_4153, ite_false]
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
      refine of_complex_lem_546 hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((primeDef_104 p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [complex_eq_of_prime_lem_13]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := complex_eq_lem_85 M (w := primeDef_104 p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := primeDef_104 p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [complex_eq_of_prime_lem_13, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma eq_of_zmod_lem_357 {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma zmod_eq_lem_247 {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma zmod_ne_zero_of_prime_lem_5 (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← eq_of_zmod_lem_357, mul_inv_cancel, zmod_eq_lem_247, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def matrixSubgroupZmodDef_4 (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    auxDef_618 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (zmod_ne_zero_of_prime_lem_5 p ha γ), map_mul,
      eq_of_zmod_lem_357, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← eq_of_zmod_lem_357, ← map_mul, inv_mul_cancel, map_one, zmod_eq_lem_247,
        Matrix.vecMul_one]
    have h := hγ a' (zmod_ne_zero_of_prime_lem_5 p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma eq_of_prime_lem_135 (p : ℕ) [Fact p.Prime] : matrixSubgroupZmodDef_4 p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => zmod_of_prime_lem p a ha
  · exact fun a _ => zmod_of_prime_lem_5 p a

theorem aux_lem_8337 : auxDef_10570 := by
  intro h_step_56161 p _ aux_sym_8215
  have aux_sym_4200 := fun a => complex_norm_eq_zero_of_zmod_lem p a
  choose c h_step_48676 h_step_44098 hc0 using aux_sym_4200
  have h_step_3546 : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      auxDef_618 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (eq_of_prime_lem_135 p ▸ Subgroup.mem_top γ : γ ∈ matrixSubgroupZmodDef_4 p) a ha
  have aux_sym_4336 : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = auxDef_618 p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [auxDef_618, aux_lem_31420]
      exact h_step_48676 _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have h_step_14951 : ∀ γ δ : SL(2, ℤ),
        auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [h_step_3546 _ _ (zmod_ne_zero_of_prime_lem_5 p ha γ), map_mul, eq_of_zmod_lem_357, Matrix.vecMul_vecMul]
    have h_step_29544 : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := h_step_56161 p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => auxDef_618 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum h_step_14951 h_step_29544
    refine ⟨g, fun _ => ⟨by simpa [zmod_eq_lem_247] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [zmod_eq_lem_247] using this
  choose e he using aux_sym_4336
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (zmod_ne_zero_of_prime_lem_5 p ha γ)).1]
    exact h_step_3546 a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact h_step_44098 a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end AuxNs3019
