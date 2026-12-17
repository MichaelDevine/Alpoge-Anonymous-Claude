module
public import Proofs.Integration.IntegralMatrixDetLe2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private theorem norm_lt_of_complex_lem_9 {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) : ‖w ^ (n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hw (Nat.succ_ne_zero n)

private theorem ne_zero_of_complex_norm_lem_2 {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ < 1) (n : ℕ) :
    1 - u * w ^ (n + 1) ≠ 0 := by
  intro h
  have h' : ‖u * w ^ (n + 1)‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    exact norm_lt_of_complex_lem_9 hw n
  rw [← sub_eq_zero.mp h, norm_one] at h'
  exact lt_irrefl _ h'

private theorem complex_log_of_norm_lem_2 {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => Complex.log (1 - w ^ (n + 1)) := by
  have h : Summable fun n : ℕ => -w ^ (n + 1) := by
    refine Summable.of_norm ?_
    simpa [norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
  simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable h

private theorem complex_exp_eq_of_norm_lem {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - w ^ (n + 1))) = ∏' n : ℕ, (1 - w ^ (n + 1)) :=
  Complex.cexp_tsum_eq_tprod
    (fun n => by simpa using ne_zero_of_complex_norm_lem_2 (u := 1) norm_one hw n)
    (complex_log_of_norm_lem_2 hw)

private theorem prod_eq_lem_63 (z : ℍ) :
    ModularForm.discriminant z = qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod,
    ← (ModularForm.multipliable_one_sub_pow (norm_qParam_lt_one one_pos z.2)).tprod_pow]

private theorem prod_of_complex_lem {z : ℂ} (hz : 0 < z.im) :
    ModularForm.discriminant (ofComplex z) =
      qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [prod_eq_lem_63, ofComplex_apply_of_im_pos hz]

private theorem aux_sym_7497 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem complex_eq_lem_36 (z : ℂ) : qParam 1 ((p : ℂ) * z) = qParam p z ^ (p ^ 2) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem zmod_complex_eq_lem_3 (z : ℂ) (κ : ZMod p) :
    qParam 1 ((z + (κ.val : ℂ)) / p) = ZMod.stdAddChar κ * qParam p z := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [qParam, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem zmod_prod_eq_of_complex_lem (u : ℂ) :
    ∏ b : ZMod p, (1 - ZMod.stdAddChar b * u) = 1 - u ^ p := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  have key := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) u hp
  rw [one_pow] at key
  have h_step_5657 : Finset.univ.image (fun b : ZMod p => ZMod.stdAddChar b) =
      Polynomial.nthRootsFinset p (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨b, rfl⟩ := hx
      rw [Polynomial.mem_nthRootsFinset hp, ← AddChar.map_nsmul_eq_pow]
      simp [nsmul_eq_mul]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ ZMod.injective_stdAddChar,
        Finset.card_univ, ZMod.card]
  rw [key, ← h_step_5657, Finset.prod_image fun a _ b _ h => ZMod.injective_stdAddChar h]

private theorem complex_sum_lem_22 {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) :
    HasSum (fun x : ℕ × ZMod p => (if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hg : Function.Injective fun n : ℕ => (n, ((n : ZMod p) + 1) * κ) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (complex_log_of_norm_lem_2 hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, ↓reduceIte, one_mul]
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast
    ring_nf
  · intro x hx
    split_ifs with h
    · exact absurd ⟨x.1, Prod.ext rfl h.symm⟩ hx
    · exact zero_mul _

private theorem aux_eq_lem_12059 (n : ℕ) : p * n + (p - 1) + 1 = p * (n + 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [add_assoc, Nat.sub_add_cancel hp]
  ring

private theorem aux_injective_lem_34 : Function.Injective fun n : ℕ => p * n + (p - 1) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_right_cancel h)

private theorem eq_of_zmod_lem_221 {a : ℕ} (ha : (a : ZMod p) + 1 = 0) :
    ∃ n, p * n + (p - 1) = a := by
  rw [← Nat.cast_succ, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      exact absurd hm (Nat.succ_ne_zero a)
    · exact h
  refine ⟨m - 1, ?_⟩
  have h := aux_eq_lem_12059 (p := p) (m - 1)
  rw [Nat.sub_add_cancel hm1, ← hm] at h
  omega

private theorem zmod_eq_zero_lem (n : ℕ) : ((p * n + (p - 1) : ℕ) : ZMod p) + 1 = 0 := by
  rw [← Nat.cast_add_one, aux_eq_lem_12059, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem zmod_complex_eq_zero_of_norm_lem {T : ℂ} (hT : ‖T‖ < 1) :
    HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hg : Function.Injective fun n : ℕ => (p * n + (p - 1), (0 : ZMod p)) :=
    fun _ _ h => aux_injective_lem_34 (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (complex_log_of_norm_lem_2 hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, zmod_eq_zero_lem, and_self, ↓reduceIte, one_mul,
      AddChar.map_zero_eq_one]
    rw [← pow_mul, aux_eq_lem_12059]
  · intro x hx
    split_ifs with h
    · obtain ⟨n, hn⟩ := eq_of_zmod_lem_221 h.1
      exact absurd ⟨n, Prod.ext hn h.2.symm⟩ hx
    · exact zero_mul _

private theorem zmod_complex_eq_zero_of_norm_lem_2 {T : ℂ} (hT : ‖T‖ < 1) :
    ∃ S, HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) S ∧
      Complex.exp S = ∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT hp
  have hnorm : ∀ b : ZMod p, ‖ZMod.stdAddChar b‖ = 1 := fun b => by
    rw [ZMod.stdAddChar_apply]
    simp
  set h : ℕ × ZMod p → ℂ := fun x => Complex.log (1 - ZMod.stdAddChar x.2 * (T ^ p) ^ (x.1 + 1))
    with h_def
  have hsum : Summable h := by
    have h1 : Summable fun x : ℕ × ZMod p => -(T ^ p) ^ (x.1 + 1) * ZMod.stdAddChar x.2 := by
      refine summable_mul_of_summable_norm (f := fun n : ℕ => -(T ^ p) ^ (n + 1))
        (g := fun b : ZMod p => ZMod.stdAddChar b) ?_ Summable.of_finite
      simpa [norm_pow] using
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
    refine (Complex.summable_log_one_add_of_summable h1).congr fun x => ?_
    simp only [h_def]
    ring_nf
  refine ⟨∑' x, h x, ?_, ?_⟩
  · have hg : Function.Injective fun x : ℕ × ZMod p => (p * x.1 + (p - 1), x.2) :=
      fun a b e => Prod.ext (aux_injective_lem_34 (Prod.ext_iff.mp e).1) (Prod.ext_iff.mp e).2
    rw [← hg.hasSum_iff]
    · convert hsum.hasSum using 1
      funext x
      simp only [Function.comp_apply, zmod_eq_zero_lem, ↓reduceIte, one_mul, h_def]
      rw [← pow_mul, aux_eq_lem_12059]
    · intro x hx
      split_ifs with h1
      · obtain ⟨n, hn⟩ := eq_of_zmod_lem_221 h1
        exact absurd ⟨(n, x.2), Prod.ext hn rfl⟩ hx
      · exact zero_mul _
  · have h_step_23817 := hsum.hasSum.prod_fiberwise fun n => hasSum_fintype fun b => h (n, b)
    have aux_sym_8200 : HasProd (fun n : ℕ => 1 - (T ^ (p ^ 2)) ^ (n + 1)) (Complex.exp (∑' x, h x)) := by
      convert h_step_23817.cexp using 1
      funext n
      simp only [Function.comp_apply, h_def, Complex.exp_sum]
      rw [Finset.prod_congr rfl fun b _ => Complex.exp_log (ne_zero_of_complex_norm_lem_2 (hnorm b) hw n),
        zmod_prod_eq_of_complex_lem, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2
      ring
    exact aux_sym_8200.tprod_eq.symm

private theorem zmod_complex_of_norm_lem {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert (((complex_sum_lem_22 hT κ).add (zmod_complex_eq_zero_of_norm_lem hT)).mul_left (N₀ : ℂ)).add
      ((zmod_complex_eq_zero_of_norm_lem hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← complex_exp_eq_of_norm_lem hw, ← complex_exp_eq_of_norm_lem hw',
    ← Complex.exp_add, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem zmod_complex_of_norm_lem_2 {T : ℂ} (hT : ‖T‖ < 1) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if (x.1 : ZMod p) + 1 = 0 then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_step_35560⟩ := zmod_complex_eq_zero_of_norm_lem_2 (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (S + ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.add (zmod_complex_eq_zero_of_norm_lem hT)).mul_left (N₀ : ℂ)).add
      ((zmod_complex_eq_zero_of_norm_lem hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← h_step_35560, ← complex_exp_eq_of_norm_lem hw', ← Complex.exp_add,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem det_eq_zero_of_zmod_lem_2 (a : ℤ) (b : ZMod p) : (zmodDef_243 a b 0).det = 0 := by
  simp [zmodDef_243, Matrix.det_fin_two]

private theorem det_eq_zero_of_zmod_lem_3 (b : ZMod p) (d : ℤ) : (zmodDef_243 0 b d).det = 0 := by
  simp [zmodDef_243, Matrix.det_fin_two]

private theorem zmod_eq_lem_195 (a : ℤ) (b : ZMod p) (d : ℤ) (ψ : matrixZmodDef_42 p) :
    matrixTraceZmodDef_2 (zmodDef_243 a b d) ψ = (a : ZMod p) * ψ 1 1 - b * ψ 1 0 + (d : ZMod p) * ψ 0 0 := by
  simp [matrixTraceZmodDef_2, zmodDef_243, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ring

private theorem zmod_iff_lem_6 (a : ℤ) (b : ZMod p) (d : ℤ) :
    zmodDef_243 a b d = 0 ↔ (a : ZMod p) = 0 ∧ b = 0 ∧ (d : ZMod p) = 0 := by
  rw [← Matrix.ext_iff]
  simp [zmodDef_243, Fin.forall_fin_two, and_assoc]

private theorem aux_sym_213 (h0 : ∀ X : matrixZmodDef_42 p, X.det = 0 → X ≠ 0 →
      c ψ 0 X = if matrixTraceZmodDef_2 X ψ = 0 then N₀ else 0)
    {X : matrixZmodDef_42 p} (hX : X.det = 0) {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : matrixTraceZmodDef_2 X ψ = 0 ↔ P) (hQ : X = 0 ↔ Q) :
    (c ψ 0 X : ℂ) = N₀ * ((if P then 1 else 0) + (if Q then 1 else 0)) +
      (c ψ 0 0 - 2 * N₀ : ℤ) * (if Q then 1 else 0) := by
  by_cases hq : Q
  · obtain rfl := hQ.2 hq
    have hp : P := hP.1 (by simp [matrixTraceZmodDef_2])
    simp only [hp, hq, ↓reduceIte]
    push_cast
    ring
  · rw [h0 X hX (mt hQ.1 hq)]
    by_cases hp : P <;> simp [hp, hq, hP]

omit [Fact p.Prime] in
private theorem eq_of_complex_lem_1103 {z T E₁ E₂ : ℂ} {N : ℕ} (hz : z ^ N = 1) :
    (E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p)) = (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N := by
  rw [show (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N =
      z ^ N * ((E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p))) by ring, hz, one_mul]

theorem AuxNs5506.complex_exp_lem_7 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (k : Fin 2) (τ : ℍ) :
    Complex.exp (24 * zmodComplexLogDef_2 k c ψ τ) * qParam p τ ^ (N₀ * (auxDef_4245 ψ + p)) =
      (complexDef_332 k ψ τ * ModularForm.discriminant τ) ^ N₀ *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c ψ 0 0 - 2 * N₀) := by
  have hdvd : p ∣ N₀ := H.aux_le_lem_375.1
  obtain ⟨-, -, aux_sym_3246⟩ := H
  obtain ⟨-, -, -, -, -, h0, -⟩ := aux_sym_3246 ψ hψ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [prod_eq_lem_63, aux_sym_7497 (p := p)]
  rw [(div_eq_iff (pow_ne_zero p (qParam_ne_zero _))).2 (hΔ.trans (mul_comm _ _))]
  have aux_sym_6395 : ψ 0 0 * ψ 1 1 - ψ 0 1 * ψ 1 0 = t := by rw [← hψ, Matrix.det_fin_two]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have ha : ∀ x : ℕ × ZMod p, (((x.1 + 1 : ℕ) : ℤ) : ZMod p) = (x.1 : ZMod p) + 1 := fun x => by
    rw [Int.cast_natCast, Nat.cast_succ]
  unfold zmodComplexLogDef_2 complexDef_332 auxDef_4245
  by_cases h_step_42554 : ψ 1 0 = 0
  · have h_step_44196 : ψ 0 0 ≠ 0 := fun h => ht (by rw [← aux_sym_6395, h, h_step_42554]; ring)
    have h_step_11541 : ψ 1 1 ≠ 0 := fun h => ht (by rw [← aux_sym_6395, h, h_step_42554]; ring)
    have aux_sym_6739 : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
    simp only [h_step_42554, ↓reduceIte]
    rw [zmod_complex_of_norm_lem_2 hT _ (c ψ 0 0 - 2 * N₀) ?_, prod_of_complex_lem aux_sym_6739,
      complex_eq_lem_36, hΔ, mul_right_comm]
    · congr 1
      ring
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine aux_sym_213 h0 (det_eq_zero_of_zmod_lem_2 _ _) ?_ ?_
        · rw [zmod_eq_lem_195, ha, Int.cast_zero, h_step_42554]
          simp [h_step_11541]
        · rw [zmod_iff_lem_6, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine aux_sym_213 h0 (det_eq_zero_of_zmod_lem_3 _ _) ?_ ?_
        · rw [zmod_eq_lem_195, Int.cast_neg, ha, Int.cast_zero, h_step_42554, zero_mul, mul_zero, sub_zero,
            zero_add, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_left h_step_44196]
        · rw [zmod_iff_lem_6, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩
  · have hz : ∀ κ : ZMod p, ZMod.stdAddChar κ ^ N₀ = 1 := fun κ => by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff N₀ p).mpr hdvd,
        zero_mul, AddChar.map_zero_eq_one]
    simp only [h_step_42554, ↓reduceIte]
    have aux_sym_6739 : 0 < (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) /
        p).im := by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.2 hp0
    rw [zmod_complex_of_norm_lem hT (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0) _
      (c ψ 0 0 - 2 * N₀) ?_, prod_of_complex_lem aux_sym_6739, zmod_complex_eq_lem_3, hΔ, mul_right_comm,
      eq_of_complex_lem_1103 (hz _)]
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine aux_sym_213 h0 (det_eq_zero_of_zmod_lem_2 _ _) ?_ ?_
        · rw [zmod_eq_lem_195, ha, Int.cast_zero, mul_div_assoc', eq_div_iff h_step_42554]
          constructor <;> intro h <;> linear_combination -h
        · rw [zmod_iff_lem_6, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine aux_sym_213 h0 (det_eq_zero_of_zmod_lem_3 _ _) ?_ ?_
        · rw [zmod_eq_lem_195, Int.cast_neg, ha, Int.cast_zero, mul_div_assoc', eq_div_iff h_step_42554]
          constructor <;> intro h <;> linear_combination -h
        · rw [zmod_iff_lem_6, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩

end AuxNs3019
