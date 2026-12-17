module
public import Proofs.Topology.RingHomSubmonoidComplex
public import Proofs.Integration.IntegralMatrixDetLe4

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private lemma zmod_eq_lem_40 (b : ZMod p) :
    (aux_sym_540 p).subtype (subringZmodPrimeDef p ^ b.val) = ZMod.stdAddChar b := by
  rw [map_pow]
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ b.val = _
  rw [← AddChar.map_nsmul_eq_pow]
  simp

private lemma eq_of_ring_hom_zmod_lem_5 (σ : aux_sym_540 p ≃+* aux_sym_540 p) {s : ZMod p}
    (hσ : σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val) (b : ZMod p) :
    σ.toRingHom (subringZmodPrimeDef p ^ b.val) = subringZmodPrimeDef p ^ (s * b).val := by
  apply (aux_sym_540 p).subtype_injective
  change (aux_sym_540 p).subtype (σ (subringZmodPrimeDef p ^ b.val)) = _
  rw [map_pow σ, hσ, map_pow, zmod_eq_lem_40, zmod_eq_lem_40,
    ← AddChar.map_nsmul_eq_pow]
  simp [mul_comm]

private noncomputable def zmodFinsuppDef (x : ℕ × ZMod p × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (x.1 + 1) + Finsupp.single 1 (x.2.2 + 1)

omit [Fact p.Prime] in
private lemma eq_of_zmod_lem_342 {M : Type*} [CommMonoid M] (y : Fin 2 → M)
    (x : ℕ × ZMod p × ℕ) :
    aux_sym_8700 y (zmodFinsuppDef x) = y 0 ^ (x.1 + 1) * y 1 ^ (x.2.2 + 1) := by
  simp [aux_sym_8700, zmodFinsuppDef]

omit [Fact p.Prime] in
private lemma ne_zero_of_zmod_lem_19 (x : ℕ × ZMod p × ℕ) : zmodFinsuppDef x ≠ 0 := fun h => by
  simpa [zmodFinsuppDef] using DFunLike.congr_fun h 0

private noncomputable def zmodDef_127 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (x : ℕ × ZMod p × ℕ) :
    MvPowerSeries (Fin 2) (aux_sym_540 p) :=
  auxDef_7291 (subringZmodPrimeDef p ^ x.2.1.val) (zmodFinsuppDef x)
    (24 * auxDef_3239 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)))

private lemma aux_eq_lem_15956 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) :
    ∃ P, AuxNs2615 (zmodDef_127 c ψ) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  refine aux_eq_lem_16046 ne_zero_of_zmod_lem_19 (fun e => ?_)
    fun x e h => aux_mem_lem_980 _ _ h
  refine ((Set.finite_Iic (e 0)).prod
    ((Set.toFinite (Set.univ : Set (ZMod p))).prod (Set.finite_Iic (e 1)))).subset fun x hx => ?_
  have h₀ : zmodFinsuppDef x 0 ≤ e 0 := hx 0
  have h₁ : zmodFinsuppDef x 1 ≤ e 1 := hx 1
  simp [zmodFinsuppDef] at h₀ h₁
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, true_and]
  omega

private lemma aux_lem_27133 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (aux_sym_8700 fun _ : Fin 2 => ρ) := by
  have hg := summable_geometric_of_lt_one h0 h1
  refine (finTwoArrowEquiv' ℕ).symm.summable_iff.1 ?_
  convert hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity) using 2 with x
  simp [aux_sym_8700]

private lemma complex_exp_of_norm_lem_3 {ι : Type*} {y : ι → ℂ} {n : ι → ℤ} {r : ι → ℝ}
    (hy : ∀ i, ‖y i‖ ≤ r i) (hr : ∀ i, r i ≤ 1 / 2) (hs : Summable fun i => |(n i : ℝ)| * r i) :
    HasProd (fun i => (1 - y i) ^ n i) (Complex.exp (∑' i, n i * Complex.log (1 - y i))) := by
  have h : Summable fun i => (n i : ℂ) * Complex.log (1 - y i) := by
    refine Summable.of_norm_bounded (hs.mul_left (3 / 2)) fun i => ?_
    have := Complex.norm_log_one_add_half_le_self (z := -y i) (by simpa using (hy i).trans (hr i))
    rw [norm_neg, ← sub_eq_add_neg] at this
    rw [norm_mul, Complex.norm_intCast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hy i]) (abs_nonneg _)
  convert h.hasSum.cexp using 2 with i
  have h1 : 1 - y i ≠ 0 := fun h0 => by
    have := (hy i).trans (hr i)
    rw [← sub_eq_zero.1 h0, norm_one] at this
    norm_num at this
  rw [Function.comp_apply, Complex.exp_int_mul, Complex.exp_log h1]

private lemma AuxNs5506.zmod_le_lem_3 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ Summable fun x : ℕ × ZMod p × ℕ =>
      |((24 * auxDef_3239 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| *
        aux_sym_8700 (fun _ => R) (zmodFinsuppDef x) := by
  obtain ⟨C, K, hC⟩ := H.exp_le_lem_49
  have hK : exp (-|K|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg K))
  refine ⟨exp (-|K|) / 2, by positivity, by linarith, ?_⟩
  have hg := summable_geometric_two
  have h₁ : Summable fun x : ZMod p × ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ x.2 :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) .of_finite hg
      (fun _ => zero_le_one) fun _ => by positivity
  have h₂ := Summable.mul_of_nonneg hg h₁ (fun _ => by positivity) fun _ => by positivity
  refine (h₂.mul_left (24 * |C|)).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (aux_le_lem_7381 (by positivity) _)) ?_
  rintro ⟨a, b, d⟩
  have h₃ := hC ψ hψ (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
    (zmodDef_243 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
  have h₄ : √((-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ≤
      ((a + 1 + (d + 1) : ℕ) : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    nlinarith [a.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  have h₅ := h₃.trans (mul_le_mul (le_abs_self C) (exp_le_exp.2
    (mul_le_mul (le_abs_self K) h₄ (sqrt_nonneg _) (abs_nonneg K))) (exp_pos _).le (abs_nonneg C))
  rw [eq_of_zmod_lem_342, ← pow_add, Int.cast_mul, abs_mul, auxDef_3239]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _))
    (by positivity)).trans ?_
  have h₆ : exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) * exp (-|K|) ^ (a + 1 + (d + 1)) = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    ring
  have h₇ : (0 : ℝ) ≤ |C| * ((1 / 2) ^ a * (1 / 2) ^ d) := by positivity
  calc _ = 24 * |C| * (exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) *
        exp (-|K|) ^ (a + 1 + (d + 1))) * (1 / 2) ^ (a + 1 + (d + 1)) := by
        rw [div_eq_mul_one_div, mul_pow]
        norm_num
        ring
    _ = 6 * (|C| * ((1 / 2) ^ a * (1 / 2) ^ d)) := by rw [h₆]; ring
    _ ≤ _ := by nlinarith

theorem AuxNs5506.ring_hom_zmod_ne_zero_lem_2 (H : AuxNs5506 t N₀ m₀ c F) :
    ∃ P : matrixZmodDef_42 p → MvPowerSeries (Fin 2) (aux_sym_540 p),
      (∀ ψ : matrixZmodDef_42 p, ψ.det = t → MvPowerSeries.constantCoeff (P ψ) = 1 ∧
        ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
          HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e (P ψ) : aux_sym_540 p) : ℂ) *
            qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) (Complex.exp (24 * zmodComplexLogDef c ψ τ₁ τ₂))) ∧
      ∀ (σ : aux_sym_540 p ≃+* aux_sym_540 p) (s : ZMod p), s ≠ 0 →
        σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val → ∀ ψ : matrixZmodDef_42 p, ψ.det = t →
          MvPowerSeries.map σ.toRingHom (P ψ) = P (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  choose P hP hP1 using aux_eq_lem_15956 c
  refine ⟨P, fun ψ hψ => ⟨hP1 ψ, ?_⟩, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨R, h_step_12408, hR, hsum⟩ := H.zmod_le_lem_3 hψ
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨-(p * log (1 / 2 * R)) / (2 * π), fun τ₁ τ₂ h₁ h₂ => ?_⟩
    have hq : ∀ τ : ℍ, -(p * log (1 / 2 * R)) / (2 * π) < τ.im → ‖qParam p τ‖ ≤ 1 / 2 * R := by
      intro τ hτ
      refine ((norm_qParam_lt_iff hp _ _).2 hτ).le.trans_eq ?_
      rw [← exp_log (x := 1 / 2 * R) (by positivity), log_exp]
      congr 1
      field_simp
    have hx : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ 1 / 2 * R :=
      Fin.forall_fin_two.2 ⟨hq τ₁ h₁, hq τ₂ h₂⟩
    have hxR : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ R := fun j => (hx j).trans (by linarith)
    have ha : ∀ b : ZMod p, ‖(aux_sym_540 p).subtype (subringZmodPrimeDef p ^ b.val)‖ ≤ 1 := fun b => by
      rw [zmod_eq_lem_40, AddChar.norm_apply]
    have hV := complex_exp_of_norm_lem_3 (y := fun x : ℕ × ZMod p × ℕ =>
        (aux_sym_540 p).subtype (subringZmodPrimeDef p ^ x.2.1.val) *
          aux_sym_8700 ![qParam p τ₁, qParam p τ₂] (zmodFinsuppDef x)) (fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (norm_le_of_complex_lem_92 hxR _))
      (fun x => (aux_le_lem_1361 h_step_12408.le (by linarith) (ne_zero_of_zmod_lem_19 x)).trans hR) hsum
    have h := (hP ψ).aux_sym_132 h_step_12408 (by norm_num) (by norm_num)
      (aux_lem_27133 (by norm_num) (by norm_num)) hx
      (fun x => div_nonneg (mul_nonneg (abs_nonneg _) (aux_le_lem_7381 h_step_12408.le _))
        (by linarith)) (hsum.div_const (1 - R))
      (fun x => exp_of_norm_lem h_step_12408.le (by linarith) hxR (ha _) (ne_zero_of_zmod_lem_19 x) _) hV
    convert h using 2 with e
    · simp [aux_sym_8700, mul_assoc]
    · rw [zmodComplexLogDef, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [zmod_eq_lem_40, eq_of_zmod_lem_342]
      simp [mul_assoc]
  · let u : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ :=
      (Equiv.refl ℕ).prodCongr ((Equiv.mulLeft₀ s hs).prodCongr (Equiv.refl ℕ))
    refine ((hP ψ).map σ.toRingHom).aux_lem_392 ?_
    convert (hP _).aux_lem_610 u using 2 with x
    obtain ⟨a, b, d⟩ := x
    let g : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s],
      by simp [hs, ← Matrix.one_fin_two], by simp [hs, ← Matrix.one_fin_two]⟩
    have hc := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2 g (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
      (zmodDef_243 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
    have hm : (!![1, 0; 0, s⁻¹] : matrixZmodDef_42 p) * zmodDef_243 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)) *
        !![1, 0; 0, s] = zmodDef_243 (a + 1 : ℕ) (s * b) (-((d + 1 : ℕ) : ℤ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zmodDef_243, mul_comm]
      field_simp
    change c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) _ (!![1, 0; 0, s⁻¹] * _ * !![1, 0; 0, s]) = _
      at hc
    rw [hm] at hc
    rw [zmodDef_127, eq_of_ring_hom_lem_53, eq_of_ring_hom_zmod_lem_5 σ hσ, auxDef_3239, ← hc]
    rfl

private noncomputable def powerSeriesFinsuppDef (a : aux_sym_540 p) (m n : ℕ) :
    PowerSeries (aux_sym_540 p) :=
  auxDef_7291 (a ^ (n + 1)) (Finsupp.single () (m * (n + 1))) 24 *
    auxDef_7291 1 (Finsupp.single () (p * (n + 1))) (-24)

private lemma aux_eq_lem_3317 (a : aux_sym_540 p) (m : ℕ) :
    ∃ P, AuxNs2615 (powerSeriesFinsuppDef a (m + 1)) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  have hp := (Fact.out : p.Prime).pos
  refine aux_eq_lem_16046 (k := fun n => Finsupp.single () (n + 1)) (fun n => by simp)
    (fun e => (Set.finite_Iic (e ())).subset fun n hn => ?_) fun n e h => mul_mem
      (aux_mem_lem_980 _ _ fun h' => h ?_) (aux_mem_lem_980 _ _ fun h' => h ?_)
  · have : n + 1 ≤ e () := by simpa using hn ()
    exact Nat.le_of_succ_le this
  · exact le_trans (Finsupp.single_mono (Nat.le_mul_of_pos_left _ m.succ_pos)) h'
  · exact le_trans (Finsupp.single_mono (Nat.le_mul_of_pos_left _ hp)) h'

private lemma power_series_complex_of_norm_lem_2 {a : aux_sym_540 p} (ha : ‖(a : ℂ)‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    {P : PowerSeries (aux_sym_540 p)} (hP : AuxNs2615 (powerSeriesFinsuppDef a m) P) {T V : ℂ}
    (hT : ‖T‖ < 1)
    (hV : HasProd (fun n => (1 - (a * T ^ m) ^ (n + 1)) ^ 24 / (1 - (T ^ p) ^ (n + 1)) ^ 24) V) :
    HasSum (fun n => ((PowerSeries.coeff n P : aux_sym_540 p) : ℂ) * T ^ n) V := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (‖T‖ + 1) / 2 := ⟨_, rfl⟩
  have aux_sym_4786 := norm_nonneg T
  have h_step_12408 : 0 < R := by linarith
  have hR1 : R < 1 := by linarith
  have hTR : ‖T‖ ≤ R * R := by nlinarith [sq_nonneg (‖T‖ - 1)]
  have hxR : ∀ _ : Unit, ‖T‖ ≤ R := fun _ => by linarith
  have hg := summable_geometric_of_lt_one h_step_12408.le hR1
  have hmono : ∀ {M : Type} [CommMonoid M] (y : M) (n : ℕ),
      aux_sym_8700 (fun _ : Unit => y) (Finsupp.single () n) = y ^ n := fun y n => by simp [aux_sym_8700]
  have hs : ∀ l : ℕ, 0 < l → Summable fun n : ℕ => 24 * R ^ (l * (n + 1)) / (1 - R) := fun l hl =>
    ((hg.comp_injective (i := fun n => l * (n + 1)) fun i j h => by
      simpa [hl.ne'] using h).mul_left 24).div_const _
  have h := hP.aux_sym_132 (φ := (aux_sym_540 p).subtype) (x := fun _ => T) h_step_12408 h_step_12408.le hR1.le
    ((Finsupp.uniqueEquiv (M := ℕ) ()).symm.summable_iff.1 (by
      convert hg using 2 with n
      exact hmono R n)) (fun _ => hTR)
    (m := fun n => 24 * R ^ (m * (n + 1)) / (1 - R) + 24 * R ^ (p * (n + 1)) / (1 - R))
    (fun n => by have := sub_pos.2 hR1; positivity) ((hs m hm).add (hs p hp)) (fun n => by
      have h := (exp_of_norm_lem (φ := (aux_sym_540 p).subtype) h_step_12408.le hR1 hxR
        (a := a ^ (n + 1)) (k := Finsupp.single () (m * (n + 1)))
        (by simpa using pow_le_one₀ (norm_nonneg _) ha) 
        (Finsupp.single_ne_zero.2 (by positivity)) 24).mul h_step_12408.le hxR
        (exp_of_norm_lem h_step_12408.le hR1 hxR (a := 1) (k := Finsupp.single () (p * (n + 1)))
          (by simp) (Finsupp.single_ne_zero.2 (by positivity)) (-24))
      rw [← exp_add] at h
      simp only [hmono] at h
      convert h using 1
      · rfl
      · rw [mul_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
        simp [zpow_ofNat]
      · norm_num) hV
  convert (Finsupp.uniqueEquiv (M := ℕ) ()).symm.hasSum_iff.2 h using 2 with n
  exact congrArg₂ (· * ·) rfl (hmono T n).symm

private lemma aux_lem_10558 (z : ℍ) :
    HasProd (fun n => (1 - qParam 1 z ^ (n + 1)) ^ 24)
      (ModularForm.discriminant z / qParam 1 z) := by
  have h := (ModularForm.multipliable_one_sub_pow (norm_qParam_lt_one one_pos z.im_pos)).hasProd.pow
    24
  rw [ModularForm.discriminant_eq_q_prod, mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  exact h.multipliable.hasProd

private noncomputable def auxDef_11426 (k : Fin 2) (ψ : matrixZmodDef_42 p) : aux_sym_540 p :=
  subringZmodPrimeDef p ^ (if ψ 1 0 = 0 then 0 else if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val

private lemma aux_eq_lem_1089 (k : Fin 2) (ψ : matrixZmodDef_42 p) (τ : ℍ) :
    ∃ z : ℍ, complexDef_332 k ψ τ = ModularForm.discriminant z ∧
      qParam 1 z = auxDef_11426 k ψ * qParam p τ ^ auxDef_4245 ψ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [complexDef_332, auxDef_11426, auxDef_4245]
  by_cases h : ψ 1 0 = 0
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp τ.im_pos)]
    simp only [qParam, ZMod.val_zero, pow_zero, OneMemClass.coe_one, one_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · simp only [h, ↓reduceIte]
    generalize (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0) = b
    refine ⟨_, rfl, ?_⟩
    have hb : ((subringZmodPrimeDef p ^ b.val : aux_sym_540 p) : ℂ) =
        Complex.exp (2 * π * Complex.I * (b.val : ℤ) / p) := by
      rw [← ZMod.stdAddChar_coe, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact zmod_eq_lem_40 b
    rw [ofComplex_apply_of_im_pos (by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.im_pos hp), hb]
    simp only [qParam, pow_one, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

theorem power_series_det_ne_zero_lem :
    ∃ V : matrixZmodDef_42 p → Fin 2 → PowerSeries (aux_sym_540 p),
      (∀ ψ : matrixZmodDef_42 p, ψ.det ≠ 0 → ∀ k, IsUnit (PowerSeries.constantCoeff (V ψ k)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V ψ k) : aux_sym_540 p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - auxDef_4245 ψ) * complexDef_332 k ψ τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : aux_sym_540 p ≃+* aux_sym_540 p) (s : ZMod p), s ≠ 0 →
        σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val → ∀ (ψ : matrixZmodDef_42 p), ψ.det ≠ 0 → ∀ k,
          PowerSeries.map σ.toRingHom (V ψ k) = V (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) k := by
  choose W hW aux_sym_6200 using aux_eq_lem_3317 (p := p)
  have hp := (Fact.out : p.Prime).pos
  have h_step_26621 : ∀ ψ : matrixZmodDef_42 p, auxDef_4245 ψ - 1 + 1 = auxDef_4245 ψ := fun ψ => by
    refine Nat.sub_add_cancel ?_
    rw [auxDef_4245]
    split_ifs
    exacts [Nat.one_le_pow _ _ hp, le_rfl]
  refine ⟨fun ψ k => PowerSeries.C (auxDef_11426 k ψ) * W (auxDef_11426 k ψ) (auxDef_4245 ψ - 1),
    fun ψ _ k => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ ψ _ k => ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C]
    refine IsUnit.mul (IsUnit.pow _ (IsUnit.of_pow_eq_one (n := p) ?_ hp.ne')) ?_
    · apply Subtype.ext
      change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    · exact (aux_sym_6200 _ _).symm ▸ isUnit_one
  · obtain ⟨z, hz, hq⟩ := aux_eq_lem_1089 k ψ τ
    have hq' : qParam 1 (τ : ℂ) = qParam p τ ^ p := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have ha : ‖((auxDef_11426 k ψ : aux_sym_540 p) : ℂ)‖ = 1 :=
      (congrArg norm (zmod_eq_lem_40 _)).trans (AddChar.norm_apply _ _)
    have hΔ := ModularForm.discriminant_ne_zero τ
    have hV := (aux_lem_10558 z).div₀ (aux_lem_10558 τ)
      (div_ne_zero hΔ (qParam_ne_zero _))
    rw [hq, hq', ← hz] at hV
    have hP := hW (auxDef_11426 k ψ) (auxDef_4245 ψ - 1)
    rw [h_step_26621] at hP
    have h := (power_series_complex_of_norm_lem_2 ha.le (h_step_26621 ψ ▸ Nat.succ_pos _) hP
      (norm_qParam_lt_one (by exact_mod_cast hp) τ.im_pos) hV).mul_left (auxDef_11426 k ψ : ℂ)
    convert h using 1
    · funext n
      simp [mul_assoc]
    · have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
      have ha0 : ((auxDef_11426 k ψ : aux_sym_540 p) : ℂ) ≠ 0 := by
        rw [← norm_ne_zero_iff, ha]
        exact one_ne_zero
      rw [zpow_sub₀ hT, zpow_natCast, zpow_natCast]
      field_simp
  · obtain ⟨ψ', hψ'⟩ : ∃ ψ' : matrixZmodDef_42 p, ψ' = !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] := ⟨_, rfl⟩
    have h_step_29725 : ψ' = !![ψ 0 0, ψ 0 1 * s; s⁻¹ * ψ 1 0, s⁻¹ * ψ 1 1 * s] := by
      rw [hψ', Matrix.eta_fin_two ψ]
      simp
    have h_step_44196 : ψ' 0 0 = ψ 0 0 := by simp [h_step_29725]
    have h_step_42554 : ψ' 1 0 = s⁻¹ * ψ 1 0 := by simp [h_step_29725]
    have h_step_11541 : ψ' 1 1 = ψ 1 1 := by simp [h_step_29725, mul_right_comm, hs]
    have ho : auxDef_4245 ψ' = auxDef_4245 ψ := by simp [auxDef_4245, h_step_42554, hs]
    have hr : σ.toRingHom (auxDef_11426 k ψ) = auxDef_11426 k ψ' := by
      rw [auxDef_11426, auxDef_11426, eq_of_ring_hom_zmod_lem_5 σ hσ, h_step_44196, h_step_42554, h_step_11541]
      congr 2
      by_cases h : ψ 1 0 = 0
      · simp [h]
      · simp only [h, hs, mul_eq_zero, inv_eq_zero, or_self, ↓reduceIte]
        split_ifs <;> field_simp
    rw [← hψ']
    simp only
    rw [map_mul, PowerSeries.map_C, hr, ho]
    congr 1
    refine ((hW _ _).map σ.toRingHom).aux_lem_392 ?_
    convert hW (auxDef_11426 k ψ') (auxDef_4245 ψ - 1) using 2 with n
    rw [powerSeriesFinsuppDef, powerSeriesFinsuppDef, map_mul, eq_of_ring_hom_lem_53, eq_of_ring_hom_lem_53, map_pow, hr, map_one]

end AuxNs3019
