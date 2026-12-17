module
public import Proofs.Matrix.MatrixDetZmodNeZero2
public import Proofs.Matrix.MatrixDetFinrank10
import all Proofs.Polynomial.PolyMatrixDetLe10
import all Proofs.Matrix.MatrixDetSubgroupEq
import all Proofs.Matrix.MatrixDetZmodEqZero4
import all Proofs.Matrix.MatrixDetZmodEq16

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p} {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p} {R : AuxStruct7 p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → AuxStruct7 p}

def aux_decl_482 (V : ι → AuxStruct7 p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).AuxStruct101 t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def auxDef_5687 (V : ι → AuxStruct7 p) (c : auxDef_10244 p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (auxDef_3239 c (V ψ) a b d).toNat
noncomputable def matrixSumDef_11 (c : auxDef_10244 p) (V : ι → AuxStruct7 p) (Y : aux_sym_10380) : ℤ := ∑ ψ, auxDef_5051 c (V ψ) Y.adjugate
noncomputable def complexDef_135 (c : auxDef_10244 p) (N₀ : ℕ) (ψ : AuxStruct7 p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * aux_sym_2745 0 c ψ none) * complexDef_146 1 c ψ N₀ τ
def zmodDef_271 (t : ℕ × ℕ) (c : auxDef_10244 p) (N₀ : ℕ) : Prop := ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ (g : SL(2, ℤ)) τ,
  complexDef_135 c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = complexDef_135 c N₀ ψ τ

theorem prod_eq_of_complex_lem_16 (O : aux_decl_482 V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, AuxNs627 p (complexDef_135 c N₀ (V ψ)) (L₁ ψ)) (hU : zmodDef_271 t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, complexDef_135 c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (AuxNs627.aux_decl_100 fun ψ _ => hu₁ ψ).eq_of_complex_lem_595 (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, AuxStruct7.aux_eq_lem_178]
  exact (hU _ (O.1 ψ) g τ).symm

theorem det_le_lem_15 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {X : aux_sym_10380} (hX : 0 < X.det) :
    0 ≤ auxDef_5051 c ψ X ∧ auxDef_5051 c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (aux_sym_27 p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.aux_le_lem_10244 hψ (k := k) (by omega) (aux_sym_27 p X)
  rw [auxDef_5051, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem sum_eq_of_zmod_lem_3 (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (auxDef_5687 V c a b d : ℤ) = 24 *
      ∑ ψ, auxDef_3239 c (V ψ) a b d := by
  rw [auxDef_5687, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (ne_zero_of_zmod_lem_22 H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem eq_zero_of_zmod_lem_2 (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ auxDef_5687 V c a b d ∧ (m₀ < a * d → auxDef_5687 V c a b d = 0) ∧
      (¬ p ∣ a → auxDef_5687 V c a b d = auxDef_5687 V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [sum_eq_of_zmod_lem_3 H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [auxDef_3239, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : zmodDef_243 (p := p) a 0 d * u.1 = zmodDef_243 a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, zmodDef_243, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [auxDef_3239, auxDef_3239, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (zmodDef_243 a 0 d), ← hu]
    simp

private theorem zmod_eq_zero_lem_5 (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * matrixSumDef_11 c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else auxDef_5687 V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have h_step_44196 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have aux_sym_3145 : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have h_step_11541 : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at h_step_44196; omega
      have h_step_42554 : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have aux_sym_6395 : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, h_step_42554, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [h_step_44196]; linear_combination -aux_sym_3145 + (p * k * g 0 1) * aux_sym_6395⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [h_step_44196]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' aux_sym_6395 with h | h <;> simp only [h] at h_step_44196 h_step_11541 <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [matrixSumDef_11, auxDef_5051, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (auxDef_5687 _ _ _ _ _), sum_eq_of_zmod_lem_3 H O hd ha]
    congr 4
    funext ψ
    rw [auxDef_3239]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [zmodDef_243]

theorem finset_sum_lem_7 (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) :
    ∑ ψ, finsetSumDef_80 c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then auxDef_5687 V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, auxDef_5687 V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then auxDef_5687 V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((eq_zero_of_zmod_lem_2 H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [finsetSumDef_80, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : zmodDef_243 (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zmodDef_243]
  simp only [sum_eq_of_zmod_lem_3 H O hk' hk', Finset.mul_sum, auxDef_3239, h0, sq]

theorem zmod_finset_of_complex_lem (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ auxDef_3239 c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then auxDef_5687 V c a 0 a else 0 := by
  rw [finset_prod_mem_of_complex_lem_2, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then auxDef_5687 V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ auxDef_5687 V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have aux_sym_6653 : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((zmod_finset_mem_of_complex_lem ha0 d (auxDef_5687 V c a · d)
      (fun b => (eq_zero_of_zmod_lem_2 H O ha0 aux_sym_6653 b).1)
      (fun h b => (eq_zero_of_zmod_lem_2 H O ha0 aux_sym_6653 b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [auxDef_5687, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (ne_zero_of_zmod_lem_22 H (O.1 ψ) ha0 aux_sym_6653 b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [zmod_eq_zero_lem_5 H O aux_sym_6653 (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [zmod_eq_zero_lem_5 H O ha hb, (eq_zero_of_zmod_lem_2 H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem aux_le_lem_5940 (H : AuxNs5506 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ (m : ℤ) (X : matrixZmodDef_42 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.exp_le_lem_49
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem complex_exp_lt_lem (H : AuxNs5506 t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t →
      AuxNs627 p (fun τ => Complex.exp (zmodComplexLogDef c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := aux_le_lem_5940 H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := norm_exp_lt_of_complex_lem_2 (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, h_step_33655, hY⟩ := complex_norm_le_lem_79 (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖zmodComplexDef_2 x z σ‖ ≤ 1 / 2 ∧ ‖zmodComplexLogDef_4 (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine norm_le_of_zmod_complex_lem_4 hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := zmod_lem_92 (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have aux_sym_8976 : DifferentiableOn ℂ (fun z => ∑' x, zmodComplexLogDef_4 (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (complex_deriv_of_zmod_lem x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, zmodComplexLogDef_4 (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - zmodComplexDef_2 x τ σ) atImInfty (𝓝 1) := by
      simpa [zmodComplexDef_2] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [zmodComplexLogDef_4] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (aux_sym_8976.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, zmodComplexLogDef c ψ τ σ = _ from fun τ => sum_eq_lem_49 (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem aux_lem_26293 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.AuxStruct101 t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem prod_lem_53 (aux_sym_5952 : complexDef_569) (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) {L₀ L₁ : ι → ℂ} (h_step_22970 : ∀ ψ, AuxNs627 p (complexDef_146 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, AuxNs627 p (complexDef_135 c N₀ (V ψ)) (L₁ ψ)) (hU : zmodDef_271 t c N₀)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
          (aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, h_step_1081⟩ := complex_exp_lt_lem H
  obtain ⟨Y₂, h_step_2773⟩ := complex_lt_lem_27 (p := p) aux_sym_5952
  choose! u hu using h_step_2773
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_step_36334 : 1 / 3 < σ.im := by linarith
  have h_step_49230 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then auxDef_5687 V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ finsetDef_423 k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [finsetDef_423, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(complex_eq_lem_29 _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(complex_eq_lem_29 _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (AuxNs627.aux_decl_100 (s := Finset.univ) fun ψ hψ =>
    (((((aux_lem_33188 (-zmodFinsetSumDef 0 c (V ψ) m₀)).mul (AuxNs627.const (zpow_ne_zero
      (-zmodFinsetSumDef 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (h_step_1081 σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (h_step_22970 ψ)).mul (AuxNs627.const ((hu₁ ψ).ne_zero σ h_step_36334))).mul
    ((AuxNs627.aux_decl_100 (s := Finset.Icc 1 m₀) fun k hk => AuxNs627.aux_decl_100 (s := finsetDef_423 k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_step_49230).1.pow E))
  obtain ⟨g, h_step_45057, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ AuxNs627 p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
    (aux_sym_10519 τ - aux_sym_10519 (ρ x)) ^ e x with hM
  have h_step_33150 : MDiff M := prod_mem_of_complex_finset_lem_6 fun _ _ => prod_mem_of_complex_finset_lem_6 fun _ _ =>
    (aux_lem_14968.sub mdifferentiable_const).pow _
  have h_step_29834 : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    prod_mem_of_complex_finset_lem_6 fun ψ hψ => (aux_lem_26293 h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → aux_sym_10519 τ ≠ aux_sym_10519 σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, zmodComplexFinsetDef_3 c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ finsetDef_423 k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (aux_sym_10519 τ - aux_sym_10519 σ)) ^ E := by
      rw [← (hu σ h_step_49230).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (zmod_finset_of_complex_lem H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (aux_sym_10519 τ - aux_sym_10519 σ) ^ finsetSumDef_80 c (V ψ) m₀ = (aux_sym_10519 τ - aux_sym_10519 σ) ^ E := by
      rw [sum_prod_eq_of_finset_lem_24 _ _ hj', finset_sum_lem_7 H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [h_step_45057]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, complexDef_141, complexExpDef_6,
      complexDef_135]
    ring
  have aux_sym_7333 : ∀ᶠ τ in atImInfty, M τ * (aux_sym_10519 τ - aux_sym_10519 σ) ≠ 0 := by
    filter_upwards [eventually_ne_lem_2 (aux_sym_10519 σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (finsetDef_423 k)).2 fun x _ =>
        eventually_ne_lem_2 (aux_sym_10519 (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have h_step_54951 := fun τ => hg.eq_of_complex_lem_595 (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (aux_sym_10519 τ - aux_sym_10519 σ)) (M := fun τ => M τ * (aux_sym_10519 τ - aux_sym_10519 σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, aux_eq_lem_5892])
    (h_step_33150.mul (aux_lem_14968.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using aux_sym_7333.exists) fun τ hτ => ?_
  · refine eq_of_complex_eventually_lem h_step_29834 (mdifferentiable_const.mul h_step_33150) ?_
    filter_upwards [eventually_ne_lem_2 (aux_sym_10519 σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, h_step_54951 τ h₂, ← prod_eq_of_complex_lem_16 O hu₁ hU h_step_36334, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := zmod_finset_of_complex_lem H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ auxDef_3239 c (V ψ) a b d =
          qParam p σ ^ zmodFinsetSumDef 1 c (V ψ) m₀ := fun ψ => by
      simp only [zmodFinsetSumDef, ← sum_prod_eq_of_finset_lem_24 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (zmodFinsetSumDef 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [aux_eq_lem_5892, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, AuxStruct7.aux_eq_lem_115]
    exact (h.aux_sym_2144 _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : aux_sym_10519 τ = aux_sym_10519 σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem AuxNs4997.prod_eq (aux_sym_5952 : complexDef_569) (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) {L₀ L₁ : ι → ℂ} (h_step_22970 : ∀ ψ, AuxNs627 p (complexDef_146 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, AuxNs627 p (complexDef_135 c N₀ (V ψ)) (L₁ ψ)) (hU : zmodDef_271 t c N₀)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
          (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine eq_of_complex_eventually_lem (prod_mem_of_complex_finset_lem_6 fun ψ hψ =>
    (aux_lem_26293 h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (prod_mem_of_complex_finset_lem_6 fun k hk => prod_mem_of_complex_finset_lem_6 fun x hx => ?_))
    ((prod_lem_53 aux_sym_5952 H O h_step_22970 hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [finsetDef_423, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (aux_lem_14968.comp (complex_lem_308 _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem zmod_eq_of_matrix_lem (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    auxDef_5051 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = auxDef_5051 c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, AuxStruct7.aux_eq_lem_115] at h1
  have aux_sym_5060 : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold auxDef_5051
  rw [Matrix.det_mul, g.2, mul_one, aux_sym_5060]
  exact if_congr hiff rfl h1

private theorem sum_lem_172 (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, auxDef_5051 c (V ψ) (matrixDef_27 x * g.1) =
      matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrixDef_27 x := by
    simp [matrixDef_27, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold matrixSumDef_11
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, AuxStruct7.aux_eq_lem_115]
  exact (zmod_eq_of_matrix_lem H (O.1 ψ) _ g).symm

private theorem matrix_complex_eq_lem_32 (aux_sym_5952 : complexDef_569) (hS : cardDef_88) (H : AuxNs5506 t N₀ m₀ c F) (O : aux_decl_482 V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ finsetDef_423 k,
        (24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if aux_sym_10519 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = aux_sym_10519 τ₁ then auxDef_3303 τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, auxDef_5051 c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    finset_card_eq_lem_25 aux_sym_5952 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (finsetDef_423 k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrixDef_27 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, finsetDef_423, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_step_6688 : ∀ i ∈ I, aux_sym_9908 (f i) τ₁ τ₂ := fun i hi =>
    of_complex_lem_949 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9508 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_step_6688 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrixDef_27 x' * g'.1 = matrixDef_27 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9508 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).AuxStruct101 t → ∀ i ∈ I, 0 ≤ auxDef_5051 c (V ψ) (f i) := fun ψ hψ i hi =>
    (det_le_lem_15 H hψ (h_step_6688 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, auxDef_5051 c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * auxDef_5051 c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h_step_12338 : ∀ g ∈ G x, ∑ ψ,
      24 * auxDef_5051 c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * matrixSumDef_11 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← sum_lem_172 H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl h_step_12338, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem norm_le_lem_280 (H : AuxNs5506 t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.AuxStruct101 t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ AuxNs627 p (complexDef_135 c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := norm_le_lem_120 1 c N₀ ψ
  refine ⟨_, ?_, (AuxNs627.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (aux_sym_10420 0 none ![1, 0]) (det_ne_zero_of_zmod_option_lem (by simp) _).1.2 (det_ne_zero_of_zmod_option_lem (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [aux_sym_2745, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def aux_sym_1032 (ψ : AuxStruct7 p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : AuxStruct7 p := (z.1⁻¹).1 * ψ * z.2.1

theorem aux_lem_19605 (hψ : ψ.AuxStruct101 t) : aux_decl_482 (aux_sym_1032 ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [AuxStruct7.aux_eq_lem_7200 g.1, aux_sym_1032, aux_sym_1032, AuxStruct7.aux_eq_lem_7200, AuxStruct7.aux_eq_lem_7200]; exact (congrArg₂ (aux_sym_192 · · ψ) (by simp) rfl).trans (AuxStruct7.aux_eq_lem_1399 _ _ _ _ _).symm⟩⟩

theorem AuxNs4997.finset_sum_le_lem_96 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (H : AuxNs5506 t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : zmodDef_271 t c N₀) (hψ : ψ.AuxStruct101 t) (τ₁ τ₂ : ℍ) : ∃ s : Finset aux_sym_10380,
      (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂) ∧ aux_sym_61 (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat := by
  have O := aux_lem_19605 hψ
  obtain ⟨s, hs, hsum⟩ := matrix_complex_eq_lem_32 aux_lem_26786.1 aux_lem_26786.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ h_step_22970 using fun z => norm_le_lem_120 0 c N₀ (aux_sym_1032 ψ z)
  choose L₁ _ hu₁ using fun z => norm_le_lem_280 H hy (O.1 z)
  have aux_sym_8200 := sum_prod_eq_of_complex_lem_2 Finset.univ (fun z (w : ℂ) => R (aux_sym_1032 ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.complex_lt_lem_17 (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq aux_lem_26786.1 H O h_step_22970 hu₁ hU τ₁] at aux_sym_8200
  rw [complex_finset_eq_lem_6 aux_lem_26786.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (h_step_22970 z).fld_989)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).fld_989)), hsum] at aux_sym_8200
  have := le_of_finset_sum_lem_6 _ _ (fun z => (24 * ∑ X ∈ s, auxDef_5051 c (aux_sym_1032 ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.complex_sum_le_of_matrix_lem_7 aux_lem_33497 H (O.1 z) τ₁ τ₂ s hs) aux_sym_8200.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [aux_sym_1032, aux_sym_61] using this⟩

end AuxNs3512.E
