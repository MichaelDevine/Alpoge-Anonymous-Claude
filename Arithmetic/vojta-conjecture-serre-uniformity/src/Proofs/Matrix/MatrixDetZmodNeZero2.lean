module
public import Proofs.Integration.IntegralMatrixDetLe3
public import Proofs.Matrix.MatrixPrimeComplexEqZero
public import Proofs.General.AuxLemmas1051
public import Proofs.Matrix.MatrixDetSubgroupEq
public import Proofs.Matrix.MatrixDetZmodEq16
public import Proofs.Matrix.MatrixDetSubmoduleLe9
import all Proofs.Matrix.MatrixDetZmodLe2
import all Proofs.Matrix.MatrixDetZmodEq13
import all Proofs.Matrix.MatrixDetSubgroupEq

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p} {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p} {R : AuxStruct7 p → ℍ → ℍ → ℂ}

theorem det_zmod_ne_zero_lem_2 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [H.aux_sym_615, g.2]; simp

theorem AuxNs4997.aux_sym_2144 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (ψ : AuxStruct7 p) (g₁ g₂ : SL(2, ℤ)) (τ₁ τ₂ : ℍ) (hψ : ψ.AuxStruct101 t) :
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ := by
  have e : aux_sym_27 p (1 : SL(2, ℤ)).1 = 1 := by simp
  have h1 := h.aux_sym_7223 ψ g₂ 1 τ₁ τ₂ hψ
  have h2 := h.aux_sym_7223 ψ 1 g₁ τ₁ τ₂ hψ
  rw [e, one_smul] at h1 h2
  exact ⟨h1, h2.symm⟩

theorem AuxNs5506.aux_le_lem_10244 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {k : ℕ} (hk : 0 < k) (X : matrixZmodDef_42 p) :
    0 ≤ c ψ (-(k : ℤ)) X ∧ c ψ (-(k : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X k := by
  obtain ⟨-, -, -, aux_sym_8976, hcong, -, aux_sym_10215, -⟩ := H.2.2 ψ hψ
  have := aux_le_lem_7761 t.1 t.2 ψ X k
  by_cases a : k ≤ m₀ ∧ (k : ZMod p) = X.det
  · exact ⟨Int.cast_nonneg_iff (R := ℝ).1 (le_trans (by positivity) (aux_sym_10215 k X hk a.1 a.2).1), (aux_sym_10215 k X hk a.1 a.2).2⟩
  · rw [show c ψ (-(k : ℤ)) X = 0 from (not_and_or.1 a).elim (fun a => aux_sym_8976 _ _ (by omega))
      fun a => hcong _ _ (by simpa using a)]
    exact ⟨le_rfl, by push_cast; positivity⟩

theorem ne_zero_of_zmod_lem_22 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) :
    0 ≤ auxDef_3239 c ψ a x d ∧ (auxDef_3239 c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  refine ⟨(H.aux_le_lem_10244 hψ (Nat.mul_pos ha hd) _).1, fun h => ?_⟩
  have : a * d ≤ m₀ := not_lt.1 fun k => h ((H.2.2 ψ hψ).2.2.2.1 _ _ (neg_lt_neg (by exact_mod_cast k)))
  exact ⟨by nlinarith, by nlinarith⟩

theorem norm_eq_lem_53 (k : Fin 2) (ψ : matrixZmodDef_42 p) :
    ∃ ω, ‖ω‖ = 1 ∧ AuxNs627 p (fun τ => complexDef_332 k ψ τ / ModularForm.discriminant τ) ω := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hΔ : AuxNs627 p (fun τ => ModularForm.discriminant τ) 1 := by
    simpa using complex_lem_148 (p := p) (k := p) 0 one_pos one_pos one_ne_zero fun τ => by
      simp [eq_of_complex_lem_731]
  obtain ⟨a, b, d, ha, hd, ω, hω, he, hD⟩ : ∃ a b d : ℕ, 0 < a ∧ 0 < d ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      (complexDef_332 k ψ = fun τ : ℍ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ∧
      ∃ k : ℕ, ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k := by
    by_cases h : ψ 1 0 = 0
    · refine ⟨p, 0, 1, hp0, one_pos, 1, one_pow _, by funext τ; simp [complexDef_332, h], p * p,
        fun τ => ?_⟩
      rw [pow_mul, eq_of_complex_lem_731]
      simp only [qParam, ← Complex.exp_nat_mul, one_mul]
      congr 1
      push_cast
      ring
    · set b := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hb
      refine ⟨1, b, p, one_pos, hp0, Complex.exp (2 * π * Complex.I * b / p), ?_,
        by funext τ; simp [complexDef_332, h, hb], 1, fun τ => ?_⟩
      · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I b]
        congr 1
        field_simp
      · simp only [qParam, pow_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨l, hl⟩ := hD
  have h_step_2164 : ω ≠ 0 := by
    rintro rfl
    simp [hp0.ne'] at hω
  rw [he]
  exact ⟨ω, Complex.norm_eq_one_of_pow_eq_one hω hp0.ne', by
    simpa [div_eq_mul_inv] using (complex_lem_148 b ha hd h_step_2164 hl).mul hΔ.aux_decl_130⟩

theorem norm_le_lem_120 (k : Fin 2) (c : auxDef_10244 p) (N₀ : ℕ) (ψ : AuxStruct7 p) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (10 ^ 6 * N₀)) ∧ AuxNs627 p (complexDef_146 k c ψ N₀) L := by
  choose ω h1 h2 using fun l => norm_eq_lem_53 (p := p) 0 (zmodDef_184 l)
  have hp := (Fact.out : p.Prime).pos
  refine ⟨_, ?_, (AuxNs627.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul (AuxNs627.aux_decl_100 fun l _ => (h2 l).pow _)⟩
  simp only [norm_mul, norm_prod, norm_pow, h1, one_pow, Finset.prod_const_one, mul_one, Complex.norm_natCast]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 hp) (by unfold ext; split_ifs <;> omega)

private theorem norm_le_lem_63 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) :
    ∃ Y B : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im → ‖zmodComplexLogDef c ψ τ₁ τ₂‖ ≤ B := by
  obtain ⟨C, K, hc⟩ := H.exp_le_lem_49
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun τ : ℍ => exp |K| * ‖qParam p τ‖) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty hp).norm.const_mul (exp |K|)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hlim.eventually (ge_mem_nhds one_half_pos))
  have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => (1 / 2) ^ (j + 1))
      Summable.of_finite g₁ (fun _ => zero_le_one) (fun j => by positivity)
  have g₄ := (Summable.mul_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left (3 / 2 * |C|)
  refine ⟨Y, _, fun τ₁ τ₂ h₁ h₂ => tsum_of_norm_bounded g₄.hasSum fun ⟨i, x, j⟩ => ?_⟩
  have hE : 1 ≤ exp |K| := Real.one_le_exp (abs_nonneg K)
  have k₁ : exp |K| * ‖qParam p τ₁‖ ≤ 1 / 2 := hY τ₁ h₁
  have k₂ : exp |K| * ‖qParam p τ₂‖ ≤ 1 / 2 := hY τ₂ h₂
  have l₁ : ‖qParam p τ₁‖ ≤ 1 / 2 := (le_mul_of_one_le_left (norm_nonneg _) hE).trans k₁
  have l₂ : ‖qParam p τ₂‖ ≤ 1 := by linarith [le_mul_of_one_le_left (norm_nonneg (qParam p τ₂)) hE]
  set y : ℂ := ZMod.stdAddChar x * qParam p τ₁ ^ (i + 1) * qParam p τ₂ ^ (j + 1) with hy
  have h_step_16070 : ‖y‖ = ‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1) := by
    simp [hy, ZMod.stdAddChar_apply]
  have h_step_41736 : ‖-y‖ ≤ 1 / 2 := by
    rw [norm_neg, h_step_16070]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l₂)).trans
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans l₁)
  have aux_sym_5417 := Complex.norm_log_one_add_half_le_self h_step_41736
  rw [norm_neg, ← sub_eq_add_neg, h_step_16070] at aux_sym_5417
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg ((i : ℝ) + 1), sq_nonneg ((j : ℝ) + 1), Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j]
  have h_step_36023 : ‖(auxDef_3239 c ψ (i + 1 : ℕ) x (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) := by
    rw [Complex.norm_intCast, ← pow_add, ← Real.exp_nat_mul, Nat.cast_add (i + 1), mul_comm _ |K|]
    refine (hc ψ hψ _ _).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_abs_self K
  rw [norm_mul]
  calc _ ≤ |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) *
          (3 / 2 * (‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1))) := by gcongr
    _ = 3 / 2 * |C| * ((exp |K| * ‖qParam p τ₁‖) ^ (i + 1) *
          (1 * (exp |K| * ‖qParam p τ₂‖) ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

private def zmodDef_250 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * auxDef_3239 c ψ x.1 x.2.2 x.2.1).toNat

open Classical in
private theorem sum_lem_201 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) :
    finsetSumDef_80 c ψ m₀ = (∑ x ∈ zmodPrimeFinsetDef p m₀ with AuxNs3019.AuxNs463 x, zmodDef_250 c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      auxDef_3239 c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [auxDef_3239, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zmodDef_243]
  have hE : ∀ x ∈ (zmodPrimeFinsetDef p m₀).filter AuxNs3019.AuxNs463,
      ((zmodDef_250 c ψ x : ℕ) : ℤ) = 24 * auxDef_3239 c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [zmodPrimeFinsetDef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (ne_zero_of_zmod_lem_22 H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, finsetSumDef_80, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((ne_zero_of_zmod_lem_22 H hψ h1 h1 0).2 h0).1
    simp [zmodPrimeFinsetDef, AuxNs3019.AuxNs463, h1, this]
  · simp only [zmodPrimeFinsetDef, AuxNs3019.AuxNs463, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem prod_mem_lem_26 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (τ₁ τ₂ : ℍ) :
    zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ ^ 24 / (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ =
      ∏ x ∈ zmodPrimeFinsetDef p m₀, zmodComplexDef_10 x τ₁ τ₂ ^ zmodDef_250 c ψ x := by
  classical
  simp only [zmodComplexDef_10, div_pow, Finset.prod_div_distrib, ite_pow, one_pow]
  rw [sum_lem_201 H hψ, zpow_natCast, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    zmodComplexFinsetDef_3, zmodPrimeFinsetDef, Finset.prod_product, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (ne_zero_of_zmod_lem_22 H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [zmodDef_250, zmodComplexDef_8, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

theorem AuxNs4997.complex_sum_eq_lem_20 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.AuxStruct101 t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem AuxNs4997.complex_lt_lem_22 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem AuxNs4997.complex_lt_lem_17 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.AuxStruct101 t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.complex_sum_eq_lem_20 hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.complex_lt_lem_22 i z hz)

open Classical in
private theorem complex_sum_le_lem_2 (h : AuxNs4997 c m₀ N₀ t A r b β n m R)
    (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ zmodPrimeFinsetDef p m₀ with zmodComplexDef_11 τ₁ τ₂ x, zmodDef_250 c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := norm_le_lem_63 H hψ
  obtain ⟨Y₂, aux_sym_5952⟩ := complex_nhds_le_lem
  obtain ⟨C, hC⟩ := h.agree ψ hψ
  refine ⟨max (max Y₁ Y₂) (max C 1), fun τ₁ τ₂ h₁ h₂ => ?_⟩
  simp only [max_lt_iff] at h₁ h₂
  replace aux_sym_5952 := aux_sym_5952 τ₁ τ₂ h₁.1.2.le h₂.1.2.le
  have aux_sym_6739 : ∀ {Y : ℝ}, Y < τ₂.im → ∀ᶠ τ in 𝓝 τ₂, Y < τ.im := fun hY =>
    continuous_im.continuousAt.eventually (lt_mem_nhds hY)
  have aux_sym_8036 : ∀ᶠ τ in 𝓝[≠] τ₂, aux_sym_10519 τ₁ ≠ aux_sym_10519 τ := by
    by_cases hj : aux_sym_10519 τ₁ = aux_sym_10519 τ₂
    · filter_upwards [nhdsWithin_le_nhds (aux_sym_5952 hj).2.eq_zero_imp, self_mem_nhdsWithin] with τ h1 h2 h3
      exact h2 (UpperHalfPlane.ext (sub_eq_zero.mp (h1 (sub_eq_zero.mpr h3))))
    · exact nhdsWithin_le_nhds (continuous_lem_124.continuousAt.eventually_ne (Ne.symm hj)
        |>.mono fun _ => Ne.symm)
  have aux_sym_4200 : (fun τ => Complex.exp (zmodComplexLogDef c ψ τ₁ τ) ^ 24) =O[𝓝 τ₂] fun _ => (1 : ℂ) := by
    refine IsBigO.of_bound (exp B ^ 24) ((aux_sym_6739 h₂.1.1).mono fun τ hτ => ?_)
    rw [norm_one, mul_one, norm_pow, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans (hB τ₁ τ h₁.1.1.le hτ.le)
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (12 * aux_sym_2745 0 c ψ none) *
    (qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * qParam p τ ^ (-zmodFinsetSumDef 1 c ψ m₀)) ^ 24 *
    (complexDef_146 0 c ψ N₀ τ₁ * complexDef_146 1 c ψ N₀ τ) with hG
  have h_step_32086 : ContinuousAt G τ₂ :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).continuousAt.mul (continuousAt_const.mul
        ((norm_le_lem_120 1 c N₀ ψ).choose_spec.2.aux_sym_7205 τ₂ (by linarith [h₂.2.2])).continuousAt)
  have hP := IsBigO.finsetProd (s := zmodPrimeFinsetDef p m₀) fun x _ =>
    (complex_nhds_of_zmod_lem_2 aux_sym_5952 x).pow (zmodDef_250 c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ zmodPrimeFinsetDef p m₀ with zmodComplexDef_11 τ₁ τ₂ x, zmodDef_250 c ψ x := by
    refine (((h_step_32086.tendsto.isBigO_one ℂ).mul aux_sym_4200).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [aux_sym_8036, nhdsWithin_le_nhds (aux_sym_6739 h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← prod_mem_lem_26 H hψ, complexDef_141, complexExpDef_6]
    simp only [hG]
    ring
  refine le_of_complex_analytic_lem (h.complex_lt_lem_17 hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem sum_le_of_matrix_finset_lem_4 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {τ₁ τ₂ : ℍ}
    {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    (hs : ∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) :
    ∑ X ∈ s, (24 * auxDef_5051 c ψ X).toNat ≤
      ∑ x ∈ zmodPrimeFinsetDef p m₀ with zmodComplexDef_11 τ₁ τ₂ x, zmodDef_250 c ψ x := by
  set ι : Matrix (Fin 2) (Fin 2) ℤ → ℕ × ℕ × ZMod p := fun X =>
    ((X 0 0).toNat, (X 1 1).toNat, (X 0 1 : ZMod p)) with hι
  have key : ∀ X ∈ s, ∃ (a d : ℕ) (y : ℤ), X = !![(a : ℤ), y; 0, d] ∧ 1 ≤ a ∧ 1 ≤ d ∧
      a * (τ₁ : ℂ) + y = d * τ₂ := fun X hX => by
    obtain ⟨⟨aux_sym_6395, hc⟩, h_step_42554, h_step_44196⟩ := hs X hX
    rw [Matrix.det_fin_two, h_step_42554, mul_zero, sub_zero] at aux_sym_6395
    have h_step_11541 : 0 < X 1 1 := (mul_pos_iff_of_pos_left h_step_44196).mp aux_sym_6395
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h_step_44196.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h_step_11541.le
    refine ⟨a, d, X 0 1, ?_, by omega, by omega, by simpa [ha, hd, h_step_42554] using hc⟩
    rw [← ha, ← hd, ← h_step_42554]
    exact Matrix.eta_fin_two X
  have hmem : ∀ X ∈ s, (24 * auxDef_5051 c ψ X).toNat ≠ 0 →
      ι X ∈ (zmodPrimeFinsetDef p m₀).filter (zmodComplexDef_11 τ₁ τ₂) ∧
        (24 * auxDef_5051 c ψ X).toNat = zmodDef_250 c ψ (ι X) := fun X hX h0 => by
    obtain ⟨a, d, y, rfl, ha, hd, hc⟩ := key X hX
    have h_step_31556 : ι !![(a : ℤ), y; 0, d] = (a, d, (y : ZMod p)) := by simp [hι]
    have hL : c ψ (-(!![(a : ℤ), y; 0, d]).det) ((!![(a : ℤ), y; 0, d]).map ((↑) : ℤ → ZMod p)) =
        auxDef_3239 c ψ a y d := by
      rw [auxDef_3239, Matrix.det_fin_two_of, mul_zero, sub_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zmodDef_243]
    rw [h_step_31556]
    unfold auxDef_5051 at h0 ⊢
    split_ifs at h0 ⊢ with hm
    · simp at h0
    rw [hL] at h0 ⊢
    obtain ⟨h1, h2⟩ := (ne_zero_of_zmod_lem_22 H hψ ha hd y).2 fun h => by simp [h] at h0
    refine ⟨Finset.mem_filter.mpr ⟨by simp [zmodPrimeFinsetDef, *], y, rfl, hc, ?_⟩, rfl⟩
    rintro ⟨⟨aux_sym_5150, ⟨k, hk⟩, -⟩, u, hu⟩
    dsimp only at aux_sym_5150 hk hu
    refine hm ⟨k, ⟨!![1, u; 0, 1], by simp⟩, ?_⟩
    rw [← aux_sym_5150, hu, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun X hX =>
    (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).2, ← Finset.sum_image]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).1
  · intro X hX X' hX' h
    obtain ⟨a, d, y, rfl, -, -, hc⟩ := key X (Finset.mem_filter.mp hX).1
    obtain ⟨a', d', y', rfl, -, -, hc'⟩ := key X' (Finset.mem_filter.mp hX').1
    simp only [hι, Prod.mk.injEq] at h
    obtain rfl : a = a' := by simpa using h.1
    obtain rfl : d = d' := by simpa using h.2.1
    rw [Int.cast_injective (α := ℂ) (add_left_cancel (hc.trans hc'.symm))]

theorem AuxNs4997.matrix_complex_eq_zero_lem_16 (h : AuxNs4997 c m₀ N₀ t A r b β n m R)
    (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * auxDef_5051 c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := complex_sum_le_lem_2 h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (sum_le_of_matrix_finset_lem_4 H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

private theorem complex_le_lem_15 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.AuxStruct101 t) {M : ℕ}
    {u v Y : ℝ} (hu : 0 < u) (hY : ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → (τ₂ : ℂ) = u * τ₁ + v →
      (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂)
    {τ₁ τ₂ : ℍ} (hτ : (τ₂ : ℂ) = u * τ₁ + v) :
    (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  simp only [fun τ₁ (τ₂ : ℍ) => natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := M)
    (h.complex_lt_lem_17 hψ τ₁ _ τ₂.im_pos)] at hY ⊢
  intro k hk
  set Φ : ℂ → ℂ := fun w => ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i (ofComplex w)) *
    iteratedDeriv k (fun z => b i' (ofComplex z)) (u * w + v) with hΦ
  have hD : ∀ τ₁ τ₂ : ℍ, (τ₂ : ℂ) = u * τ₁ + v →
      iteratedDeriv k (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ = Φ τ₁ := fun τ₁ τ₂ hτ => by
    simp only [h.complex_sum_eq_lem_20 hψ, hΦ, ← hτ, ofComplex_apply]
    rw [iteratedDeriv_fun_sum fun i _ =>
      (analyticAt_const.fun_mul (h.complex_lt_lem_22 i _ τ₂.im_pos)).contDiffAt]
    simp only [iteratedDeriv_const_mul_field]
  have aux_sym_6739 : ∀ w : ℂ, 0 < w.im → 0 < ((u : ℂ) * w + v).im := fun w hw => by
    simpa using mul_pos hu hw
  have hA : AnalyticOnNhd ℂ Φ {z | 0 < z.im} := fun w hw => by
    have hL : AnalyticAt ℂ (fun w : ℂ => (u : ℂ) * w + v) w := by fun_prop
    simp only [hΦ, iteratedDeriv_eq_iterate]
    exact Finset.analyticAt_fun_sum _ fun i' _ => (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (h.complex_lt_lem_22 i w hw)).mul
        (((h.complex_lt_lem_22 i').iterated_deriv k _ (aux_sym_6739 w hw)).comp_of_eq hL rfl)
  have h_step_33655 : max Y 0 < (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I).im := by simp
  have aux_sym_398 : Φ =ᶠ[𝓝 (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h_step_33655)] with w hw
    have hw0 : 0 < w.im := (le_max_right _ _).trans_lt hw
    exact (hD ⟨w, hw0⟩ ⟨_, aux_sym_6739 w hw0⟩ rfl).symm.trans
      (hY ⟨w, hw0⟩ ⟨_, aux_sym_6739 w hw0⟩ ((le_max_left _ _).trans_lt hw) rfl k hk)
  exact (hD τ₁ τ₂ hτ).trans (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected ((le_max_right _ _).trans_lt h_step_33655) aux_sym_398 τ₁.im_pos)

private theorem complex_sum_le_of_matrix_lem_5 (h : AuxNs4997 c m₀ N₀ t A r b β n m R)
    (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h₀ : X₀ 1 0 = 0) {D : ℤ} (hD : D ≠ 0)
    (hs : ∀ X ∈ s, 0 < X.det ∧ 0 < X 0 0 ∧ ∃ k : ℤ, D • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : aux_sym_9908 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * auxDef_5051 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨aux_sym_6395, hτ⟩ := hτ
  rw [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at aux_sym_6395
  have hd : (X₀ 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul aux_sym_6395.ne'
  have hu : (0 : ℝ) < X₀ 0 0 / X₀ 1 1 := div_pos_iff.mpr (by exact_mod_cast mul_pos_iff.mp aux_sym_6395)
  obtain ⟨Y, hY⟩ := h.matrix_complex_eq_zero_lem_16 H hψ
  refine complex_le_lem_15 h hψ (v := X₀ 0 1 / X₀ 1 1) (Y := max Y (Y / (X₀ 0 0 / X₀ 1 1))) hu
    (fun σ₁ σ₂ h₁ hσ => hY σ₁ σ₂ ((le_max_left _ _).trans_lt h₁) ?_ s fun X hX => ?_) ?_
  · have := (div_lt_iff₀' hu).mp ((le_max_right _ _).trans_lt h₁)
    rw [← coe_im σ₂, hσ]
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, coe_im]
  · obtain ⟨h1, h2, k, hk⟩ := hs X hX
    have e := fun i j => congrFun (congrFun hk i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    have h_step_42554 : X 1 0 = 0 := by simpa [h₀, hD] using e 1 0
    refine ⟨⟨h1, mul_left_cancel₀ (Int.cast_ne_zero (α := ℂ).mpr hD) ?_⟩, h_step_42554, h2⟩
    have e' := fun i j => congrArg (Int.cast : ℤ → ℂ) (e i j)
    push_cast at e' hσ
    field_simp at hσ
    rw [h_step_42554, Int.cast_zero]
    linear_combination σ₁ * e' 0 0 + e' 0 1 - σ₂ * e' 1 1 - k * hσ
  · rw [h₀] at hτ
    push_cast at hτ ⊢
    field_simp
    linear_combination -hτ

private theorem zmod_eq_of_matrix_lem (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (g : SL(2, ℤ)) {X Z : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_5944 : Z = g.1 * X ∨ Z = -(g.1 * X)) :
    auxDef_5051 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) Z = auxDef_5051 c ψ X := by
  classical
  have hneg : ∀ X, auxDef_5051 c ψ (-X) = auxDef_5051 c ψ X := fun X => by
    unfold auxDef_5051
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h, neg_neg]⟩
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h]⟩
    · rw [Matrix.map_neg _ Int.cast_neg, H.aux_lem_539 hF hψ, Matrix.det_neg]
      simp
  have hmul : ∀ X, auxDef_5051 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g.1 * X) =
      auxDef_5051 c ψ X := fun X => by
    unfold auxDef_5051
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      refine ⟨k, g⁻¹ * u, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_smul, ← h, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, g * u, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul]⟩
    · have := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
        (-X.det) (X.map (↑))
      rw [Matrix.det_mul, g.2, one_mul, ← this,
        show (g.1 * X).map ((↑) : ℤ → ZMod p) = _ from Matrix.map_mul (f := Int.castRingHom _)]
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, AuxStruct7.aux_eq_lem_178]
      rfl
  rcases aux_sym_5944 with rfl | rfl
  · exact hmul X
  · rw [← Matrix.mul_neg, hmul, hneg]

private theorem complex_sum_le_of_matrix_lem_2 (hF : matrixZmodPrimeDef_12) (h : AuxNs4997 c m₀ N₀ t A r b β n m R)
    (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ X ∈ s, 0 < X.det ∧ -X ∉ s ∧ ∃ k : ℤ, X₀.det • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : aux_sym_9908 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * auxDef_5051 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), (g.1 * X₀) 1 0 = 0 := by
    obtain ⟨a, d, ha, hd, hu⟩ := extract_gcd (X₀ 0 0) (X₀ 1 0)
    obtain ⟨u, v, huv⟩ := (gcd_isUnit_iff a d).mp hu
    refine ⟨⟨!![u, v; -d, a], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination a * hd - d * ha
  have aux_sym_4595 : ∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := fun τ => by
    rw [coe_specialLinearGroup_apply]
    simp
  have hden : (g 1 0 : ℂ) * τ₂ + g 1 1 ≠ 0 := fun h0 => (g • τ₂).ne_zero (by rw [aux_sym_4595, h0, div_zero])
  have aux_sym_6395 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, (g.1 * X).det = X.det := fun X => by
    rw [Matrix.det_mul, g.2, one_mul]
  have hψ' := hψ.left (det_zmod_ne_zero_lem_2 g)
  set ν : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X =>
    if 0 < (g.1 * X) 0 0 then g.1 * X else -(g.1 * X) with hν
  have h_step_5728 : ∀ X, ν X = g.1 * X ∨ ν X = -(g.1 * X) := fun X => ite_eq_or_eq _ _ _
  have hinj : Set.InjOn ν s := fun X hX X' hX' h_step_26865 => by
    have hc : ∀ {X X'}, g.1 * X = g.1 * X' → X = X' := fun {X X'} h => by
      simpa [← Matrix.mul_assoc, Matrix.adjugate_mul] using congrArg ((g⁻¹).1 * ·) h
    rcases h_step_5728 X with h1 | h1 <;> rcases h_step_5728 X' with h2 | h2 <;> rw [h1, h2] at h_step_26865
    · exact hc h_step_26865
    · exact absurd (hc (h_step_26865.trans (Matrix.mul_neg _ _).symm) ▸ hX) (hs X' hX').2.1
    · exact absurd (hc (h_step_26865.symm.trans (Matrix.mul_neg _ _).symm) ▸ hX') (hs X hX).2.1
    · exact hc (neg_injective h_step_26865)
  have key := complex_sum_le_of_matrix_lem_5 h H hψ' (s := s.image ν) hg hτ.1.ne' (τ₁ := τ₁) (τ₂ := g • τ₂)
    (fun Z aux_sym_5944 => ?_) ⟨aux_sym_6395 X₀ ▸ hτ.1, ?_⟩
  · rw [Finset.sum_image hinj] at key
    simp only [fun X => zmod_eq_of_matrix_lem hF H hψ g (h_step_5728 X)] at key
    set μ : ℂ → ℂ := fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)
    have hμ : AnalyticAt ℂ μ τ₂ := AnalyticAt.div (by fun_prop) (by fun_prop) hden
    have aux_sym_398 : (fun z : ℂ => R ψ τ₁ (ofComplex z)) =ᶠ[𝓝 (τ₂ : ℂ)]
        (fun z : ℂ => R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (ofComplex z)) ∘ μ := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, show μ z = _ from (aux_sym_4595 ⟨z, hz⟩).symm,
        ofComplex_apply, (h.aux_sym_2144 ψ 1 g τ₁ _ hψ).1]
    have hA := h.complex_lt_lem_17 hψ' τ₁ _ (g • τ₂).im_pos
    rw [aux_sym_4595] at key hA
    rw [analyticOrderAt_congr aux_sym_398, AnalyticAt.analyticOrderAt_comp (g := μ) hA hμ]
    exact key.trans (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      ((hμ.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _))))
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp aux_sym_5944
    obtain ⟨h1, -, k, hk⟩ := hs X hX
    have hk' : X₀.det • (g.1 * X) = k • (g.1 * X₀) := by
      rw [← Matrix.mul_smul, hk, Matrix.mul_smul]
    have h_step_42554 : (g.1 * X) 1 0 = 0 := by
      simpa [hg, hτ.1.ne'] using congrFun (congrFun hk' 1) 0
    have h_step_44196 : (g.1 * X) 0 0 ≠ 0 := fun h0 => by
      rw [← aux_sym_6395, Matrix.det_fin_two, h0, h_step_42554] at h1
      simp at h1
    simp only [hν]
    split_ifs with h0
    · exact ⟨aux_sym_6395 X ▸ h1, h0, k, hk'⟩
    · refine ⟨by rw [Matrix.det_neg, aux_sym_6395]; simpa, ?_, -k, by rw [smul_neg, _root_.neg_smul, hk']⟩
      rw [Matrix.neg_apply]
      omega
  · rw [aux_sym_4595]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) * hτ.2

theorem AuxNs4997.complex_sum_le_of_matrix_lem_7 (hF : matrixZmodPrimeDef_12)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s) :
    (((24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  classical
  have hle : (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat ≤
      ∑ X ∈ s, (24 * auxDef_5051 c ψ X).toNat := by
    rw [Int.toNat_le, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun X _ => Int.self_le_toNat _
  refine (Nat.cast_le.mpr hle).trans ?_
  set g : Matrix (Fin 2) (Fin 2) ℤ → ℂ → ℂ := fun X w => (X 0 0 * w + X 0 1) / (X 1 0 * w + X 1 1)
  have hden : ∀ X ∈ s, (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun X hX h0 => by
    have h_step_42554 : X 1 0 = 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h0
    have h_step_11541 : X 1 1 = 0 := by simpa [h_step_42554] using h0
    simpa [Matrix.det_fin_two, h_step_42554, h_step_11541] using (hs X hX).1.1
  have hg : ∀ X ∈ s, Tendsto (g X) (𝓝[≠] τ₁) (𝓝 τ₂) := fun X hX => by
    rw [show (τ₂ : ℂ) = g X τ₁ from eq_div_of_mul_eq (hden X hX) (by rw [(hs X hX).1.2, mul_comm])]
    exact (ContinuousAt.div (f := fun w : ℂ => X 0 0 * w + X 0 1)
      (g := fun w : ℂ => X 1 0 * w + X 1 1) (by fun_prop) (by fun_prop)
      (hden X hX)).tendsto.mono_left nhdsWithin_le_nhds
  have hU : ∀ τ : ℍ, ∀ᶠ w in 𝓝 (τ : ℂ), 0 < w.im := fun τ =>
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hc : ∀ z : ℂ, 0 < z.im → ContinuousAt
      (fun x : ℂ × ℂ => R ψ (ofComplex x.1) (ofComplex x.2)) ((τ₁ : ℂ), z) := fun z hz => by
    simp only [h.complex_sum_eq_lem_20 hψ]
    exact tendsto_finsetSum _ fun i' _ => (tendsto_finsetSum _ fun i _ =>
      ((h.complex_lt_lem_22 i _ τ₁.im_pos).continuousAt.tendsto.comp
        (continuous_fst.tendsto ((τ₁ : ℂ), z))).const_mul _).mul
      ((h.complex_lt_lem_22 i' _ hz).continuousAt.tendsto.comp
        (continuous_snd.tendsto ((τ₁ : ℂ), z)))
  refine sum_le_of_complex_analytic_lem (l := 𝓝[≠] (τ₁ : ℂ)) s g _ isOpen_upperHalfPlaneSet τ₂.im_pos
    (f := fun w z => R ψ (ofComplex w) (ofComplex z))
    (fun w => (h.complex_lt_lem_17 hψ _).differentiableOn)
    (h.complex_lt_lem_17 hψ _ _ τ₂.im_pos) (fun z hz => ?_) (K := ‖R ψ τ₁ τ₂‖ + 1) ?_ hg ?_
  · simpa [Function.comp_def] using ((hc z hz).tendsto.comp
      ((Continuous.prodMk_left z).tendsto _)).mono_left nhdsWithin_le_nhds
  · refine (prod_mono_left _ nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact (hc _ τ₂.im_pos).norm.eventually (ge_mem_nhds (by simp))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU τ₁),
      (eventually_all_finset s).mpr fun X hX => (hg X hX).eventually (hU τ₂),
      (eventually_all_finset s).mpr fun X hX => nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun w : ℂ => (X 1 0 : ℂ) * w + X 1 1) (by fun_prop) (hden X hX))]
      with w aux_sym_8036 hw hz hd X₀ h_step_36059
    have h_step_6688 : ∀ X ∈ s, g X w = g X₀ w → aux_sym_9908 X ⟨w, hw⟩ ⟨_, hz X₀ h_step_36059⟩ := fun X hX h_step_13688 =>
      ⟨(hs X hX).1.1, by rw [coe_mk, coe_mk, ← h_step_13688, mul_div_cancel₀ _ (hd X hX)]⟩
    rw [ofComplex_apply_of_im_pos hw]
    refine complex_sum_le_of_matrix_lem_2 hF h H hψ (fun X hX => ?_) (h_step_6688 X₀ h_step_36059 rfl)
    obtain ⟨hX, h_step_13688⟩ := Finset.mem_filter.mp hX
    exact ⟨(hs X hX).1.1, fun h => (hs X hX).2 (Finset.mem_of_mem_filter _ h),
      det_eq_of_matrix_complex_lem_17 (hs X hX).1 (hs X₀ h_step_36059).1 (h_step_6688 X hX h_step_13688) (h_step_6688 X₀ h_step_36059 rfl) aux_sym_8036⟩

end AuxNs3512.E
