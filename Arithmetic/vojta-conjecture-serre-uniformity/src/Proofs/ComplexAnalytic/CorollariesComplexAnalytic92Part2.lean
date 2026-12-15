module
public import Proofs.CombinatoricsGraph.CorollariesMatrixZmod32Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p}
  {m : matrixZmodDef_32 p → Fin r → Fin r → matrixZmodPrimeDef p} {R : matrixZmodDef_32 p → ℍ → ℍ → ℂ}

private noncomputable def complexAnalyticDef_92 (a d : ℕ) (ω : ℂ) : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  ![MvPowerSeries.X 0 ^ d, MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a + MvPowerSeries.X 1]

private theorem complex_analytic_eq_lem_978 (x y : ℕ) :
    (MvPowerSeries.X 0 ^ x * MvPowerSeries.X 1 ^ y : MvPowerSeries (Fin 2) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 0 x + Finsupp.single 1 y) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]

private theorem complex_analytic_iff_lem_40 (f : Fin 2 →₀ ℕ) (x y : ℕ) :
    f = Finsupp.single 0 x + Finsupp.single 1 y ↔ f 0 = x ∧ f 1 = y := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private theorem coeff_eq_lem_46 (a d : ℕ) (ω : ℂ) (e f : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff f (e.prod fun s k => complexAnalyticDef_92 a d ω s ^ k) =
      if f 0 = d * e 0 + a * (e 1 - f 1) then ((e 1).choose (f 1) : ℂ) * ω ^ (e 1 - f 1)
      else 0 := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [complexAnalyticDef_92, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm, add_pow, Finset.mul_sum, map_sum]
  have key : ∀ m ∈ Finset.range (e 1 + 1),
      MvPowerSeries.coeff f ((MvPowerSeries.X 0 ^ d) ^ e 0 * (MvPowerSeries.X 1 ^ m *
        (MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a) ^ (e 1 - m) *
          ((e 1).choose m : MvPowerSeries (Fin 2) ℂ))) =
      if m = f 1 then (if f 0 = d * e 0 + a * (e 1 - f 1) then
        ((e 1).choose (f 1) : ℂ) * ω ^ (e 1 - f 1) else 0) else 0 := by
    intro m _
    have hm : (MvPowerSeries.X 0 ^ d) ^ e 0 * (MvPowerSeries.X 1 ^ m *
        (MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a) ^ (e 1 - m) *
          ((e 1).choose m : MvPowerSeries (Fin 2) ℂ)) =
        MvPowerSeries.C (((e 1).choose m : ℂ) * ω ^ (e 1 - m)) *
          (MvPowerSeries.X 0 ^ (d * e 0 + a * (e 1 - m)) * MvPowerSeries.X 1 ^ m) := by
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [hm, MvPowerSeries.coeff_C_mul, complex_analytic_eq_lem_978, MvPowerSeries.coeff_monomial]
    simp only [complex_analytic_iff_lem_40]
    by_cases h1 : m = f 1
    · subst h1
      by_cases h0 : f 0 = d * e 0 + a * (e 1 - f 1) <;> simp [h0]
    · simp [h1, Ne.symm h1]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h1 h0 h0
  · rfl
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using h1), Nat.cast_zero, zero_mul]
  · rfl

private theorem complex_analytic_prop_lem_102 {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (ω : ℂ) :
    MvPowerSeries.HasSubst (complexAnalyticDef_92 a d ω) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
    fin_cases s <;> simp [complexAnalyticDef_92, ha.ne', hd.ne']

private theorem complex_analytic_dvd_lem {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (ω : ℂ) (k : ℕ) :
    MvPowerSeries.X 1 ∣ MvPowerSeries.subst (complexAnalyticDef_92 a d ω)
      (MvPowerSeries.X 1 ^ (k * d) - MvPowerSeries.C (ω ^ (k * d)) * MvPowerSeries.X 0 ^ (k * a) :
        MvPowerSeries (Fin 2) ℂ) := by
  have hs := complex_analytic_prop_lem_102 ha hd ω
  rw [MvPowerSeries.subst_sub hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_pow hs,
    MvPowerSeries.subst_pow hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_C]
  simp only [complexAnalyticDef_92, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (MvPowerSeries.C (ω ^ (k * d)) * (MvPowerSeries.X 0 ^ d) ^ (k * a) :
      MvPowerSeries (Fin 2) ℂ) = (MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a) ^ (k * d) := by
    rw [map_pow]
    ring
  rw [h]
  have h2 := sub_dvd_pow_sub_pow
    (MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ)
    (MvPowerSeries.C ω * MvPowerSeries.X 0 ^ a) (k * d)
  rw [add_sub_cancel_left] at h2
  exact h2

private theorem card_prod_mem_lem_32 {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (ω : ℂ) (s : Finset ℕ)
    (N : ℕ) (Q : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 ^ (N * s.card) ∣ MvPowerSeries.subst (complexAnalyticDef_92 a d ω) (Q * ∏ k ∈ s,
      (MvPowerSeries.X 1 ^ (k * d) -
        MvPowerSeries.C (ω ^ (k * d)) * MvPowerSeries.X 0 ^ (k * a)) ^ N) := by
  have hs := complex_analytic_prop_lem_102 ha hd ω
  rw [MvPowerSeries.subst_mul hs]
  apply Dvd.dvd.mul_left
  rw [← MvPowerSeries.substAlgHom_apply hs, map_prod, pow_mul, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ => ?_
  rw [map_pow, MvPowerSeries.substAlgHom_apply hs]
  exact pow_dvd_pow_of_dvd (complex_analytic_dvd_lem ha hd ω k) N

private theorem coeff_eq_of_sum_lem_10 {a d M : ℕ} (ha : 0 < a) (hd : 0 < d) (ω : ℂ)
    (H : MvPowerSeries (Fin 2) ℂ)
    (hH : MvPowerSeries.X 1 ^ M ∣ MvPowerSeries.subst (complexAnalyticDef_92 a d ω) H) {l : ℕ} (hl : l < M)
    (i : ℕ) :
    Function.HasFiniteSupport (fun e : Fin 2 →₀ ℕ => if i = d * e 0 + a * (e 1 - l) then
      MvPowerSeries.coeff e H * (((e 1).choose l : ℂ) * ω ^ (e 1 - l)) else 0) ∧
    ∑ᶠ e : Fin 2 →₀ ℕ, (if i = d * e 0 + a * (e 1 - l) then
      MvPowerSeries.coeff e H * (((e 1).choose l : ℂ) * ω ^ (e 1 - l)) else 0) = 0 := by
  have hs := complex_analytic_prop_lem_102 ha hd ω
  have hf : (fun e : Fin 2 →₀ ℕ => MvPowerSeries.coeff e H • MvPowerSeries.coeff
      (Finsupp.single 0 i + Finsupp.single 1 l) (e.prod fun s k => complexAnalyticDef_92 a d ω s ^ k)) =
      fun e => if i = d * e 0 + a * (e 1 - l) then
        MvPowerSeries.coeff e H * (((e 1).choose l : ℂ) * ω ^ (e 1 - l)) else 0 := by
    funext e
    rw [coeff_eq_lem_46]
    simp [smul_eq_mul, mul_ite]
  refine ⟨hf ▸ MvPowerSeries.coeff_subst_finite hs H _, ?_⟩
  rw [← hf, ← MvPowerSeries.coeff_subst hs]
  exact MvPowerSeries.X_pow_dvd_iff.mp hH _ (by simpa using hl)

private theorem sum_eq_zero_lem_100 {E : Type*} (W : E → ℂ) (k : E → ℕ) (u : ℂ)
    (hW : Summable fun e => W e * u ^ k e)
    (hfin : ∀ i, Function.HasFiniteSupport fun e => if i = k e then W e else 0)
    (hz : ∀ i, ∑ᶠ e, (if i = k e then W e else 0) = 0) :
    ∑' e, W e * u ^ k e = 0 := by
  have h := hW.hasSum.tsum_fiberwise k
  have h_step_hyp_26934 : ∀ i, ∑' e : k ⁻¹' {i}, W e * u ^ k e = 0 := by
    intro i
    rw [tsum_subtype (k ⁻¹' {i}) (fun e => W e * u ^ k e)]
    have : (k ⁻¹' {i}).indicator (fun e => W e * u ^ k e) =
        fun e => (if i = k e then W e else 0) * u ^ i := by
      funext e
      by_cases he : i = k e
      · simp [he]
      · simp [he, Ne.symm he]
    rw [this, tsum_mul_right, tsum_eq_finsum (hfin i), hz i, zero_mul]
  simp only [h_step_hyp_26934] at h
  exact h.unique hasSum_zero

private theorem tendsto_eq_of_diff_lem {ι : Type*} {φ : Filter ι}
    {G : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hG : ∀ i, Differentiable ℂ (G i))
    (h : TendstoLocallyUniformlyOn G g φ U) (l : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv l (G i)) (iteratedDeriv l g) φ U := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (.of_forall fun i =>
      ((hG i).contDiff.differentiable_iteratedDeriv' l).differentiableOn) hU

private theorem analytic_order_sum_le_of_has_sum_norm_lem {E : Type*} (w : E → ℂ) (k : E → ℕ) {ρ : ℝ}
    (hw : Summable fun e => ‖w e‖ * ρ ^ k e) {y₀ : ℂ} (hy : ‖y₀‖ < ρ) {M : ℕ}
    (hz : ∀ l < M, ∀ S, HasSum (fun e => w e * (((k e).descFactorial l : ℂ) * y₀ ^ (k e - l))) S →
      S = 0) :
    AnalyticAt ℂ (fun y => ∑' e, w e * y ^ k e) y₀ ∧
      (M : ℕ∞) ≤ analyticOrderAt (fun y => ∑' e, w e * y ^ k e) y₀ := by
  classical
  have hy' : y₀ ∈ Metric.ball (0 : ℂ) ρ := by simpa using hy
  have hle : ∀ e, ∀ y ∈ Metric.ball (0 : ℂ) ρ, ‖w e * y ^ k e‖ ≤ ‖w e‖ * ρ ^ k e := by
    intro e y hy
    rw [norm_mul, norm_pow]
    have : ‖y‖ ≤ ρ := by simpa using (mem_ball_zero_iff.mp hy).le
    gcongr
  have hu := (tendstoUniformlyOn_tsum hw hle).tendstoLocallyUniformlyOn
  have hdiff : ∀ s : Finset E, Differentiable ℂ fun y : ℂ => ∑ e ∈ s, w e * y ^ k e := by
    intro s
    fun_prop
  have han : AnalyticAt ℂ (fun y => ∑' e, w e * y ^ k e) y₀ :=
    (hu.differentiableOn (.of_forall fun s => (hdiff s).differentiableOn)
      Metric.isOpen_ball).analyticAt (Metric.isOpen_ball.mem_nhds hy')
  refine ⟨han, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mpr fun l hl => ?_⟩
  apply hz l hl
  have h := (tendsto_eq_of_diff_lem Metric.isOpen_ball hdiff hu l).tendsto_at hy'
  have hs : ∀ s : Finset E, iteratedDeriv l (fun y : ℂ => ∑ e ∈ s, w e * y ^ k e) y₀ =
      ∑ e ∈ s, w e * (((k e).descFactorial l : ℂ) * y₀ ^ (k e - l)) := by
    intro s
    rw [iteratedDeriv_fun_sum (fun e _ => by fun_prop)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  simp only [hs] at h
  exact h

private theorem has_sum_eq_lem_22 {f g : ℕ → ℂ} {x y : ℂ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun e : Fin 2 →₀ ℕ => f (e 0) * g (e 1)) (x * y) := by
  have h := hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  exact ((Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)).hasSum_iff (f := fun z : ℕ × ℕ =>
    f z.1 * g z.2)).mpr h

private theorem ComplexAnalyticNs148.has_sum_coeff_eq_of_det_lem (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    {H : MvPowerSeries (Fin 2) ℂ}
    (hH : ∀ e : Fin 2 →₀ ℕ, ∑ i, ∑ i', (m ψ i i' : ℂ) * β i (e 0) * β i' (e 1) =
      n * MvPowerSeries.coeff e H) (τ₁ τ₂ : ℍ) :
    HasSum (fun e : Fin 2 →₀ ℕ => MvPowerSeries.coeff e H * qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1)
      ((qParam p τ₁ * qParam p τ₂) ^ A * R ψ τ₁ τ₂) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.2.ne'
  have h1 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    (has_sum_eq_lem_22 ((h.expansion i).2 τ₁) ((h.expansion i').2 τ₂)).mul_left (m ψ i i' : ℂ)
  have h2 := h1.mul_left (n : ℂ)⁻¹
  convert h2 using 1
  · funext e
    rw [eq_inv_mul_iff_mul_eq₀ hn, ← mul_assoc, ← mul_assoc, ← hH e]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  · rw [eq_inv_mul_iff_mul_eq₀ hn, mul_left_comm, h.tensor ψ τ₁ τ₂ hψ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring

private theorem CombinatoricsGraphNs160.zmod_prop_lem_26 {x y z : ℤ} (h : CombinatoricsGraphNs160 ψ !![x, y; 0, z]) :
    CombinatoricsGraphNs160 ψ !![x, (((y : ZMod p)).val : ℤ); 0, z] := by
  have hm : (!![x, (((y : ZMod p)).val : ℤ); 0, z] : Matrix (Fin 2) (Fin 2) ℤ).map
      ((↑) : ℤ → ZMod p) = (!![x, y; 0, z] : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd : (!![x, (((y : ZMod p)).val : ℤ); 0, z] : Matrix (Fin 2) (Fin 2) ℤ).det =
      (!![x, y; 0, z] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    simp [Matrix.det_fin_two_of]
  unfold CombinatoricsGraphNs160 at h ⊢
  rw [hm, hd]
  exact h

private theorem ComplexAnalyticNs148.coeff_sum_mem_of_det_lem (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R)
    (hψ : ψ.det = t) {a d : ℕ} (b₀ : ℤ) (ha : 0 < a) (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ CombinatoricsGraphNs160 ψ !![(k * a : ℤ), k * b₀; 0, (k * d : ℤ)]) :
    ∃ Q : MvPowerSeries (Fin 2) ℂ, ∀ e : Fin 2 →₀ ℕ,
      ∑ i, ∑ i', (m ψ i i' : ℂ) * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (Q * ∏ k ∈ s,
        (MvPowerSeries.X 1 ^ (k * d) - MvPowerSeries.C (qParam p ((b₀ : ℂ) / d) ^ (k * d)) *
          MvPowerSeries.X 0 ^ (k * a)) ^ (N₀ / 50000)) := by
  classical
  obtain ⟨ζ, G, hζ, hG⟩ := h.matrix_linear_le_of_mvpoly_poly_lem_2 ψ
    (s.image fun k : ℕ => (k * a, ((k * b₀ : ℤ) : ZMod p), k * d)) hψ (by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      simpa only [Nat.cast_mul] using (hs k hk).2.zmod_prop_lem_26)
  refine ⟨MvPowerSeries.map (matrixZmodPrimeDef p).subtype G, fun e => ?_⟩
  have h1 := congrArg (matrixZmodPrimeDef p).subtype (hG e)
  rw [Finset.prod_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right ha (congrArg Prod.fst hxy)),
    map_mul, ← MvPowerSeries.coeff_map] at h1
  have hω : ∀ k : ℕ, (matrixZmodPrimeDef p).subtype (ζ ^ ((k * b₀ : ℤ) : ZMod p).val) =
      qParam p ((b₀ : ℂ) / d) ^ (k * d) := by
    intro k
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [map_pow, Subring.subtype_apply, hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, ZMod.stdAddChar_coe, qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  simp only [map_mul, map_prod, map_pow, map_sub, MvPowerSeries.map_X, MvPowerSeries.map_C,
    map_sum, map_natCast] at h1
  simp only [← map_pow (matrixZmodPrimeDef p).subtype, ← map_pow MvPowerSeries.C, hω] at h1
  simpa only [Subring.subtype_apply] using h1

theorem ComplexAnalyticNs148.analytic_order_card_le_of_det_lem (h : ComplexAnalyticNs148 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    {a d : ℕ} (b₀ : ℤ) (ha : 0 < a) (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ CombinatoricsGraphNs160 ψ !![(k * a : ℤ), k * b₀; 0, (k * d : ℤ)]) (τ₁ : ℍ) :
    ((N₀ / 50000 * s.card : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) ((a * (τ₁ : ℂ) + b₀) / d) := by
  obtain ⟨Q, hQ⟩ := h.coeff_sum_mem_of_det_lem hψ b₀ ha hd s hs
  have hdvd := card_prod_mem_lem_32 ha hd (qParam p ((b₀ : ℂ) / d)) s (N₀ / 50000) Q
  generalize Q * _ = H at hQ hdvd
  have hsum := h.has_sum_coeff_eq_of_det_lem hψ hQ τ₁
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set z₀ : ℂ := (a * (τ₁ : ℂ) + b₀) / d with hz₀
  have core_arithmetic_eq_of_has_deriv_lem : 0 < z₀.im := by
    have : z₀.im = a * τ₁.im / d := by
      rw [hz₀, Complex.div_natCast_im]
      simp
    rw [this]
    have := τ₁.im_pos
    positivity
  set u : ℂ := qParam p ((τ₁ : ℂ) / d)
  set ω : ℂ := qParam p ((b₀ : ℂ) / d)
  have hu : qParam p τ₁ = u ^ d := by
    simp only [u, qParam, ← Complex.exp_nat_mul]
    congr 1
    field_simp
  have hy : qParam p z₀ = ω * u ^ a := by
    simp only [u, ω, hz₀, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let τ' : ℍ := ⟨z₀ / 2, by simpa using core_arithmetic_eq_of_has_deriv_lem⟩
  have hρ : ‖qParam p z₀‖ < ‖qParam p τ'‖ := by
    rw [norm_qParam p τ', norm_qParam_lt_iff hp]
    change (z₀ / 2).im < z₀.im
    rw [Complex.div_ofNat_im]
    linarith
  obtain ⟨han, h_step_hyp_30152⟩ := analytic_order_sum_le_of_has_sum_norm_lem
    (fun e : Fin 2 →₀ ℕ => MvPowerSeries.coeff e H * qParam p τ₁ ^ e 0) (fun e => e 1)
    (by simpa only [norm_mul, norm_pow] using (hsum τ').summable.norm) hρ
    (M := N₀ / 50000 * s.card) (by
      intro l hl S hS
      obtain ⟨hfin, hz⟩ := forall_and.mp (coeff_eq_of_sum_lem_10 ha hd ω H hdvd hl)
      have h_ne_zero_hyp_608 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hS' : HasSum (fun e : Fin 2 →₀ ℕ => MvPowerSeries.coeff e H *
          (((e 1).choose l : ℂ) * ω ^ (e 1 - l)) * u ^ (d * e 0 + a * (e 1 - l)))
          ((l.factorial : ℂ)⁻¹ * S) := by
        convert hS.mul_left (l.factorial : ℂ)⁻¹ using 2 with e
        rw [hu, hy, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast
        field_simp
        ring
      have h0 := sum_eq_zero_lem_100 _ _ u hS'.summable hfin hz
      rw [hS'.tsum_eq] at h0
      simpa [h_ne_zero_hyp_608] using h0)
  have hq : AnalyticAt ℂ (qParam p) z₀ := by
    unfold qParam
    fun_prop
  have hunit : AnalyticAt ℂ (fun z => ((qParam p τ₁ * qParam p z) ^ A)⁻¹) z₀ :=
    ((analyticAt_const.mul hq).pow A).inv
      (pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _)))
  have heq : (fun z : ℂ => R ψ τ₁ (ofComplex z)) =ᶠ[nhds z₀]
      (fun z => ((qParam p τ₁ * qParam p z) ^ A)⁻¹) * ((fun y => ∑' e : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff e H * qParam p τ₁ ^ e 0 * y ^ e 1) ∘ qParam p) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds core_arithmetic_eq_of_has_deriv_lem] with z hz
    have h1 := (hsum ⟨z, hz⟩).tsum_eq
    rw [ofComplex_apply_of_im_pos hz]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _)))]
    exact h1.symm
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hunit (han.comp hq),
    han.analyticOrderAt_comp hq]
  have h1 : 1 ≤ analyticOrderAt (fun z => qParam p z - qParam p z₀) z₀ :=
    Order.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨hq.sub analyticAt_const, sub_self _⟩)
  exact (h_step_hyp_30152.trans (le_mul_of_one_le_right' h1)).trans le_add_self

end Corollaries
