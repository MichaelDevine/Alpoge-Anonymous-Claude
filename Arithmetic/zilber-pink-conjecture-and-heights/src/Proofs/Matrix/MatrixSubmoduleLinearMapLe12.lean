import Proofs.MvPolynomial.MvpolyMatrixDet251
import Proofs.Convex.ConvexComplexDeriv2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.aux_sym_3719
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.AuxNs5091 aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

lemma aux_sym_8406 {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma norm_le_lem_68 {n : ℕ} {Q : aux_sym_5046 n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (aux_sym_2281.MatrixTraceNs6.aux_decl_194 (X := ℝ) (V := aux_sym_3583 n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
lemma norm_le_lem_266 (L : MatrixSumStruct n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  aux_sym_8406 (toLin'.toLinearMap ∘ₗ aux_sym_5248 L ℝ)
variable (L J) in
def aux_sym_6129 : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.aux_sym_9137 L J)
lemma aux_sym_4277 (x y : aux_sym_3583 n ℝ) : aux_sym_6129 L J x y = x ⬝ᵥ Lie.aux_sym_9137 L J *ᵥ y := toBilin'_apply' _ _ _
lemma aux_decl_26 {b : aux_sym_3583 n ℝ} (h : b ∈ Lie.aux_decl_65 L J) :
    Lie.AuxNs3026 L J b - ad L ℝ b *ᵥ Lie.AuxNs3026 L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.AuxNs3026 L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.AuxNs3026, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (aux_sym_303 h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma aux_sym_8511 (s : ℝ) (x y : aux_sym_3583 n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [aux_eq_lem_15803, map_smul, smul_mulVec, ← aux_eq_lem_15803]
include aux_sym_5952
lemma aux_eq_lem_9660 (x y : aux_sym_3583 n ℝ) : aux_sym_6129 L J x y = aux_sym_6129 L J y x := by
  rw [aux_sym_4277, aux_sym_4277, dotProduct_mulVec, ← mulVec_transpose, show (Lie.aux_sym_9137 L J)ᵀ = Lie.aux_sym_9137 L J from aux_sym_5952.2.1, dotProduct_comm]
lemma aux_eq_lem_11560 {b : aux_sym_3583 n ℝ} (h : b ∈ Lie.pp L J) (x y : aux_sym_3583 n ℝ) : aux_sym_6129 L J (ad L ℝ b *ᵥ x) y = aux_sym_6129 L J x (ad L ℝ b *ᵥ y) := by
  rw [aux_sym_4277, aux_sym_4277, mulVec_mulVec, ← sym aux_sym_5952 h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma aux_le_lem_9296 {b : aux_sym_3583 n ℝ} (h : b ∈ Lie.aux_decl_65 L J) (x : aux_sym_3583 n ℝ) : aux_sym_6129 L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ aux_sym_6129 L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← aux_sym_4277, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← aux_eq_lem_11560 aux_sym_5952 h.1, sub_nonneg] at this

theorem up (aux_sym_2926 : Bornology.IsBounded (Lie.aux_decl_65 L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.aux_decl_65 L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.aux_decl_65 L J → ε * ‖Lie.AuxNs3026 L J b‖ ≤ C := by
  obtain ⟨R, aux_sym_7579, hR⟩ := aux_sym_2926.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := norm_le_lem_68 aux_sym_5952.2
  obtain ⟨A, aux_sym_2105, hA⟩ := norm_le_lem_266 L
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_sym_8406 (aux_sym_6129 L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := aux_decl_26 hb
  generalize Lie.AuxNs3026 L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have aux_sym_7635 := aux_le_lem_9296 aux_sym_5952 h y
  have aux_sym_4725 : 0 ≤ aux_sym_6129 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (aux_sym_4277 _ _).symm ▸ aux_sym_5952.2.posSemidef.dotProduct_mulVec_nonneg _
  have aux_sym_5959 := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have aux_sym_6145 : s * ‖y‖ ^ 2 ≤ aux_sym_6129 L J y y := (aux_sym_4277 y y).symm ▸ hs y
  rw [← e] at aux_sym_5959
  simp only [aux_sym_8511, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    aux_eq_lem_9660 aux_sym_5952 (ad L ℝ b *ᵥ y) y] at aux_sym_7635 aux_sym_4725 aux_sym_5959
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5959 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left aux_sym_6145 e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem aux_sym_9054 (fr : Lie.auxDef_12162) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.aux_decl_65 L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.AuxNs3026 L J b‖ < c →
    (1 + ε) • b ∈ Lie.aux_decl_65 L J := by
  obtain ⟨s, s0, hs⟩ := norm_le_lem_68 aux_sym_5952.2
  obtain ⟨A, aux_sym_2105, hA⟩ := aux_sym_8406 ((toLin'.toLinearMap ∘ₗ aux_sym_5248 L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_sym_8406 (aux_sym_6129 L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J aux_sym_5952 _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, aux_sym_10146⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at aux_sym_10146
  have aux_sym_10448 : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← aux_sym_8511, f.sum, aux_eq_lem_15803, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← aux_eq_lem_15803, aux_sym_8511, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← aux_eq_lem_15803, aux_sym_8511]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, aux_sym_10146, add_comm]
  have e2 := aux_sym_10448 e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.aux_sym_4253 a' a d).2
    have := aux_eq_lem_5927 (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.aux_sym_4253 a' a d).1, aux_eq_lem_15803, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have aux_sym_7858 : aux_sym_6129 L J e e = 2 * aux_sym_6129 L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, aux_eq_lem_11560 aux_sym_5952 cp, aux_eq_lem_11560 aux_sym_5952 cp, aux_eq_lem_11560 aux_sym_5952 cp, e1, e1, two_mul]
  have aux_sym_755 : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have aux_sym_5344 : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, aux_eq_lem_12688 aux_sym_5952 cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • aux_eq_lem_10312 (L := L) J J
    have aux_sym_8307 : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, aux_sym_5344, aux_sym_5344, aux_sym_5344, aux_sym_8307, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, aux_eq_lem_10312 (c a), mulVec_neg, aux_iff_lem_462.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← aux_sym_755, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [aux_sym_755, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have aux_sym_7635 := aux_le_lem_9296 aux_sym_5952 hb ((1 + ε) • e)
  have aux_sym_4725 := congrArg (fun x => aux_sym_6129 L J x ((1 + ε) • e)) (aux_decl_26 hb)
  have aux_sym_5959 := hB (Lie.AuxNs3026 L J b) e
  have aux_sym_6145 : s * ‖e‖ ^ 2 ≤ aux_sym_6129 L J e e := (aux_sym_4277 e e).symm ▸ hs e
  rw [mulVec_smul, e2] at aux_sym_7635
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, aux_eq_lem_11560 aux_sym_5952 hb.1, mulVec_smul, e2] at aux_sym_4725
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at aux_sym_7635 aux_sym_4725
  generalize Lie.AuxNs3026 L J b = y at *
  have p : 0 < aux_sym_6129 L J e e := lt_of_lt_of_le (by positivity) aux_sym_6145
  have aux_sym_9222 : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have aux_sym_8537 : (1 + ε - t a) * aux_sym_6129 L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) aux_sym_5959 (abs_nonneg _) e0.le)
  have aux_sym_9517 : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_9517 aux_sym_2105.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : AuxStruct54} (c : AuxStruct68 D)
lemma left : ∃ F : aux_sym_3583 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma aux_lem_31147 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem aux_sym_5811 (aux_sym_1335 : complexDef_17) (f : aux_sym_3583 D.n ℝ → ℂ) : D.aux_sym_8435 f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => aux_sym_1335 _ _ _ c.op.1 ((a.comp (fun v _ => (aux_sym_378 c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, aux_lem_31147 c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (aux_lem_31147 c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (aux_sym_378 F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
include hc ce
lemma aux_sym_165 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : linearMapComplexDef_32 _ (c.B *ᵥ v) ∈ Lie.aux_decl_65 D.L D.y₀ ∧
    c.pt v = Lie.AuxNs3026 D.L D.y₀ (linearMapComplexDef_32 _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := aux_sym_187 hc ce aux_mem_lem_1004 (c.bij.1 v h).1
  rw [← aux_lem_31147 c h, e2, Lie.aux_sym_6817, aux_eq_lem_7149]
  exact ⟨hb, e1⟩
lemma aux_sym_5885 {v : Fin c.N → ℂ} (h : linearMapComplexDef_32 _ (c.B *ᵥ v) ∈ Lie.aux_decl_65 D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ aux_mem_lem_1004).2.2 _ h).1.trans (aux_sym_4368 (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact eq_of_complex_lem_819 D.mem _)).2)) ▸ m.1

theorem norm_lem_2 : aux_sym_5412 c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, aux_sym_7579, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (aux_sym_165 c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (aux_sym_165 c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(aux_sym_165 c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem aux_sym_6549 (fr : Lie.auxDef_12162) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := aux_sym_9054 D.mem fr
  obtain ⟨r, aux_sym_6612, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (aux_sym_5885 c hc ce (by
    rw [mulVec_zero, map_zero]
    exact aux_mem_lem_2439 D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := aux_sym_5885 c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (aux_sym_165 c hc ce m).1 ε e0 ?_
    rw [← (aux_sym_165 c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have aux_sym_1112 : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 aux_sym_1112 (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem aux_sym_5608 (aux_sym_1335 : complexDef_17) (aux_sym_3657 : complexDerivNormDef_19) : aux_sym_10665.complexNormDef_28 := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce aux_sym_1335 D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (norm_lem_2 c hc ce).aux_sym_6637 aux_sym_3657 c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((aux_sym_378 F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem aux_lem_87 (fr : Lie.auxDef_12162) (aux_sym_1335 : complexDef_17) : auxDef_229 := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := aux_sym_6549 c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ aux_sym_5412 c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, aux_sym_5412.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.aux_decl_81 c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => aux_sym_378 (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (aux_sym_5412.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, aux_sym_5811 c aux_sym_1335⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (aux_sym_5811 c aux_sym_1335 fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((aux_sym_5412.const C).mul (((aux_sym_5412.const 1).add (norm_lem_2 c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end aux_sym_6671.aux_sym_298.aux_sym_3719
