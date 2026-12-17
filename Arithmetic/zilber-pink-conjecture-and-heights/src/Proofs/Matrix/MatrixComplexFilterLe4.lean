import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs2662
open Matrix Filter Topology Metric AuxNs383.aux_sym_4958
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_9938 aux_sym_324 aux_sym_10662 aux_sym_1428 aux_sym_8275 aux_sym_95)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

theorem aux_sym_10448 (n : ℕ) : ∃ m : ℕ, ∀ d ≤ n, Summable fun A : aux_sym_5046 d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : aux_sym_5046 d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  choose m h using fun d => aux_exists_lem_451 (fun (A : aux_sym_5046 d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨(Finset.range (n + 1)).sup m, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem aux_decl_379 {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : aux_sym_25 X a j μ t) {h : A → ℂ}
    {c k : ℕ} {u : G → ℝ} (hu : Summable u) (h1 : ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ) {D : ℝ} (aux_sym_1531 : 0 ≤ D)
    (hD : ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ (2 * c)) : ∃ B : ℝ, ∀ y ∈ X, ‖aux_sym_1793 a j k h y‖ * μ y ^ k ≤ B := by
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have aux_sym_1749 : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖aux_sym_4826 a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le aux_sym_1749 ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) aux_sym_1531)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, aux_sym_4826 a j k h γ (a δ x) = _ from K.aux_decl_3 k δ hx, norm_mul, norm_pow] at h3
  rw [← K.aux_sym_3790 δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem aux_decl_804 {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) {ι : Type} {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, D.aux_sym_8435 (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) {y} (hy : y ∈ D.X) {v} (e : D.pm D.y₀ *ᵥ v = v) :
    HasSum (fun i => W.aux_decl_266 D v (F i) y) (W.aux_decl_266 D v (fun y => ∑' i, F i y) y) := by
  obtain ⟨w, rfl⟩ : ∃ w, c.B *ᵥ w = v := e ▸ aux_sym_298.MatrixDetNs28.aux_decl_369 c L.aux_lem_25823 L.aux_lem_31058 v
  obtain ⟨r, aux_sym_6612, s, K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_10665.P.aux_sym_3679 c (c.bij.2 y hy).1
  obtain ⟨R, hR⟩ := aux_sym_5555.isBounded.exists_norm_le
  have p : ∀ z : ℂ, c.cd y + z • w ∈ ball (c.cd y) r →
      Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + z • c.B *ᵥ w) = c.pt (c.cd y + z • w) := fun z q => by
    rw [← (c.bij.2 y hy).2.2, ← mulVec_smul, ← mulVec_add, ← aux_sym_298.aux_sym_3719.aux_lem_31147 c (s q)]
    exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
      rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
        (c.bij.1 _ (s q)).1
  exact Complex.hasSum_deriv_of_summable_norm (U := {z : ℂ | c.cd y + z • w ∈ ball (c.cd y) r}) (hu.mul_right ((1 + R) ^ q))
    (fun i => (((aux_sym_10665.P.aux_sym_8271 c).1 (h i)).comp (f := fun z : ℂ => c.cd y + z • w) (by fun_prop) fun z m => s m).congr
      fun z m => congrArg (F i) (p z m)) (isOpen_ball.preimage (f := fun z : ℂ => c.cd y + z • w) (by fun_prop))
    (fun i z m => by
      rw [p z m]
      exact ((b i).2 _ (aux_sym_5336 (aux_sym_3657 m))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hR _ (aux_sym_3657 m))) q) (b i).1)) (by simpa using aux_sym_6612)

theorem aux_lem_12596 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : normDef_24 := fun n => by
  obtain ⟨m, aux_sym_10448⟩ := aux_sym_10448 n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b aux_sym_5653 => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) L.aux_lem_25823
  obtain ⟨u, hu, h1⟩ : ∃ u : D.aux_sym_5807 M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖aux_sym_47 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((aux_sym_10448 _ l).comp_injective (i := fun γ : D.aux_sym_5807 M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (aux_sym_95 _) (aux_sym_95 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (aux_lem_7335 γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(aux_sym_10665.aux_decl_156 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : aux_sym_25 D.X (fun γ : D.aux_sym_5807 M => aux_sym_47 γ.1) (fun γ => D.aux_sym_9256 (aux_sym_364 D γ.1)) (fun y => √(aux_sym_10665.aux_decl_156 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => aux_sym_9938 (aux_lem_7335 γ.2) u, fun y _ => aux_sym_324 y, fun γ δ y u => ⟨aux_sym_10662 _ _ y,
      (congrArg (D.aux_sym_9256 · y) (aux_sym_1428 γ.1 δ.1)).trans ((aux_sym_8275 cn (aux_lem_7335 δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (aux_sym_8275 cn (aux_lem_7335 γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, aux_sym_95 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, aux_sym_5432, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(aux_sym_10665.aux_decl_156 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(aux_sym_10665.aux_decl_156 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.aux_sym_5807 M, D.aux_sym_8435 (aux_sym_10665.aux_sym_120 D γ.1 k h) := fun γ => aux_sym_10665.P.aux_lem_2751 (aux_sym_10665.P.aux_mem_lem_2071 c (aux_lem_7335 γ.2) ⟨hh, C, a, b⟩).1
    (aux_sym_10665.P.mem_of_complex_lem_2 cn _).1 (fun y hy => (aux_sym_8275 cn (aux_lem_7335 γ.2) hy).1) k
  have aux_sym_2926 : ∀ γ : D.aux_sym_5807 M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖aux_sym_10665.aux_sym_120 D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ aux_sym_10665.P.aux_sym_4150)), fun y hy => by
      obtain ⟨aux_sym_6713, g1, -, g2, -⟩ := g y hy
      have aux_sym_5336 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (aux_sym_95 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (aux_sym_95 y)) m)))) aux_sym_5432))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one aux_sym_6713.le g1 two_ne_zero)) aux_sym_6713.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left aux_sym_5336 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := aux_decl_379 K hu h1 aux_sym_5432 hE
  exact ⟨⟨(aux_sym_10665.P.sum_mem_of_complex_norm_lem_2 c ho (hu.mul_left _) aux_sym_2926).1, fun γ i y hy => K.aux_decl_3 k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => aux_decl_804 c ho (hu.mul_left _) aux_sym_2926 hy e⟩

end aux_sym_6671.aux_sym_10278.AuxNs2662
