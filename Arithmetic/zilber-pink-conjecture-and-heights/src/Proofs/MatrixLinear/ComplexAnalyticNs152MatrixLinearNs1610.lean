import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582
import Proofs.ComplexAnalytic.PolynomialRingsNs1498TotDegExists
import Proofs.MatrixLinear.PolynomialRingsNs1000Mid
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.Z.ComplexAnalyticNs152
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura PureShimura.H PureShimura.Z PureShimura.Z.PolynomialRingsNs1498
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def MatrixLinearNs1610 (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem MatrixLinearNs1610.const (a : ℂ) : MatrixLinearNs1610 (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem MatrixLinearNs1610.polynomialRingsDef_42 (j : Fin N) : MatrixLinearNs1610 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem MatrixLinearNs1610.mono (h : MatrixLinearNs1610 d f) (l : d ≤ d') : MatrixLinearNs1610 d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem MatrixLinearNs1610.add : MatrixLinearNs1610 d f → MatrixLinearNs1610 d g → MatrixLinearNs1610 d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem MatrixLinearNs1610.mul : MatrixLinearNs1610 d f → MatrixLinearNs1610 d' g → MatrixLinearNs1610 (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem MatrixLinearNs1610.core_arithmetic_prop_lem_8 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, MatrixLinearNs1610 d (f j)) : MatrixLinearNs1610 d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem MatrixLinearNs1610.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, MatrixLinearNs1610 d (f j)) :
    MatrixLinearNs1610 (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def MatrixLinearNs1644 (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, MatrixLinearNs1610 d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem MatrixLinearNs1644.const (a : Matrix κ κ ℂ) : MatrixLinearNs1644 (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem MatrixLinearNs1644.add (h : MatrixLinearNs1644 d M) (h' : MatrixLinearNs1644 d M') : MatrixLinearNs1644 d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem MatrixLinearNs1644.mul (h : MatrixLinearNs1644 d M) (h' : MatrixLinearNs1644 d' M') : MatrixLinearNs1644 (d + d') fun v => M v * M' v := fun i j => .core_arithmetic_prop_lem_8 _ fun k => (h i k).mul (h' k j)
theorem MatrixLinearNs1644.det (h : MatrixLinearNs1644 d M) : MatrixLinearNs1610 (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .core_arithmetic_prop_lem_8 _ fun σ => ((MatrixLinearNs1610.const (d := 0) _).mul (.sum_prod_mem_of_mvpoly_poly_lem _ fun k => h (σ k) k)).mono (zero_add _).le
theorem MatrixLinearNs1610.convex_measure_mem_lem_12 (h : MatrixLinearNs1610 d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem card_le_of_matrix_lem_2 {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, MatrixLinearNs1610 d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.convex_measure_mem_lem_12 c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem core_arithmetic_le_lem_4914 {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
  have k : 2 * (x + 2) ^ 2 + 2 ≤ 2 ^ (x + 1 + 3) := by
    clear h
    induction x with
    | zero => norm_num
    | succ x ih => rw [show 2 ^ (x + 1 + 1 + 3) = 2 ^ (x + 1 + 3) * 2 from pow_succ _ _]; generalize 2 ^ (x + 1 + 3) = y at ih; nlinarith [Nat.zero_le (x * x)]
  refine (((ack_ack_lt_ack_max_add_two 3 3 (x + 1)).le.trans (ack_succ_right_le_ack_succ_left 5 x)).trans' ?_)
  have := Nat.pow_le_pow_right two_pos k
  have p : 0 < 2 ^ (2 * (x + 2) ^ 2) := by positivity
  have q : 0 < (x + 2) ^ 2 := by positivity
  rw [pow_add] at this
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)]
  omega
end

theorem exp_le_lem_612 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem matrix_linear_exists_lem_1014 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (g : CoreArithmeticNs1920 D.n ℂ) : ∃ f, MatrixLinearNs1610 (D.n * 2) f ∧ ∀ y ∈ D.X, D.detDef_26 g y = f (c.cd y) := by
  have a : MatrixLinearNs1644 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .core_arithmetic_prop_lem_8 _ fun k => MatrixLinearNs1610.mul (d := 1) (d' := 0) (.core_arithmetic_prop_lem_8 _ fun l => MatrixLinearNs1610.mul (d := 0) (d' := 1) (.const _) (.polynomialRingsDef_42 l)) (.const _)
  have b : MatrixLinearNs1644 2 fun v => D.e2 (c.B *ᵥ v) := ((MatrixLinearNs1644.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact MatrixLinearNs1610.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((MatrixLinearNs1644.const (d := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g)).mul b).mul (MatrixLinearNs1644.const (d := 0) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add
    (.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem MatrixLinearStruct10 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → CoreArithmeticNs1920 D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.detDef_26 (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.detDef_26 (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.detDef_26 (g a) x).symm.trans (congrFun z _))
  have n := exp_le_lem_612 c
  refine core_arithmetic_le_lem_4914 ((card_le_of_matrix_lem_2 (fun x : W => c.cd x) l fun a => (matrix_linear_exists_lem_1014 c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem artin_galois_le_lem_80 (N i : ℕ) : ∀ b, coreArithmeticDef_42 N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [coreArithmeticDef_42]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [coreArithmeticDef_42, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem analytic_norm_le_lem (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) p (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : LinearRecurrenceNs138 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, MatrixLinearNs84 A i (fun w => z w j - z p j) p x) →
        MatrixLinearNs84 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, artin_galois_le_lem_80 N i 1, fun s A p z r B x hA hz abelianHeightsDef_526 r1 WittSubspaceNs1172 x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ abelianHeightsDef_526.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) abelianHeightsDef_526 r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (submoduleAbsDef_2 hK hA hz abelianHeightsDef_526 a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem IsMvpolyPolyCardExistsPred10 {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (MatrixLinearNs36 s i) * 2 ≤ A 2 (s + i + n) := by
  refine (core_arithmetic_le_lem_4914 ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (MatrixLinearNs36 s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : PolynomialRingsNs280} {U y₁ y₂} (h : D.ArtinGaloisNs1668 U y₁) (m : y₂ ∈ D.submoduleAbsDef U y₁) : D.ArtinGaloisNs1668 U y₂ ∧ D.submoduleAbsDef U y₁ = D.submoduleAbsDef U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.matrix_linear_eq_lem_7480, add_mulVec]
    exact add_mem (L.matrix_linear_iff_lem_510 h.2.1 _ m.2 _ (L.submodule_iff_lem_144 e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (matrixLinearDef_666 U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem matrix_linear_eq_lem_6404 (cn : IsDiffAbsExistsPred) : IsSumEventuallyPred6 := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := tot_deg_exists_lem_12 c
  obtain ⟨ρ, g, g1, g2⟩ := sum_mem_lem_2002 c (W := D.submoduleAbsDef U y₀) fun _ => And.left
  refine ⟨ρ, MatrixLinearStruct10 c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, combinatoricsGraphDef_120⟩ := move hU₀ m₁
  rw [combinatoricsGraphDef_120] at g1 g2 ⊢
  have artin_galois_prop_lem_1672 := PolynomialRingsNs1000.matrix_det_eq_lem_218
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, matrix_linear_eq_lem_8048⟩ := analytic_norm_le_lem i c.N
  have pa : ∀ (P : CombinatoricsGraphNs8 c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, abelianHeightsDef_526, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, WittSubspaceNs1172, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have SchemesCurvesNs650 : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := IsMvpolyPolyCardExistsPred10 (exp_le_lem_612 c) hn (s := s)
  generalize hk : Fintype.card (MatrixLinearNs36 s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / matrixMatrixDef_4 D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, mvpoly_poly_tot_deg_exists_lem_18, tt, rfl, absDef_436⟩ := PolynomialRingsNs1000.mid D U y₁ hU y hy
  refine ⟨t, mvpoly_poly_tot_deg_exists_lem_18, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1) x hx _ (PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : CoreArithmeticNs1920 ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, PolynomialRingsNs1000.matrix_eq_lem_1016 tt, mul_one, hM a _ (absDef_436 x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have MatrixLinearNs328 : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨ideal_zmod_eventually_lem, -, mvpolyPolyDef_950⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (PolynomialRingsNs1000.matrix_eq_lem_1016 tt), PolynomialRingsNs1000.matrix_eq_lem_1016 tt, mul_one] at mvpolyPolyDef_950
  have IsCoreArithmeticExistsPred468 : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => ideal_zmod_eventually_lem (h y₁ ⟨hU.1, by simp⟩)
  have h_eq_hyp_9182 := e ▸ (c.bij.2 _ hy.1).1
  have core_arithmetic_eq_lem_15176 := (artin_galois_prop_lem_1672 D c t mvpoly_poly_tot_deg_exists_lem_18 _ h_eq_hyp_9182).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have h_eq_hyp_330 := hz.continuousAt.eventually (c.op.1.mem_nhds h_eq_hyp_9182)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.detDef_26 (t.map ofReal) y₁ = κ at ideal_zmod_eventually_lem mvpolyPolyDef_950
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → LinearRecurrenceNs138 c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have PolynomialRingsNs2238 : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact CoreArithmeticNs3954 a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans SchemesCurvesNs650⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (artin_galois_prop_lem_1672 D c t mvpoly_poly_tot_deg_exists_lem_18 v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ideal_zmod_eventually_lem), ← hκ, q0 _ hU.1]
    exact ncard_supp_eq_zero_of_lin_indep_lem (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at PolynomialRingsNs2238 hj
  have := det_card_le_of_matrix_sum_lem (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := polynomial_rings_eq_lem_4394 c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp core_arithmetic_eq_lem_15176).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self ideal_zmod_eventually_lem]) (fun μ => by
      rw [polynomial_rings_eq_lem_4394]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (h_eq_hyp_330.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((PolynomialRingsNs2238 (σ μ) _ (mem_ball_self abelianHeightsDef_526)).1.comp_of_eq core_arithmetic_eq_lem_15176 rfl :)) ((ev.and h_eq_hyp_330).mono fun u m μ => by
      have a1 := absDef_436 _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [polynomial_rings_eq_lem_4394, Fintype.sum_sum_type]
      simp only [CoreArithmeticNs3954, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (matrix_linear_eq_lem_8048 s A w _ r _ x hA core_arithmetic_eq_lem_15176 abelianHeightsDef_526 r1 (SchemesCurvesNs650.trans' WittSubspaceNs1172) x1) _ (fun v m => (PolynomialRingsNs2238 _ v m).1)
        (fun v m => (PolynomialRingsNs2238 _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this MatrixLinearNs328 mvpolyPolyDef_950 (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 ideal_zmod_eventually_lem) IsCoreArithmeticExistsPred468

end PureShimuraBounds.Z.ComplexAnalyticNs152
