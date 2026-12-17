import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.MvPolynomial.MvpolyMatrixDetLe41
import Proofs.Matrix.MatrixSubmoduleNorm
import Proofs.Matrix.MatrixDetLinearMap18

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.Z.AuxNs5188
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671 aux_sym_6671.H aux_sym_6671.Z aux_sym_6671.Z.aux_sym_6867
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def aux_sym_6279 (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem aux_sym_6279.const (a : ℂ) : aux_sym_6279 (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem aux_sym_6279.aux_sym_353 (j : Fin N) : aux_sym_6279 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem aux_sym_6279.mono (h : aux_sym_6279 d f) (l : d ≤ d') : aux_sym_6279 d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem aux_sym_6279.add : aux_sym_6279 d f → aux_sym_6279 d g → aux_sym_6279 d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem aux_sym_6279.mul : aux_sym_6279 d f → aux_sym_6279 d' g → aux_sym_6279 (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem aux_sym_6279.aux_sym_39 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, aux_sym_6279 d (f j)) : aux_sym_6279 d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem aux_sym_6279.aux_decl_100 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, aux_sym_6279 d (f j)) :
    aux_sym_6279 (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def aux_sym_6412 (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, aux_sym_6279 d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem aux_sym_6412.const (a : Matrix κ κ ℂ) : aux_sym_6412 (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem aux_sym_6412.add (h : aux_sym_6412 d M) (h' : aux_sym_6412 d M') : aux_sym_6412 d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem aux_sym_6412.mul (h : aux_sym_6412 d M) (h' : aux_sym_6412 d' M') : aux_sym_6412 (d + d') fun v => M v * M' v := fun i j => .aux_sym_39 _ fun k => (h i k).mul (h' k j)
theorem aux_sym_6412.det (h : aux_sym_6412 d M) : aux_sym_6279 (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .aux_sym_39 _ fun σ => ((aux_sym_6279.const (d := 0) _).mul (.aux_decl_100 _ fun k => h (σ k) k)).mono (zero_add _).le
theorem aux_sym_6279.aux_sym_208 (h : aux_sym_6279 d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem aux_lem_451 {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, aux_sym_6279 d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.aux_sym_208 c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem aux_le_lem_7631 {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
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

theorem aux_sym_9794 {D : AuxStruct54} (c : AuxStruct68 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem eq_of_complex_lem_747 {D : AuxStruct54} (c : AuxStruct68 D) (g : aux_sym_5046 D.n ℂ) : ∃ f, aux_sym_6279 (D.n * 2) f ∧ ∀ y ∈ D.X, D.aux_sym_9256 g y = f (c.cd y) := by
  have a : aux_sym_6412 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .aux_sym_39 _ fun k => aux_sym_6279.mul (d := 1) (d' := 0) (.aux_sym_39 _ fun l => aux_sym_6279.mul (d := 0) (d' := 1) (.const _) (.aux_sym_353 l)) (.const _)
  have b : aux_sym_6412 2 fun v => D.e2 (c.B *ᵥ v) := ((aux_sym_6412.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact aux_sym_6279.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((aux_sym_6412.const (d := 0) (D.aux_sym_68 D.y₀ * g)).mul b).mul (aux_sym_6412.const (d := 0) (D.aux_sym_68 D.y₀))).add
    (.const (1 - D.aux_sym_68 D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem aux_decl_210 {D : AuxStruct54} (c : AuxStruct68 D) {W : Set (aux_sym_3583 D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → aux_sym_5046 D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.aux_sym_9256 (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.aux_sym_9256 (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.aux_sym_9256 (g a) x).symm.trans (congrFun z _))
  have n := aux_sym_9794 c
  refine aux_le_lem_7631 ((aux_lem_451 (fun x : W => c.cd x) l fun a => (eq_of_complex_lem_747 c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem aux_le_lem_273 (N i : ℕ) : ∀ b, aux_sym_173 N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [aux_sym_173]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [aux_sym_173, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem complex_analytic_le_lem_2 (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) p (z : aux_sym_8737 s → aux_sym_8737 N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : aux_sym_8737 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, AuxNs251 A i (fun w => z w j - z p j) p x) →
        AuxNs251 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, aux_le_lem_273 N i 1, fun s A p z r B x hA hz aux_sym_6612 r1 aux_sym_10729 x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ aux_sym_6612.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) aux_sym_6612 r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (aux_decl_233 hK hA hz aux_sym_6612 a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem aux_sym_2926 {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (AuxNs133 s i) * 2 ≤ A 2 (s + i + n) := by
  refine (aux_le_lem_7631 ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (AuxNs133 s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : AuxStruct54} {U y₁ y₂} (h : D.aux_sym_5787 U y₁) (m : y₂ ∈ D.aux_sym_179 U y₁) : D.aux_sym_5787 U y₂ ∧ D.aux_sym_179 U y₁ = D.aux_sym_179 U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.aux_sym_5935, add_mulVec]
    exact add_mem (L.aux_lem_13239 h.2.1 _ m.2 _ (L.aux_sym_7515 e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (aux_sym_4713 U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem aux_lem_15109 (cn : auxDef_10560) : complexAnalyticEventuallyDef_8 := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := mvpoly_complex_le_lem_12 c
  obtain ⟨ρ, g, g1, g2⟩ := complex_sum_eq_zero_lem_7 c (W := D.aux_sym_179 U y₀) fun _ => And.left
  refine ⟨ρ, aux_decl_210 c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, aux_sym_1384⟩ := move hU₀ m₁
  rw [aux_sym_1384] at g1 g2 ⊢
  have aux_sym_5811 := aux_sym_4567.aux_sym_7148
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, aux_sym_6384⟩ := complex_analytic_le_lem_2 i c.N
  have pa : ∀ (P : aux_sym_123 c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, aux_sym_6612, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, aux_sym_10729, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have aux_sym_7296 : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := aux_sym_2926 (aux_sym_9794 c) hn (s := s)
  generalize hk : Fintype.card (AuxNs133 s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / aux_decl_156 D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, aux_sym_5026, tt, rfl, aux_sym_8248⟩ := aux_sym_4567.mid D U y₁ hU y hy
  refine ⟨t, aux_sym_5026, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (aux_sym_4567.aux_lem_24750 aux_sym_5026.1) x hx _ (aux_sym_4567.aux_lem_4067 aux_sym_5026 hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : aux_sym_5046 ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, aux_sym_4567.aux_eq_lem_5421 tt, mul_one, hM a _ (aux_sym_8248 x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have aux_sym_1090 : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨aux_sym_3336, -, aux_sym_7167⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (aux_sym_4567.aux_eq_lem_5421 tt), aux_sym_4567.aux_eq_lem_5421 tt, mul_one] at aux_sym_7167
  have aux_sym_9724 : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => aux_sym_3336 (h y₁ ⟨hU.1, by simp⟩)
  have h_step_52603 := e ▸ (c.bij.2 _ hy.1).1
  have aux_sym_6589 := (aux_sym_5811 D c t aux_sym_5026 _ h_step_52603).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have h_step_2110 := hz.continuousAt.eventually (c.op.1.mem_nhds h_step_52603)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.aux_sym_9256 (t.map ofReal) y₁ = κ at aux_sym_3336 aux_sym_7167
  obtain ⟨G, aux_sym_10825, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → aux_sym_8737 c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have aux_sym_10526 : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact aux_sym_10825 a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans aux_sym_7296⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (aux_sym_5811 D c t aux_sym_5026 v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 aux_sym_3336), ← hκ, q0 _ hU.1]
    exact aux_decl_202 (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at aux_sym_10526 hj
  have := det_norm_le_of_matrix_lem_3 (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := aux_sym_6674 c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp aux_sym_6589).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self aux_sym_3336]) (fun μ => by
      rw [aux_sym_6674]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (h_step_2110.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((aux_sym_10526 (σ μ) _ (mem_ball_self aux_sym_6612)).1.comp_of_eq aux_sym_6589 rfl :)) ((ev.and h_step_2110).mono fun u m μ => by
      have a1 := aux_sym_8248 _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [aux_sym_6674, Fintype.sum_sum_type]
      simp only [aux_sym_10825, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (aux_sym_6384 s A w _ r _ x hA aux_sym_6589 aux_sym_6612 r1 (aux_sym_7296.trans' aux_sym_10729) x1) _ (fun v m => (aux_sym_10526 _ v m).1)
        (fun v m => (aux_sym_10526 _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this aux_sym_1090 aux_sym_7167 (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 aux_sym_3336) aux_sym_9724

end aux_sym_4729.Z.AuxNs5188
