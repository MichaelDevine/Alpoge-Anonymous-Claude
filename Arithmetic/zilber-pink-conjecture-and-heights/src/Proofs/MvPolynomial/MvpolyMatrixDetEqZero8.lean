import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.G
open Matrix Filter Topology aux_sym_6671.aux_sym_298 aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open MvPolynomial (eval rename)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

namespace MvpolyMatrixNs48
theorem eq_zero_of_det_complex_lem_2 {n : ℕ} {P A : aux_sym_5046 n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem aux_sym_140 {D : AuxStruct54} (ch : N.aux_sym_8136) (aut : N.auxDef_11238) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {G : aux_sym_5046 D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.aux_sym_68 y) * G * D.aux_sym_68 D.y₀ = 0) :
    D.aux_sym_68 D.y₀ * G⁻¹ * D.aux_sym_68 y = G⁻¹ * D.aux_sym_68 y ∧ D.aux_sym_68 y * G⁻¹⁻¹ * D.aux_sym_68 D.y₀ = G⁻¹⁻¹ * D.aux_sym_68 D.y₀ := by
  have a := aux_eq_zero_lem_422 ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ aux_sym_9507.aux_mem_lem_1004).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ aux_sym_9507.aux_mem_lem_1004).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := eq_zero_of_det_complex_lem_2 (A := E * G) (aux_sym_9507.aux_eq_lem_1629 D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.aux_sym_68 y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem aux_eq_lem_124 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (aux_sym_9078.F.aux_sym_138 θ c₀ y) Q := by
  rw [← aux_sym_2832.aux_sym_5475.aux_lem_5346 q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem aux_sym_4294 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : aux_sym_9078.F.AuxNs400 X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (auxDef_12943 θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ auxDef_12943 θ c₀ h y = z := by
  have r : ∀ y P, eval (auxDef_12943 θ c₀ h y) (rename some P) = eval (aux_sym_9078.F.aux_sym_138 θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (aux_eq_lem_124 (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((aux_eq_lem_124 (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have aux_sym_6438 : aux_sym_9078.F.aux_sym_138 θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (aux_sym_2832.aux_sym_5475.aux_lem_5346 q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) aux_sym_6438).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun aux_sym_6438 k
end MvpolyMatrixNs48

open MvpolyMatrixNs48 in
theorem aux_sym_7426 (ch : N.aux_sym_8136) (aut : N.auxDef_11238) (aux_sym_1837 : aux_sym_10665.complexDef_430) (aux_sym_5355 : auxDef_229) (aux_sym_3870 : complexDef_385) : AuxNs2885 := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, aux_sym_1508, -, aux_sym_5811⟩ := aux_sym_5355 D c
  have aux_sym_861 := fun v aux_sym_6589 => (c.bij.1 v aux_sym_6589).1
  obtain ⟨a, aux_sym_10896⟩ : ∃ a : D.aux_sym_5807 M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (aux_sym_47 γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = aux_sym_47 γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v aux_sym_6589 => by
    have := c.bij.2 _ (aux_sym_9507.aux_sym_9938 (aux_sym_9507.aux_lem_7335 γ.2) (aux_sym_861 v aux_sym_6589))
    rw [aux_sym_10896]
    exact ⟨this.1, this.2.1, (c.aux_sym_5811 _ (aux_sym_9507.aux_lem_7335 γ.2) v aux_sym_6589).differentiableAt⟩
  have aux_sym_5420 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((aux_sym_5811 _).1 ((hH F).1 h).1).congr c.op.1 fun v aux_sym_6589 => congrArg F (c.bij.1 v aux_sym_6589).2
  have up : ∀ φ ∈ D.aux_sym_4913, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (aux_sym_9876 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have h_step_49861 : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.aux_sym_5811 k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.aux_sym_4076 _ hy₁
  obtain ⟨f, inj⟩ := aux_sym_7565 hB (fun k => aux_sym_5420 _ (h_step_49861 k)) hv1 t0
  obtain ⟨k₀, aux_sym_5270, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.AuxStruct153 M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v aux_sym_6589 => by rw [(pa γ v aux_sym_6589).2.1]; exact h.2 _ γ.2 _ (aux_sym_861 v aux_sym_6589)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [aux_sym_10896, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, aux_sym_1323, fun v aux_sym_6589 => (congrArg F (c.bij.1 v aux_sym_6589).2).symm.trans (aux_sym_1492 _ (aux_sym_861 v aux_sym_6589))⟩
  have h_step_4978 : ∀ k, D.AuxStruct153 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_step_50529 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (h_step_4978 k)
  have aux_sym_3336 : ∀ γ : D.aux_sym_5807 M, ∀ v ∈ c.Ω, D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v aux_sym_6589 z =>
    hB.model.ne _ (aux_sym_861 _ (pa γ v aux_sym_6589).1) (funext fun k => (h_step_50529 k γ v aux_sym_6589).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, aux_sym_5986, g1, g2, aux_sym_8244⟩ := ((tendsto_id.const_mul_atTop' aux_sym_5270).eventually (aux_sym_1837 D M hM h3 _ hy₁)).exists
  have aux_sym_10718 : ∀ γ, ∀ v ∈ c.Ω, aux_sym_5986 (c.pt (a γ v)) = (D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀) ^ j • (aux_sym_364 D γ.1 * aux_sym_5986 (c.pt v)) :=
    fun γ v aux_sym_6589 => by rw [(pa γ v aux_sym_6589).2.1, ← pow_mul]; exact (aux_sym_8244 _ (aux_sym_861 v aux_sym_6589)).2 _ γ.2
  have mG : AuxNs1096 𝓗 fun v => aux_sym_5986 (c.pt v) := fun i l => up _ (g1 i l)
  have aux_sym_1289 : ∀ γ : D.aux_sym_5807 M, (aux_sym_364 D γ.1).det ^ 2 = 1 := fun γ => by
    rw [aux_sym_364, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have aux_sym_9032 : ∀ v k, aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have aux_sym_6817 : ∀ γ, ∀ v ∈ c.Ω, aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt (a γ v)) = aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v) := fun γ v aux_sym_6589 => funext fun k => by
    rw [aux_sym_9078.F.aux_sym_138, h_step_50529 _ γ v aux_sym_6589, h_step_50529 _ γ v aux_sym_6589, mul_div_mul_left _ _ (aux_sym_3336 γ v aux_sym_6589)]; rfl
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have aux_sym_7538 : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have aux_sym_5827 : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (aux_sym_7538 _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← aux_sym_5952])
  have aux_sym_3354 : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v aux_sym_6589 n => by
    rw [funext (hx k)]
    exact (aux_sym_5420 _ (h_step_49861 _) v aux_sym_6589).mul ((aux_sym_5420 _ (h_step_49861 _) v aux_sym_6589).inv n)
  obtain ⟨aux_sym_9497, aux_sym_5687, aux_sym_3329, aux_sym_8790⟩ : ∃ aux_sym_9497 ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, aux_sym_9497 (a γ v) = D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * aux_sym_9497 v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → aux_sym_9497 v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := aux_sym_3870 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_step_4978 _
    refine ⟨_, up _ this.1, f1 this, fun v aux_sym_6589 n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v aux_sym_6589).2]
    refine aux_lem_10752 _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := aux_sym_5420 _ (h_step_49861 c₀) v aux_sym_6589
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [aux_sym_5952]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (aux_sym_3354 _ v aux_sym_6589 n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem aux_sym_5687 k₀))
    fun γ v aux_sym_6589 => by
      simp only [Pi.mul_apply, Pi.pow_apply, aux_sym_10718 γ v aux_sym_6589, det_smul, det_mul, Fintype.card_fin, mul_pow, aux_sym_1289, aux_sym_3329 γ v aux_sym_6589]
      ring
  obtain ⟨w, hp, hw, h0, aux_sym_442, aux_sym_8600⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (aux_sym_5986 (c.pt v)).det ^ 2 * aux_sym_9497 v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v aux_sym_6589 => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v aux_sym_6589, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 aux_sym_3329 h_step_4978 f1 full
  have aux_sym_2211 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v aux_sym_6589 => by
      rw [← aux_sym_2832.aux_sym_5475.aux_lem_5346 hw]
      exact congrArg (eval · hp) (funext fun k => h_step_50529 k γ v aux_sym_6589)
  have aux_sym_10014 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v aux_sym_6589 n =>
    aux_sym_2211 γ v aux_sym_6589 ▸ mul_ne_zero (pow_ne_zero _ (aux_sym_3336 γ v aux_sym_6589)) n
  obtain ⟨𝓠, le, aux_sym_1323, aux_sym_1492⟩ := aux_sym_4111 c.op.1 aux_sym_5420 aux_sym_1508 aux_sym_442
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (auxDef_12943 θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, aux_sym_8653⟩ := (aux_sym_1323 _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF aux_sym_442) fun γ v aux_sym_6589 => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [aux_sym_2211 γ v aux_sym_6589, n]
      · rw [← aux_sym_8653 v aux_sym_6589 n, ← aux_sym_8653 _ (pa γ v aux_sym_6589).1 (aux_sym_10014 γ v aux_sym_6589 n), i γ v aux_sym_6589 n, aux_sym_2211 γ v aux_sym_6589, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v aux_sym_6589 n => ?_⟩
    have n0 := (h0 _ n).1
    have aux_sym_1252 := r2 v aux_sym_6589
    rw [Pi.mul_apply, ← aux_sym_8653 v aux_sym_6589 n, aux_eq_lem_124 n0 r1, mul_assoc, ← pow_succ, aux_eq_lem_124 n0 hw, mul_pow, pow_mul, mul_left_comm] at aux_sym_1252
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) Q * (eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) aux_sym_1252, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (aux_eq_lem_124 n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (aux_sym_5986 (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v aux_sym_6589 n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (aux_sym_8600 v aux_sym_6589 ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [aux_sym_8790 v aux_sym_6589 (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (h_step_49861 c₀)
  have m1 := le mG.det
  have aux_sym_1112 := le aux_sym_5687
  have aux_sym_4469 := le (prod_mem (t := T) fun i _ => h_step_49861 i)
  have aux_sym_9946 := aux_sym_1492 (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem aux_sym_1112 (k' + 1))) aux_sym_4469) fun v aux_sym_6589 _ => by
    simp only [aux_sym_8600 v aux_sym_6589, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → aux_sym_5046 D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • aux_sym_5986 (c.pt v) := ⟨_, rfl⟩
  have aux_sym_3185 : AuxNs1096 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact AuxNs1096.smul (pow_mem aux_sym_9946 j) fun i l => le (mG i l)
  have aux_sym_3888 : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (aux_sym_5986 (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have aux_sym_1186 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v aux_sym_6589 n =>
    (left_ne_zero_of_mul (aux_sym_3888 v n ▸ (n1 v aux_sym_6589 n).1)).isUnit
  have aux_sym_8362 := of_matrix_det_lem aux_sym_3185 (aux_sym_1492 _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem aux_sym_1112 (k' + 1)))
    (mul_mem m0 aux_sym_4469))) fun v aux_sym_6589 n => by
      simp only [aux_sym_8600 v aux_sym_6589, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, aux_sym_3888 v n]; ring)
  have aux_sym_4537 : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (h_step_49861 k)) aux_sym_9946
  have aux_sym_4723 : AuxNs1096 𝓠 J := fun k p => by
    simp only [aux_sym_5952]
    exact (aux_sym_1323 _ (aux_sym_4537 _)).2.1 _
  have aux_sym_6905 := of_matrix_det_lem aux_sym_4723 (aux_sym_1492 _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem aux_sym_1112 k'))
    (mul_mem m0 aux_sym_4469))) fun v aux_sym_6589 n => by
      simp only [aux_sym_8600 v aux_sym_6589, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← aux_sym_8790 v aux_sym_6589 (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have aux_sym_1718 : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact aux_sym_6905 p k
  have aux_sym_5355 : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => aux_sym_7538 φ v (X k v)]
    exact sum_mem_of_complex_finset_lem_26 _ fun p => mul_mem ((aux_sym_1323 _ m).2.1 _) (aux_sym_1718 k p)
  have aux_sym_8515 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v aux_sym_6589 n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds aux_sym_6589) e
    rw [← this.fderiv_eq, fderiv_comp v ((aux_sym_1323 _ m).1 _ (pa γ v aux_sym_6589).1 (aux_sym_10014 γ v aux_sym_6589 n)).differentiableAt (pa γ v aux_sym_6589).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v aux_sym_6589 n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← aux_sym_5827, ← aux_sym_5827]
      exact aux_sym_8515 γ v aux_sym_6589 n _ (aux_sym_4537 _) _ (fun y hy => by rw [← aux_sym_9032, ← aux_sym_9032, aux_sym_6817 γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v aux_sym_6589 n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v aux_sym_6589).1 (aux_sym_10014 γ v aux_sym_6589 n)).2, one_mulVec]
  have aux_sym_1403 : ∀ o, (fun v => auxDef_12943 θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact aux_sym_1492 (fun v => eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (aux_eq_lem_124 (h0 _ n).1 hw).symm
    · exact (funext fun v => aux_sym_9032 v k : (fun v => auxDef_12943 θ c₀ hp (c.pt v) (some k)) = x k) ▸ aux_sym_4537 k
  choose A hA using fun k o => poly _ (aux_sym_5355 k _ (aux_sym_1403 o)) fun γ v aux_sym_6589 n => by
    beta_reduce
    rw [iX γ v aux_sym_6589 n]
    exact aux_sym_8515 γ v aux_sym_6589 n _ (aux_sym_1403 o) _ (fun y hy => by simp only [auxDef_12943, aux_sym_6817 γ y hy]) _
  have aux_sym_8287 : ∀ k, AuxNs1096 𝓠 fun v => aux_sym_1133 ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    AuxNs1096.mul (f := fun v => aux_sym_1133 ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => aux_sym_5355 k _ (aux_sym_8362 p q)) aux_sym_3185
  choose B hB' using fun k p q => poly _ (aux_sym_8287 k p q) fun γ v aux_sym_6589 n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = aux_sym_364 D γ.1 * G y := fun y hy => by
      simp only [hG, aux_sym_10718 γ y hy, h_step_50529 c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (aux_sym_3336 γ y hy))]
    have e2 : aux_sym_1133 ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = aux_sym_1133 ℂ (fun v => (G v)⁻¹) v (X k v) * (aux_sym_364 D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v aux_sym_6589 n]
        exact (aux_sym_8515 γ v aux_sym_6589 n _ (aux_sym_8362 r s) (fun y => ((G y)⁻¹ * (aux_sym_364 D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (aux_sym_9078.aux_sym_5475.deriv_eq_of_matrix_linear_map_lem (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (aux_sym_364 D γ.1)⁻¹) (fun i l => ((aux_sym_1323 _ (aux_sym_8362 i l)).1 v aux_sym_6589 n).differentiableAt) _)
    beta_reduce
    rw [e1 v aux_sym_6589, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (aux_sym_1289 γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => aux_sym_5420 _ (h_step_49861 i), aux_sym_4294 hB.model hT hw h0,
    fun v aux_sym_6589 n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [aux_sym_9032]
      rw [fderiv_pi fun p => (aux_sym_3354 _ v1 hv1 t0).differentiableAt]
      exact funext fun k => aux_sym_5827 v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [aux_sym_8600 v1 hv1, aux_sym_8790 v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_140 ch aut (aux_sym_861 v aux_sym_6589) (aux_sym_1186 v aux_sym_6589 n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (aux_sym_8244 _ (aux_sym_861 v aux_sym_6589)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (aux_sym_1186 v aux_sym_6589 n)).ne_zero, fun p q => (aux_sym_1323 _ (aux_sym_8362 p q)).1 v aux_sym_6589 n, aux_sym_8407, aux_sym_6691,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (aux_sym_1323 _ (aux_sym_1718 k p)).1 v aux_sym_6589 n, fun o => hA k o v aux_sym_6589 n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v aux_sym_6589 n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (auxDef_12943 θ c₀ hp (c.pt v))) = aux_sym_1133 ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v aux_sym_6589 n).symm, mul_nonsing_inv_cancel_right _ _ (aux_sym_1186 v aux_sym_6589 n)]
    rfl

end aux_sym_6671.G
