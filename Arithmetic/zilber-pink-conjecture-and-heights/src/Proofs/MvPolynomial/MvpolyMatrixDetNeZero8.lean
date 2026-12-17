import Proofs.MvPolynomial.MvpolyMatrixDetNeZero12
import Proofs.Matrix.MatrixComplexFilter18
set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex Filter Topology Metric aux_sym_6671
open aux_sym_9078.aux_sym_5475 (matrixDef_329 AuxNs1017 AuxNs1096)
open aux_sym_6671.aux_sym_298 hiding AuxNs2909 AuxNs4271
open aux_sym_6671.aux_sym_10665 (aux_sym_364)
variable {D : AuxStruct54} {c : AuxStruct68 D} {M : ℕ} {a : D.aux_sym_5807 M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem mvpoly_det_ne_zero_lem (aux_sym_1837 : aux_sym_10665.complexDef_430) (aux_sym_5355 : auxDef_229) (aux_sym_3870 : complexDef_385) {ρ aux_sym_4952 aux_sym_2464} (aux_sym_6690 : AuxNs2921 c M a ρ aux_sym_4952 aux_sym_2464)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → aux_sym_5046 D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), matrixDef_329 ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.aux_sym_68 (c.pt v)) * G v * D.aux_sym_68 D.y₀ = 0 ∧ ∀ γ, G (a γ v) = aux_sym_364 D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => aux_sym_519 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) Q' ≠ 0 ∧
        aux_sym_519 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) Q * (MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, aux_sym_1508, -, aux_sym_5811⟩ := aux_sym_5355 D c
  have aux_sym_861 := fun v aux_sym_6589 => (c.bij.1 v aux_sym_6589).1
  have aux_sym_5420 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((aux_sym_5811 _).1 ((hH F).1 h).1).congr c.op.1 fun v aux_sym_6589 => congrArg F (c.bij.1 v aux_sym_6589).2
  have up : ∀ φ ∈ D.aux_sym_4913, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (aux_sym_9876 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.AuxStruct153 M w φ → aux_sym_5206 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v aux_sym_6589 =>
    (congrArg φ (aux_sym_6690.aux_sym_283 γ aux_sym_6589)).trans (h.2 _ γ.2 _ (aux_sym_861 v aux_sym_6589))⟩
  obtain ⟨k₀, aux_sym_5270, full⟩ := hB.full
  have f2 : ∀ {w F}, aux_sym_5206 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(aux_sym_6690.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v aux_sym_6589 n => ?_⟩
    rw [← aux_sym_2832.aux_sym_5475.aux_lem_5346 aux_sym_1323, ← congrArg F (c.bij.1 v aux_sym_6589).2, aux_sym_1492 _ (aux_sym_861 v aux_sym_6589)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have h_step_4978 : ∀ k, D.AuxStruct153 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_step_50529 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (h_step_4978 k)).2
  have h_step_49861 := fun k => (f1 (h_step_4978 k)).1
  have aux_sym_3336 : ∀ γ : D.aux_sym_5807 M, ∀ v ∈ c.Ω, D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ≠ 0 := fun γ v aux_sym_6589 z => hB.model.ne _ (aux_sym_861 _ (h₁ γ v aux_sym_6589).1)
    (funext fun k => (h_step_50529 k γ v aux_sym_6589).trans (by rw [z, zero_pow aux_sym_5270.ne', zero_mul]; rfl))
  obtain ⟨j, aux_sym_5986, g1, g2, aux_sym_8244⟩ := ((tendsto_id.const_mul_atTop' aux_sym_5270).eventually (aux_sym_1837 D M hM h3 _ (aux_sym_861 _ hv1))).exists
  have aux_sym_10718 : ∀ γ, ∀ v ∈ c.Ω, aux_sym_5986 (c.pt (a γ v)) = D.aux_sym_9256 (aux_sym_364 D γ.1) (c.pt v) ^ (k₀ * j) • (aux_sym_364 D γ.1 * aux_sym_5986 (c.pt v)) :=
    fun γ v aux_sym_6589 => (congrArg aux_sym_5986 (aux_sym_6690.aux_sym_283 γ aux_sym_6589)).trans ((aux_sym_8244 _ (aux_sym_861 v aux_sym_6589)).2 _ γ.2)
  have mG : AuxNs1096 𝓗 fun v => aux_sym_5986 (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨aux_sym_9497, aux_sym_7538, aux_sym_8790⟩ : ∃ aux_sym_9497, aux_sym_5206 a 𝓗 ((c.N + 1) * k₀ + 1) aux_sym_9497 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      aux_sym_9497 v = θ (c.pt v) c₀ ^ (c.N + 1) * (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (aux_sym_3870 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_step_4978 _), fun v aux_sym_6589 n => by
      rw [(c.bij.1 v aux_sym_6589).2]
      exact det_lem_38 (aux_sym_5420 _ (h_step_49861 c₀) v aux_sym_6589) (fun k => aux_sym_5420 _ (h_step_49861 (f k)) v aux_sym_6589) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  obtain ⟨h, w, aux_sym_10434, aux_sym_8600⟩ : ∃ h w, aux_sym_5206 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (aux_sym_5986 (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * aux_sym_9497 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (aux_sym_5206 a 𝓗 · _) (by ring))
      (((aux_sym_5206.det mG aux_sym_10718).mul (f1 (h_step_4978 c₀))).mul (aux_sym_7538.pow (k' + 1))), fun _ => rfl⟩
  clear f1 h_step_4978 full hH aux_sym_5811 up aux_sym_1837 aux_sym_5355 aux_sym_3870
  obtain ⟨𝓠, le, aux_sym_1323, aux_sym_1492⟩ := aux_sym_4111 c.op.1 aux_sym_5420 aux_sym_1508 aux_sym_10434.1
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := mem_of_det_subalgebra_lem (j := j) (G := fun v => aux_sym_5986 (c.pt v)) (fun φ x => (aux_sym_1323 φ x).2.1) aux_sym_1492 (le (h_step_49861 c₀))
    (fun k => le (h_step_49861 (f k))) (fun i l => le (mG i l)) (le aux_sym_7538.1) aux_sym_8600 aux_sym_8790
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (aux_sym_8600 v ▸ n))
  have aux_sym_6544 : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (aux_sym_5986 (c.pt v)).det ≠ 0) ∧
      IsUnit (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • aux_sym_5986 (c.pt v)).det := fun v aux_sym_6589 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [aux_sym_8600, aux_sym_8790 v aux_sym_6589 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have aux_sym_1654 : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • aux_sym_5986 (c.pt (a γ y)) = aux_sym_364 D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • aux_sym_5986 (c.pt y) :=
    fun γ y hy => by
      rw [aux_sym_10718 γ y hy, h_step_50529 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (aux_sym_3336 γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • aux_sym_5986 (c.pt v), h, fun i l v aux_sym_6589 =>
    ((aux_sym_5420 _ (pow_mem (h_step_49861 c₀) j) v aux_sym_6589.1).inv (pow_ne_zero j aux_sym_6589.2)).mul (aux_sym_5420 _ (mG i l) v aux_sym_6589.1), aux_sym_5420 _ aux_sym_10434.1,
    fun v aux_sym_6589 => ⟨by rw [mul_smul_comm, smul_mul_assoc, (aux_sym_8244 _ (aux_sym_861 v aux_sym_6589)).1, smul_zero], (aux_sym_1654 · v aux_sym_6589)⟩, fun x y => ?_,
    fun v aux_sym_6589 n => (aux_sym_6544 v aux_sym_6589 n).2, fun k i l => ?_⟩
  · rw [aux_sym_8600, aux_sym_8790 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, aux_sym_8653⟩ := aux_sym_1323 _ (aux_sym_9946 k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ aux_sym_10434.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ aux_sym_10434.aux_sym_373 mF aux_sym_8653 fun γ v aux_sym_6589 n => by
    have n' : h (a γ v) ≠ 0 := (aux_sym_10434.2 γ v aux_sym_6589).trans_ne (mul_ne_zero (pow_ne_zero _ (aux_sym_3336 γ v aux_sym_6589)) n)
    have k := fun u hu z => And.intro (aux_sym_6544 u hu z).2.1 (And.intro (aux_sym_6544 u hu z).2.2
      (And.intro (fun k => (aux_sym_1323 _ (m1 k)).1 u hu z) fun i l => (aux_sym_1323 _ (aux_sym_1112 i l)).1 u hu z))
    refine ⟨(h₁ γ v aux_sym_6589).1, n', congrFun (congrFun (eq_of_det_complex_lem_8 (z := aux_sym_364 D γ.1) (h₁ γ v aux_sym_6589).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ aux_sym_6589 n, k _ (h₁ γ v aux_sym_6589).1 n'])
      (mem_of_superset (c.op.1.mem_nhds aux_sym_6589) fun y hy => ⟨aux_sym_1654 γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [h_step_50529 _ γ y hy, h_step_50529 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (aux_sym_3336 γ y hy))])
  refine ⟨Q, Q', fun v aux_sym_6589 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v aux_sym_6589 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v aux_sym_6589 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v aux_sym_6589 (n1 v n), mul_left_comm, ← p2 v aux_sym_6589 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← aux_sym_8653 v aux_sym_6589 n, pow_succ, mul_assoc]

theorem complex_deriv_ne_zero_lem_12 (ch : N.aux_sym_8136) (aut : N.auxDef_11238) (aux_sym_1837 : aux_sym_10665.complexDef_430) (aux_sym_5355 : auxDef_229) (aux_sym_3870 : complexDef_385) : auxDef_10322 fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯 (U : aux_sym_298.AuxNs2909 g (Option κ)) P c₀ (f : aux_sym_298.aux_sym_6959 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    aux_sym_298.mvpolyIdealComplexDef_7 U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = aux_sym_9078.F.aux_sym_138 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : aux_sym_298.AuxNs4271 U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.aux_sym_5986 (aux_sym_298.auxDef_2809 γ v) = aux_sym_298.aux_sym_2041 ℂ γ * C.aux_sym_5986 v := by
  intro D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.aux_sym_8917 1 (one_mem _)
  obtain ⟨G, h, a1, a3, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := mvpoly_det_ne_zero_lem aux_sym_1837 aux_sym_5355 aux_sym_3870 aux_sym_6690
    (fun γ v aux_sym_6589 => ⟨((h₁ v aux_sym_6589).2 γ).1, ((h₁ v aux_sym_6589).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have aux_sym_1377 : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v aux_sym_6589 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds aux_sym_6589)
      fun y hy => (hU y hy).2 (f k))) w).trans (complex_deriv_eq_lem_10 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have aux_sym_2324 : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (aux_sym_211 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v aux_sym_6589 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.aux_sym_5420 v aux_sym_6589) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => aux_sym_1377 v aux_sym_6589 k w))
  have al : ∀ l, AuxNs1017 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (aux_sym_9447 aux_lem_24130 aux_lem_2800 aux_lem_29764 aux_lem_8461 aux_lem_29218 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v aux_sym_6589 => z.2 v aux_sym_6589.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (aux_sym_298.auxDef_2809 γ v) = aux_sym_298.aux_sym_2041 ℂ γ * G v := fun γ v aux_sym_6589 => by
    rw [aux_eq_lem_5262 γ (sub v aux_sym_6589)]
    exact ((aux_sym_8407 v (sub v aux_sym_6589)).2 γ).trans (congrArg (fun z : aux_sym_5046 D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (aux_sym_6690.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v aux_sym_6589 => a1 i l v ⟨sub v aux_sym_6589, (hU v aux_sym_6589).1⟩,
    fun γ _ v aux_sym_6589 => ⟨1, one_ne_zero, (eq γ v aux_sym_6589).trans (one_smul _ _).symm⟩,
    fun v aux_sym_6589 => ?_, isOpen_iff_mem_nhds.2 fun v aux_sym_6589 => Filter.Eventually.and (U.isOpen.mem_nhds aux_sym_6589.1)
      ((a3 v (sub v aux_sym_6589.1)).continuousAt.eventually_ne aux_sym_6589.2), ⟨hv1, aux_sym_6691 (hU _ hv1).1 ((aux_sym_2324 _ hv1).1 inj)⟩, fun _ aux_sym_6589 => aux_sym_6589.1,
    fun v aux_sym_6589 => (aux_sym_2324 v aux_sym_6589.1).2 (aux_sym_5404 v (sub v aux_sym_6589.1) aux_sym_6589.2).1, analyticOnNhd_const,
    fun v aux_sym_6589 => ⟨one_ne_zero, (aux_sym_5404 v (sub v aux_sym_6589.1) aux_sym_6589.2).2.ne_zero⟩, fun k i l v aux_sym_6589 => (aux_sym_9087 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v aux_sym_6589.1) aux_sym_6589.2).1, fun v aux_sym_6589 z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (aux_sym_8407 v (sub v aux_sym_6589)).1
    have aux_sym_6589 := sub v aux_sym_6589
    change (1 - D.aux_sym_68 D.y₀) * aux_sym_2464.map (MvPolynomial.eval v) * G v * D.aux_sym_68 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(aux_sym_6690.2 v).2, ← c.co aux_sym_6589, mul_assoc, e, ← mul_assoc, aux_eq_zero_lem_422 ch aut (c.bij.1 v aux_sym_6589).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (complex_sum_eq_of_det_lem (aux_sym_5404 v (sub v aux_sym_6589.1) aux_sym_6589.2).1 (aux_sym_5404 v (sub v aux_sym_6589.1) aux_sym_6589.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (aux_sym_1377 v aux_sym_6589.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := aux_sym_9087 k i l
    obtain ⟨r1, -, r2, aux_sym_1252, -⟩ := aux_lem_18627 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, AuxNs1017 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v aux_sym_6589 => (congrArg _ ((hU v aux_sym_6589.1).2 k).symm).trans (z.2 v aux_sym_6589)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (aux_sym_1252 _ (r1 _ _ Q' ar) fun v aux_sym_6589 => (p v (sub v aux_sym_6589.1) aux_sym_6589.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v aux_sym_6589 => (congrArg _ (p v (sub v aux_sym_6589.1) aux_sym_6589.2).2.2).trans (z.2 v aux_sym_6589)⟩
end AuxNs1671.A
