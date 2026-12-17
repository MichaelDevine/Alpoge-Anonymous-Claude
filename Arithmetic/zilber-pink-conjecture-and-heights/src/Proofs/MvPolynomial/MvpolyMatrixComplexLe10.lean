import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.Matrix.MatrixDetSubgroupNeZero3
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Topology.ComplexTendstoEventually4
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6561
open Matrix Complex aux_sym_6671 AuxNs1671 Filter
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)
open aux_sym_6671.aux_sym_10665.P (aux_sym_8275 aux_sym_10006)

theorem aux_sym_373 {ε J F A T G g C : ℝ} {j k : ℕ} (aux_sym_3336 : j ≠ 0) (ε0 : 0 < ε) (aux_sym_9461 : 0 ≤ J) (aux_sym_6713 : 0 ≤ g) (aux_sym_4746 : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have aux_sym_3759 : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one aux_sym_3759 n aux_sym_3336) (pow_nonneg aux_sym_3759 j) (by linarith))

theorem aux_decl_349 (x : AuxStruct44) (aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998) {D : AuxStruct54} {M k b r : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (aux_sym_9946 : 3 ∣ M) (aux_sym_8407 : 1 ≤ b)
    (h : aux_sym_2962.AuxStruct50 M k θ) : AuxNs399.aux_sym_4509 D θ (D.aux_sym_5807 M) 1 k b 1 := by
  obtain ⟨⟨𝒯, aux_sym_10261, one⟩, aux_sym_5270, aux_sym_4243, -, full⟩ := h
  have aux_sym_1524 : ∀ γ ∈ D.aux_sym_5807 M, aux_sym_6671.auxDef_4889 D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, θ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • θ y := fun γ u y v => funext fun i => (aux_sym_4243 i).2 γ u y v
  obtain ⟨C₀, c, aux_sym_8744, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, aux_sym_5270, (one_mem (aux_sym_10006 D)).1, fun i => (aux_sym_10261.aux_sym_5811 i).1⟩, fun δ u => ⟨aux_sym_1524 δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, aux_sym_4494, aux_sym_5928, H⟩ := aux_sym_3836 D M M0 aux_sym_9946
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.AuxNs3719) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * aux_decl_156 D y ^ k)) aux_sym_4494).2 fun a u => by
      obtain ⟨j, f, aux_sym_3336, aux_sym_5926, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(aux_sym_10006 D).pow_mem aux_sym_5926.1 k, fun γ g y v => by
        rw [Pi.pow_apply, aux_sym_5926.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := aux_sym_2902.AuxNs2664.aux_sym_4440 p
      obtain ⟨R, hR⟩ := a.aux_sym_1588.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.aux_sym_1588.2 m
      have aux_sym_6612 := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact aux_sym_373 aux_sym_3336.ne' ε0 (norm_nonneg _) (aux_sym_8744 y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((aux_sym_8744 z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (aux_sym_10665.Y.low x.aut a x.cone i hz tr) (aux_sym_8744 z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := aux_sym_5928 y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (aux_sym_8275 x.cone (aux_sym_1524 γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := aux_sym_10261.model.aux_sym_4076 y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, aux_sym_8407, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => AuxStruct23.aux_sym_6412.aux_sym_554 x.lv x.h_step_19599 (AuxStruct23.aux_sym_373 x.lv x.cone x.aux_sym_4794) M0 aux_sym_10261 t (h := (θ · i) ^ m)
      ((AuxStruct23.aux_sym_6909 D.X ℂ).pow_mem (aux_sym_10261.aux_sym_5811 i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end AuxNs5875.AuxNs6561
