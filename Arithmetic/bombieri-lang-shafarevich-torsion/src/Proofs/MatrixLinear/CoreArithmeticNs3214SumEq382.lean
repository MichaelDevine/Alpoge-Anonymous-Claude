import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

noncomputable section

open MvPolynomial Filter Topology
open Matrix hiding vec
open SmoothHypersurfaces

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs924

variable {n N d c : ℕ} {J : Type} {R : ℝ} {F : MatrixLinearNs2040 N}

theorem sum_eq_lem_382 (h : F.IsHomogeneous d) (s : ℂ) (z : E N) : eval (s • z) F = s ^ d * eval z F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ i, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem card_norm_le_of_coeff_lem (h : F.IsHomogeneous d) (MatrixLinearNs1918 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) {z : E N} (hz : ‖z‖ ≤ 1) :
    ‖eval z F‖ ≤ ((Finset.univ : Finset (Fin N)).finsuppAntidiag d).card * R := by
  rw [eval_eq']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ R fun m _ => ?_).trans ?_)
  · rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz)))).trans (b m)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun m hm => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩)) MatrixLinearNs1918
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)

theorem deriv_coeff_norm_eq_zero_lem (h : F.IsHomogeneous d) (MatrixLinearNs1918 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) (i : Fin N) (α : Fin N →₀ ℕ) : ‖(pderiv i F).coeff α‖ ≤ d * R := by
  rw [coeff_pderiv]
  by_cases z : F.coeff (α + Finsupp.single i 1) = 0
  · rw [z, zero_mul, norm_zero]
    positivity
  have e : α i + 1 ≤ d := by
    have := Finsupp.le_degree i (α + Finsupp.single i 1)
    rw [Finsupp.degree_eq_weight_one] at this
    simpa using this.trans_eq (h z)
  rw [norm_mul, mul_comm, ← Nat.cast_add_one, Complex.norm_natCast]
  exact mul_le_mul (Nat.cast_le.2 e) (b _) (norm_nonneg _) (Nat.cast_nonneg _)

theorem polynomial_rings_prop_of_finrank_lem (N d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : MatrixLinearNs2040 N) (R : ℝ) (z : E N), F.IsHomogeneous d → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ C * R ∧ ∀ i, ‖eval z (pderiv i F)‖ ≤ C * R ∧ ∀ k, ‖eval z (pderiv k (pderiv i F))‖ ≤ C * R := by
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ → ℝ, (∀ e, 0 ≤ M e) ∧ ∀ {e} {F : MatrixLinearNs2040 N} {R : ℝ} {z : E N}, F.IsHomogeneous e → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ M e * R := ⟨_, fun _ => Nat.cast_nonneg _, fun h a b c => card_norm_le_of_coeff_lem h a b c⟩
  have a := M0 d
  have b : 0 ≤ M (d - 1) * d := mul_nonneg (M0 _) (Nat.cast_nonneg _)
  have c : 0 ≤ M (d - 1 - 1) * (d - 1 : ℕ) * d := mul_nonneg (mul_nonneg (M0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨1 + M d + M (d - 1) * d + M (d - 1 - 1) * (d - 1 : ℕ) * d, by linarith, fun F R z h MatrixLinearNs1918 l hz => ⟨?_, fun i => ⟨?_, fun k => ?_⟩⟩⟩
  · exact (hM h MatrixLinearNs1918 l hz).trans (mul_le_mul_of_nonneg_right (by linarith) MatrixLinearNs1918)
  · refine (hM h.pderiv (by positivity) (deriv_coeff_norm_eq_zero_lem h MatrixLinearNs1918 l i) hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) MatrixLinearNs1918
  · refine (hM h.pderiv.pderiv (by positivity) (deriv_coeff_norm_eq_zero_lem h.pderiv (by positivity) (deriv_coeff_norm_eq_zero_lem h MatrixLinearNs1918 l i) k) hz).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) MatrixLinearNs1918

theorem deriv_sum_eq_of_coeff_lem {q : ℂ → E N} {a : E N} {t : ℂ} (h : HasDerivAt q a t) (F : MatrixLinearNs2040 N) :
    HasDerivAt (fun s => eval (q s) F) (∑ k, eval (q t) (pderiv k F) * a k) t := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add F G a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X F i b =>
    have e : ∀ k, eval (q t) (pderiv k (F * X i)) * a k = eval (q t) (pderiv k F) * a k * q t i + if i = k then eval (q t) F * a k else 0 := fun k => by
      rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, map_mul, eval_X]
      split_ifs
      · rw [map_one]; ring
      · rw [map_zero]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, map_mul, eval_X]
    exact b.fun_mul (hasDerivAt_pi.1 h i)

theorem deriv_sum_eq_of_diff_lem_2 {p V : E n → E N} {y : E n} (hp : DifferentiableAt ℂ p y) (hV : DifferentiableAt ℂ V y) (h : ∀ᶠ z in 𝓝 y, ∑ i, eval (p z) (pderiv i F) * V z i = 0) (w : E n) :
    ∑ i, eval (p y) (pderiv i F) * fderiv ℂ V y w i = -∑ i, (∑ k, eval (p y) (pderiv k (pderiv i F)) * fderiv ℂ p y w k) * V y i := by
  have l : HasDerivAt (fun t : ℂ => y + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
  have e : y = y + (0 : ℂ) • w := by simp
  have ev := (l.continuousAt.tendsto.mono_right (congrArg 𝓝 e).ge).eventually h
  have a := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have b := hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (deriv_sum_eq_of_coeff_lem a (pderiv i F)).fun_mul (hasDerivAt_pi.1 b i)).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ev)
  simp only [Function.comp_apply, ← e, Finset.sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_right this

theorem log_card_sum_le_lem_2 {m : ℕ} {f g : Fin m → ℂ} {a b : ℝ} (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖∑ i, f i * g i‖ ≤ m * (a * b) := by
  have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i * g i‖) (a * b) fun i _ =>
    (norm_mul _ _).trans_le (mul_le_mul (hf i) (hg i) (norm_nonneg _) ((norm_nonneg _).trans (hf i))))
  rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem MatrixLinearNs66 (Φ : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) {D ρ : ℝ} (D1 : 1 ≤ D) (IsCoreArithmeticExistsPred468 : 0 < ρ) (hD : ∀ i k, ‖Φ i k‖ ≤ D) (hρ : ρ ≤ ‖(Φ.submatrix id κ).det‖)
    (T : ℂ × E n →ₗ[ℂ] E N) (i : Function.Injective T) (k : ∀ u, Φ *ᵥ T u = 0) (l : N ≤ c + (n + 1)) {ν : E N} (o : ∀ u, tensorLiouvilleDef_126 (T u) ν = 0) (H : E N) {η : ℝ}
    (hη : ∀ i, ‖(Φ *ᵥ H) i‖ ≤ η) : ‖tensorLiouvilleDef_126 H ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * η)) * ‖ν‖) := by
  set A := Φ.submatrix id κ
  have d0 : A.det ≠ 0 := norm_pos_iff.1 (IsCoreArithmeticExistsPred468.trans_le hρ)
  have ad : ∀ i j, ‖A.adjugate i j‖ ≤ c.factorial * D ^ c := fun i j => by
    have := Matrix.det_le (A := A.updateRow j (Pi.single i 1)) (abv := NormedField.toAbsoluteValue ℂ) (x := D) fun a b => by
      show ‖A.updateRow j (Pi.single i 1) a b‖ ≤ D
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [norm_one.trans_le D1, norm_zero.trans_le (by linarith), hD _ _]
    rwa [Fintype.card_fin, nsmul_eq_mul, ← adjugate_apply] at this
  have schemesCurvesDef_666 : ∀ v : E c, Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = v := fun v => by
    have : Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = A *ᵥ (A.det⁻¹ • A.adjugate *ᵥ v) := funext fun a =>
      (dotProduct_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => dotProduct_single _ _ _)
    rw [this, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, inv_smul_smul₀ d0]
  have tensorKronecker : LinearMap.range T = LinearMap.ker Φ.mulVecLin := Submodule.eq_of_le_of_finrank_le (fun _ ⟨u, e⟩ => e ▸ k u) (by
    have := Φ.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun v => ⟨_, schemesCurvesDef_666 v⟩, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    rw [LinearMap.finrank_range_of_inj i, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    exact Nat.le_of_add_le_add_left (this.le.trans (show N ≤ c + (1 + n) by omega)))
  obtain ⟨u, e⟩ := tensorKronecker.ge (show Φ *ᵥ (H - ∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ Φ *ᵥ H) j)) = 0 by rw [mulVec_sub, schemesCurvesDef_666, sub_self])
  have z := o u
  rw [e, tensorLiouvilleDef_126, star_sub, sub_dotProduct, sub_eq_zero, star_sum, sum_dotProduct] at z
  simp only [← Pi.single_star, single_dotProduct] at z
  rw [tensorLiouvilleDef_126, z]
  refine log_card_sum_le_lem_2 (fun j => ?_) fun j => norm_le_pi_norm ν _
  rw [norm_star, norm_mul, norm_inv]
  exact mul_le_mul (inv_anti₀ IsCoreArithmeticExistsPred468 hρ) (log_card_sum_le_lem_2 (ad j) hη) (norm_nonneg _) (inv_pos.2 IsCoreArithmeticExistsPred468).le

def pp (P u : E N) : E N := u - (tensorLiouvilleDef_126 P u / tensorLiouvilleDef_126 P P) • P
theorem convex_measure_eq_zero_lem_266 (a : E N) : tensorLiouvilleDef_126 a a = (∑ i, ‖a i‖ ^ 2 : ℝ) := by
  push_cast
  exact (Finset.sum_congr rfl fun i _ => Complex.conj_mul' (a i) : ∑ i, starRingEnd ℂ (a i) * a i = _)
theorem sqrt_norm_sum_le_lem (a : E N) : ‖a‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
theorem matrix_linear_eq_lem_6218 (P u u' : E N) : tensorLiouvilleDef_126 u' (pp P u) = tensorLiouvilleDef_126 u' u - tensorLiouvilleDef_126 P u / tensorLiouvilleDef_126 P P * tensorLiouvilleDef_126 u' P := by
  rw [pp, tensorLiouvilleDef_126, dotProduct_sub, dotProduct_smul]
  rfl
theorem matrix_linear_eq_lem_3662 (a : ℂ) (P t ν : E N) : tensorLiouvilleDef_126 (a • P + t) ν = star a * tensorLiouvilleDef_126 P ν + tensorLiouvilleDef_126 t ν := by
  rw [tensorLiouvilleDef_126, star_add, star_smul, add_dotProduct, smul_dotProduct]
  rfl
theorem matrix_linear_ne_zero_lem_632 (P u u' : E N) : tensorLiouvilleDef_162 P u u' = tensorLiouvilleDef_126 u' (pp P u) / tensorLiouvilleDef_126 P P := by
  rw [matrix_linear_eq_lem_6218, tensorLiouvilleDef_162]
  ring
theorem norm_sum_ne_zero_lem {P : E N} (h : tensorLiouvilleDef_126 P P ≠ 0) (u : E N) : tensorLiouvilleDef_126 P (pp P u) = 0 := by rw [matrix_linear_eq_lem_6218, div_mul_cancel₀ _ h, sub_self]
theorem norm_sum_eq_lem_14 {P : E N} (h : tensorLiouvilleDef_126 P P ≠ 0) (u : E N) : tensorLiouvilleDef_126 u (pp P u) = (∑ i, ‖pp P u i‖ ^ 2 : ℝ) := by
  have := matrix_linear_eq_lem_3662 (tensorLiouvilleDef_126 P u / tensorLiouvilleDef_126 P P) P (pp P u) (pp P u)
  rw [norm_sum_ne_zero_lem h, mul_zero, zero_add, convex_measure_eq_zero_lem_266 (pp P u)] at this
  exact (congrArg (tensorLiouvilleDef_126 · (pp P u)) (add_sub_cancel _ _).symm).trans this

theorem matrix_linear_prop_lem_2034 {M : Type} [TopologicalSpace M] {G : J → MatrixLinearNs2040 N} {ε : M → CoreArithmeticNs1920 N} {c : ComplexAnalyticNs64 n M} {p : E n → E N} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : ConvexMeasureNs1122 G ε c p x) {s : ℂ} (s0 : s ≠ 0) : ConvexMeasureNs1122 G ε c (s • p) x := by
  refine ⟨h.1, h.2.mono fun y ⟨i, m, e, t⟩ => ?_⟩
  have f : ∀ w, fderiv ℂ (s • p) y w = fderiv ℂ p y (s • w) := fun w => by
    rw [fderiv_const_smul i.1.differentiableAt, map_smul]
    rfl
  refine ⟨⟨i.1.const_smul, fun a w z => ?_⟩, ⟨smul_ne_zero s0 m.1, fun j => (sum_eq_lem_382 (hG j) s _).trans (by rw [m.2, mul_zero])⟩, e ▸ Matrix.ext fun a b => ?_, fun w => ?_⟩
  · rw [f, Pi.smul_apply, smul_smul] at z
    exact ⟨(mul_eq_zero_iff_right s0).1 (i.2 _ _ z).1, (smul_eq_zero_iff_right s0).1 (i.2 _ _ z).2⟩
  · have := star_ne_zero.2 s0
    simp only [matrix_linear_iff_of_submodule_lem_24, tensorLiouvilleDef_126, Matrix.of_apply, Pi.smul_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul']
    rw [mul_mul_mul_comm, ← mul_assoc s (star s), mul_div_mul_left _ _ (mul_ne_zero s0 this)]
  · have g : derivSumDef_2 G ((s • p) y) w = s ^ (d - 1) • derivSumDef_2 G (p y) w := funext fun j => by
      simp only [derivSumDef_2, Pi.smul_apply, sum_eq_lem_382 (hG j).pderiv, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [g, smul_eq_zero_iff_right (pow_ne_zero _ s0), t]
    refine ⟨fun ⟨a, u, k⟩ => ⟨a * s⁻¹, s⁻¹ • u, ?_⟩, fun ⟨a, u, k⟩ => ⟨a * s, s • u, ?_⟩⟩
    · rw [f, Pi.smul_apply, smul_smul, inv_mul_cancel_right₀ s0, smul_inv_smul₀ s0, k]
    · rw [k, f, Pi.smul_apply, smul_smul]

theorem norm_exists_lem_140 {M : Type} [TopologicalSpace M] {G : J → MatrixLinearNs2040 N} {ε : M → CoreArithmeticNs1920 N} {c : ComplexAnalyticNs64 n M} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : ∃ p, ConvexMeasureNs1122 G ε c p x) : ∃ p, ConvexMeasureNs1122 G ε c p x ∧ ‖p (c x)‖ = 1 := by
  obtain ⟨p, pa⟩ := h
  have z := norm_ne_zero_iff.2 pa.2.self_of_nhds.2.1.1
  refine ⟨_, matrix_linear_prop_lem_2034 hG pa (inv_ne_zero (Complex.ofReal_ne_zero.2 z)), ?_⟩
  rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ z]

theorem fin {a b a' b' L : ℝ} (h_eq_hyp_7516 : 0 ≤ L) (a0 : 0 ≤ a') (ha : a' ^ 2 ≤ a) (hb : b' ^ 2 ≤ b) (h : b ≤ L * a' * b') : b ≤ L ^ 2 * a := by
  have := mul_nonneg h_eq_hyp_7516 a0
  have t : b' ≤ L * a' := not_lt.1 fun k => by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg L), mul_le_mul_of_nonneg_left t this]

theorem ideal_exists_of_prime_lem {G ξ : J → MatrixLinearNs2040 N} (hG : ∀ j, (G j).IsHomogeneous d) {p : E n → E N} {y : E n} (im : IsDerivEqZeroPred8 p y) (P0 : p y ≠ 0)
    (tg : ∀ᶠ z in 𝓝 y, ∀ (a : ℂ) u, derivSumDef_2 G (p z) (a • p z + fderiv ℂ p z u) = 0) {Y : E N} (hY : ∀ j, derivSumDef_2 G (p y) Y j + eval (p y) (ξ j) = 0) {D ρ : ℝ} (D1 : 1 ≤ D) (IsCoreArithmeticExistsPred468 : 0 < ρ)
    (b : ∀ j, ‖eval (p y) (ξ j)‖ ≤ D ∧ ∀ i, ‖eval (p y) (pderiv i (G j))‖ ≤ D ∧ ∀ k, ‖eval (p y) (pderiv k (pderiv i (G j)))‖ ≤ D)
    (ι : Fin c → J) (κ : Fin c → Fin N) (l : N ≤ c + (n + 1)) (hρ : ρ ≤ ‖eval (p y) (mvpolyPolyMvpolyDef G ι κ)‖) {t v w : E n}
    (o : ∀ u, tensorLiouvilleDef_162 (p y) (Y - fderiv ℂ p y t) (fderiv ℂ p y u) = 0)
    (e : tensorLiouvilleDef_162 (p y) (fderiv ℂ p y v) (fderiv ℂ p y v) = tensorLiouvilleDef_162 (p y) (Y - fderiv ℂ p y t) (fderiv ℂ (fun z => fderiv ℂ p z v) y w)) :
    (tensorLiouvilleDef_162 (p y) (fderiv ℂ p y v) (fderiv ℂ p y v)).re ≤
      ((c * c * c.factorial * N * D ^ (c + 1)) ^ 2 / ρ ^ 2) ^ 2 * (tensorLiouvilleDef_162 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re := by
  have h_eq_hyp_8246 : 0 < ∑ i, ‖p y i‖ ^ 2 := (pow_pos (norm_pos_iff.2 P0) 2).trans_le (sqrt_norm_sum_le_lem _)
  have h_step_hyp_35446 : tensorLiouvilleDef_126 (p y) (p y) ≠ 0 := (convex_measure_eq_zero_lem_266 _).trans_ne (Complex.ofReal_ne_zero.2 h_eq_hyp_8246.ne')
  have t0 := tg.self_of_nhds
  have submoduleDef_184 : ∀ u, derivSumDef_2 G (p y) (pp (p y) (fderiv ℂ p y u)) = 0 := fun u => by rw [pp, sub_eq_neg_add, ← neg_smul, t0]
  set ν := pp (p y) (Y - fderiv ℂ p y t) with hν
  have cr := MatrixLinearNs66 (Matrix.of fun i k => eval (p y) (pderiv k (G (ι i)))) κ D1 IsCoreArithmeticExistsPred468 (fun i k => ((b _).2 k).1)
    (hρ.trans_eq (congrArg _ ((eval (p y)).map_det _))) ((LinearMap.toSpanSingleton ℂ _ (p y)).coprod (fderiv ℂ p y).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun u z => Prod.ext (im.2 _ _ z).1 (im.2 _ _ z).2) (fun u => funext fun i => congrFun (t0 u.1 u.2) (ι i)) l (ν := ν) fun u => by
      have := o u.2
      rw [matrix_linear_ne_zero_lem_632, div_eq_zero_iff, or_iff_left h_step_hyp_35446] at this
      exact (matrix_linear_eq_lem_3662 _ _ _ _).trans (by rw [norm_sum_ne_zero_lem h_step_hyp_35446, mul_zero, zero_add]; exact this)
  have n1 := cr ν (η := D) fun i => by
    have a := congrFun (t0 (tensorLiouvilleDef_126 (p y) (Y - fderiv ℂ p y t) / tensorLiouvilleDef_126 (p y) (p y)) t) (ι i)
    have a' := hY (ι i)
    refine (congrArg norm (?_ : derivSumDef_2 G (p y) ν (ι i) = -eval (p y) (ξ (ι i)))).trans_le ((norm_neg _).trans_le (b _).1)
    simp only [hν, pp, derivSumDef_2, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at a a' ⊢
    linear_combination a' - a
  set a := pp (p y) (fderiv ℂ p y w) with ha
  set b' := pp (p y) (fderiv ℂ p y v) with hb
  have polynomial_rings_not_lem_24 := cr (fderiv ℂ (fun z => fderiv ℂ p z v) y w) (η := N * (N * (D * ‖a‖) * ‖b'‖)) fun i => by
    have h1 := deriv_sum_eq_of_diff_lem_2 (F := G (ι i)) im.1.differentiableAt (V := fun z => fderiv ℂ p z v) (im.1.fderiv.differentiableAt.clm_apply (differentiableAt_const v))
      (tg.mono fun z h => by simpa [derivSumDef_2] using congrFun (h 0 v) (ι i)) w
    have h2 := deriv_sum_eq_of_diff_lem_2 (F := G (ι i)) im.1.differentiableAt im.1.differentiableAt (tg.mono fun z h => by simpa [derivSumDef_2] using congrFun (h 1 0) (ι i)) w
    have h3 : ∑ k, eval (p y) (pderiv k (G (ι i))) * fderiv ℂ p y w k = 0 := by simpa [derivSumDef_2] using congrFun (t0 0 w) (ι i)
    have h4 : ∑ k, eval (p y) (pderiv k (G (ι i))) * b' k = 0 := congrFun (submoduleDef_184 v) (ι i)
    have h5 : ∀ m, ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k = ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k -
        tensorLiouvilleDef_126 (p y) (fderiv ℂ p y w) / tensorLiouvilleDef_126 (p y) (p y) * (d - 1 : ℕ) * eval (p y) (pderiv m (G (ι i))) := fun m => by
      have := congrArg (eval (p y)) ((hG (ι i)).pderiv (i := m)).sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
      rw [mul_assoc, ← this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [ha, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have core_arithmetic_eq_lem_23628 : ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k) * b' m =
        ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k) * fderiv ℂ p y v m := by
      simp only [h5, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h4, mul_zero, sub_zero]
      simp only [hb, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (tensorLiouvilleDef_126 (p y) (fderiv ℂ p y v) / tensorLiouvilleDef_126 (p y) (p y)),
        ← Finset.mul_sum]
      rw [neg_eq_zero.1 (h2.symm.trans h3), mul_zero, sub_zero]
    refine (congrArg norm h1).trans_le ((norm_neg _).trans_le ?_)
    rw [← core_arithmetic_eq_lem_23628]
    exact log_card_sum_le_lem_2 (fun m => log_card_sum_le_lem_2 (((b _).2 m).2) (norm_le_pi_norm a)) (norm_le_pi_norm b')
  rw [matrix_linear_ne_zero_lem_632, matrix_linear_ne_zero_lem_632, div_left_inj' h_step_hyp_35446, norm_sum_eq_lem_14 h_step_hyp_35446] at e
  rw [← e, Complex.norm_of_nonneg (by positivity)] at polynomial_rings_not_lem_24
  rw [convex_measure_eq_zero_lem_266, Complex.norm_of_nonneg (by positivity), ← mul_assoc] at n1
  have h_step_hyp_18308 := (inv_pos.2 IsCoreArithmeticExistsPred468).le
  have CoreArithmeticNs646 : 0 ≤ D := by linarith
  have convexMeasureDef_106 : ‖ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))) := not_lt.1 fun k => by
    nlinarith [sqrt_norm_sum_le_lem ν, (by positivity : (0 : ℝ) ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))))]
  rw [matrix_linear_ne_zero_lem_632, matrix_linear_ne_zero_lem_632, norm_sum_eq_lem_14 h_step_hyp_35446, norm_sum_eq_lem_14 h_step_hyp_35446, convex_measure_eq_zero_lem_266, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (fin (by positivity) (norm_nonneg a) (sqrt_norm_sum_le_lem a) (sqrt_norm_sum_le_lem b')
    (polynomial_rings_not_lem_24.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left convexMeasureDef_106 (by positivity)) (Nat.cast_nonneg c)).trans_eq ?_))) h_eq_hyp_8246.le
  rw [div_eq_mul_inv, ← inv_pow]
  ring

theorem matrix_linear_eq_lem_274 (Z : MatrixLinearNs2890 n) (x : Z.M) (μ : Z.M → E n →L[ℝ] E n) :
    convexMeasureDef_224 μ (chartAt (E n) x) (chartAt (E n) x x) = μ x ∧ convexMeasureDef_610 Z.g (chartAt (E n) x) (chartAt (E n) x x) = Z.g x := by
  have matrixLinearDef_1608 := mem_chart_source (E n) x
  have e : chartAt (E n) x ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)] id := (chartAt (E n) x).eventually_right_inverse' matrixLinearDef_1608
  have i : mvpoly_poly_eq_lem_4 (chartAt (E n) x) (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ := e.fderiv_eq.trans fderiv_id
  have j : matrix_linear_eq_lem_128 (ContinuousLinearMap.id ℝ (E n)) = 1 := Matrix.ext fun a b => by simp [matrix_linear_eq_lem_128, Matrix.one_apply, Pi.single_apply]
  rw [convexMeasureDef_224, convexMeasureDef_610, toP, convexMeasureDef_260, (chartAt (E n) x).left_inv matrixLinearDef_1608, i, pull, j]
  exact ⟨rfl, by simp⟩

theorem matrix_linear_eq_lem_8260 (g : CoreArithmeticNs1920 n) (A : E n →L[ℝ] E n) (w : E n) : convexMeasureDef_628 g (norm_sum_le_lem (-A) w) = convexMeasureDef_628 g (norm_sum_le_lem A w) := by
  rw [show norm_sum_le_lem (-A) w = -norm_sum_le_lem A w by simp [norm_sum_le_lem, add_comm], convexMeasureDef_628, convexMeasureDef_628, star_neg, mulVec_neg, neg_dotProduct_neg]

end MatrixLinearNs924

open MatrixLinearNs924 in
theorem matrix_linear_eq_lem_2996 : IsDerivSumIffPred2 → IsDerivEqPred16 → IsCoeffNormExistsPred2 := by
  intro fl sf n N d
  obtain ⟨C, C1, hC⟩ := polynomial_rings_prop_of_finrank_lem N d
  generalize hc : N - (n + 1) = c
  refine ⟨(c * c * c.factorial * N * C ^ (c + 1)) ^ 2, (c + 1) * 2, sq_nonneg _, fun J G ξ Z ε μ R ρ pr vr ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 b mvpolyPolySumDef_62 x w => ?_⟩
  have hl : IsDiffMemPred (chartAt (E n) x) := Z.artin_galois_prop_lem_1672 x
  have matrixLinearDef_1608 := mem_chart_source (E n) x
  obtain ⟨p, pa, p1⟩ := norm_exists_lem_140 pr.form ((pr.artin_galois_prop_lem_1672 _).1 hl x matrixLinearDef_1608)
  obtain ⟨Y, lo⟩ := vr.2.1 _ p x hl pa
  have li := (vr.2.2 _ p Y x lo).2.2.self_of_nhds.2
  have polynomial_rings_mem_lem_312 := (pr.metric _ p x hl pa).self_of_nhds
  obtain ⟨im, m, -, -⟩ := pa.2.self_of_nhds
  rw [(matrix_linear_eq_lem_274 Z x μ).1, fderiv_neg] at li
  rw [(matrix_linear_eq_lem_274 Z x μ).2] at polynomial_rings_mem_lem_312
  obtain ⟨-, -, -, subsetLogPrice, mkPlacedTensor, -⟩ := fl n N p Y _ im
  obtain ⟨ι, κ, hρ⟩ := mvpolyPolySumDef_62 _ m p1
  have MatrixLinearNs1918 : 0 ≤ R := by linarith
  have tg : ∀ᶠ z in 𝓝 (chartAt (E n) x x), ∀ (a : ℂ) u, derivSumDef_2 G (p z) (a • p z + fderiv ℂ p z u) = 0 := pa.2.mono fun z h a u => (h.2.2.2 _).2 ⟨a, u, rfl⟩
  have hY := lo.2.2.2.self_of_nhds
  have matrix_linear_eq_lem_6810 := lo.2.2.1
  generalize chartAt (E n) x x = y at *
  have s2 := sf n N p Y y w (norm_sum_le_lem (fderiv ℝ (tensorLiouvilleDef_46 p Y) y) w) im matrix_linear_eq_lem_6810
  have o := (mkPlacedTensor _).1 rfl
  have key := ideal_exists_of_prime_lem pr.form im m.1 tg hY (one_le_mul_of_one_le_of_one_le C1 ArtinGaloisNs1956) IsCoreArithmeticExistsPred468
    (fun k => ⟨(hC _ R _ (vr.1 k) MatrixLinearNs1918 (fun α => (b k α).2.trans ArtinGaloisNs1956) p1.le).1, (hC _ R _ (pr.form k) MatrixLinearNs1918 (fun α => (b k α).1) p1.le).2⟩)
    ι κ (by omega) hρ o s2
  have e : (c * c * c.factorial * N * (C * R) ^ (c + 1)) ^ 2 = (c * c * c.factorial * N * C ^ (c + 1)) ^ 2 * R ^ ((c + 1) * 2) := by ring
  rw [li, polynomial_rings_mem_lem_312, matrix_linear_eq_lem_8260, subsetLogPrice, subsetLogPrice, ← e]
  exact key

end ProjectiveVarieties.CoreArithmeticNs3214
