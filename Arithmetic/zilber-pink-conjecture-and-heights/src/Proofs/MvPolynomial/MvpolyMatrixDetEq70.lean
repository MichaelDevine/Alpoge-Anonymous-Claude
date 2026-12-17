import Proofs.Derivation.DerivationMvpolyMatrix5
import Proofs.General.AuxLemmas492
import Proofs.Matrix.MatrixComplexAnalytic12
import Proofs.MvPolynomial.MvpolyMatrixComplex74

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ}

theorem complex_option_eq_lem (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) (aux_sym_1508 : auxDef_13631) (alg : mvpolyComplexOptionDef_5) {M b : ℕ} (aux_sym_1573 : aux_sym_8606 g M b) :
    ∃ (φ : Option (aux_sym_3759 g M) → complexDef_360 g → ℂ), ∃ δ s, (∀ a, φ (some a) = aux_sym_4184 M a) ∧ MvpolyDetComplexStruct M (E 2 b) φ (aux_sym_18 M) δ (aux_sym_4202 M) s := by
  classical
  have hM : aux_sym_5128 g M := ⟨aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_4847 g M hM
  obtain ⟨aux_sym_5420, d⟩ := aux_sym_1508 g M hM
  have op : IsOpen (aux_sym_6687 g) := (aux_sym_7527 g).2.2.2.2.1
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  have gb := aux_sym_1573.aux_sym_1786
  set N := Fintype.card (aux_sym_6959 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_step_16038 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ aux_sym_8248 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (aux_le_lem_2757 (show 2 ≤ 3 by norm_num) (g + 8)).trans (aux_sym_1573.low.trans aux_sym_1573.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have aux_sym_5404 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (aux_sym_10407 aux_sym_8675 (((Le.aux_decl_256 le_rfl).mul Le.aux_sym_373).aux_sym_224 h))
  have aux_sym_3389 : 65536 ≤ b := aux_sym_8675
  let φ : Option (aux_sym_3759 g M) → complexDef_360 g → ℂ := fun o => o.elim (fun v => (aux_sym_6141 M v).det⁻¹) (aux_sym_4184 M)
  have aux_sym_1009 : ∀ {k f}, aux_sym_360 (aux_sym_4184 M) k f → aux_sym_360 φ k f := fun h => h.rename some fun _ => rfl
  have pd : aux_sym_360 (aux_sym_4184 M) (N * 200) fun v => (aux_sym_6141 M v).det := aux_sym_360.det fun p k => (d p).2.1 k
  have aux_sym_10766 : ∀ v ∈ aux_sym_6687 g, (aux_sym_6141 M v).det ≠ 0 := fun v aux_sym_6589 => (aux_sym_7858 v aux_sym_6589).2.2.1
  have aux_sym_6695 : ∀ k p, aux_sym_360 φ (1 + N * 200) fun v => (aux_sym_6141 M v)⁻¹ k p := fun k p =>
    ((aux_sym_360.aux_sym_353 (φ := φ) none).mul (aux_sym_1009 (aux_sym_360.det (A := fun v => (aux_sym_6141 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [aux_sym_360.const _, (d i).2.1 j]))).congr fun v _ => aux_lem_13348 _ k p
  let δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g := fun k v => ∑ p, (aux_sym_6141 M v)⁻¹ k p • aux_sym_7814 M p v
  have fd : ∀ (f : complexDef_360 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (aux_sym_6141 M v)⁻¹ k p * fderiv ℂ f v (aux_sym_7814 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (complex_deriv_lem_34 (X := 0) (b' := 0) op aux_sym_5420 (fun a => (aux_sym_360.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_step_28977 h_step_54887 using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (aux_sym_8380 M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v aux_sym_6589 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (aux_sym_6141 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v aux_sym_6589 i j => ?_⟩, fun v aux_sym_6589 => ?_,
    fun i j v aux_sym_6589 => ?_, ?_, fun c => ⟨some (.inl c), fun v aux_sym_6589 => ⟨inv_ne_zero (aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact aux_sym_1573.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (aux_sym_10407 aux_sym_8675 ?_)
    repeat' first | exact Le.aux_decl_256 hm | exact Le.aux_decl_256 gb | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v aux_sym_6589 => (ad v aux_sym_6589).fun_inv (aux_sym_10766 v aux_sym_6589), aux_sym_5420 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (aux_sym_10766 v aux_sym_6589).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, aux_sym_360 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (aux_sym_7814 M p v) := fun p => by
      rcases a with _ | a
      · refine (((aux_sym_1009 (complex_deriv_lem_34 op aux_sym_5420 (d p).1 pd).2).mul ((aux_sym_360.aux_sym_353 none).mul (aux_sym_360.aux_sym_353 none))).aux_sym_191).congr fun v aux_sym_6589 => ?_
        exact (AuxNs242.comp ⟨ad v aux_sym_6589, rfl⟩ (analyticAt_inv (aux_sym_10766 v aux_sym_6589)) (hasDerivAt_inv (aux_sym_10766 v aux_sym_6589))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (aux_sym_1009 ((d p).1 a)).mono (by omega)
    exact ((aux_sym_360.aux_sym_39 Finset.univ fun p => (aux_sym_6695 k p).mul (this p)).mono (aux_sym_5404 (by omega))).congr fun v _ => fd _ k v
  · exact ((aux_sym_360.aux_sym_39 Finset.univ fun p => (aux_sym_6695 k p).mul (aux_sym_1009 (h_step_28977 p i j))).mono (aux_sym_5404 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [h_step_54887 p v aux_sym_6589, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have aux_sym_6050 := (aux_sym_7858 v aux_sym_6589).2.1
    have h2 := mul_nonsing_inv _ aux_sym_6050.isUnit
    have h3 : (aux_sym_5487 M v)⁻¹ᵀ * (aux_sym_5487 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (aux_decl_370 M v)ᵀ = aux_decl_370 M v := by ext i j; simp [aux_decl_370, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, aux_lem_21318]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [aux_sym_4202, fromBlocks_multiply]
    · simpa [aux_sym_4202, fromBlocks_multiply] using aux_sym_6050
  · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := e2 i j v aux_sym_6589
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast aux_sym_5404 (a := 4) (by omega)
    exact ⟨aux_sym_5336, aux_sym_5555.trans this, fun Δ => (aux_sym_3657 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := alg g M b aux_sym_1573 _ _ (aux_sym_360.const 1) (pd.mono h_step_16038) aux_sym_10766
      exact ⟨P, aux_sym_5336, up aux_sym_5555, fun v aux_sym_6589 => by have := aux_sym_3657 v aux_sym_6589; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := alg g M b aux_sym_1573 _ _ ((aux_sym_360.aux_sym_353 a).mono (by omega)) (aux_sym_360.const 1) fun _ _ => one_ne_zero
      exact ⟨P, aux_sym_5336, up aux_sym_5555, fun v aux_sym_6589 => by have := aux_sym_3657 v aux_sym_6589; simp only [div_one] at this; exact this⟩
  · rw [← ((aux_sym_7527 g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem aux_eq_lem_16543 (M : ℕ) (v : complexDef_360 g) (i j : Fin g) : aux_sym_5487 M v i j = aux_sym_4202 M v (.inr j) (.inr i) ∧
    aux_sym_260 M v i j = (2 * Real.pi * I)⁻¹ * ((aux_sym_4202 M v).toBlocks₂₂.det⁻¹ * ((aux_sym_4202 M v).toBlocks₂₂.adjugate * (aux_sym_4202 M v).toBlocks₂₁) i j) := by
  have a : (aux_sym_4202 M v).toBlocks₂₂ = (aux_sym_5487 M v)ᵀ := by simp [aux_sym_4202, fromBlocks_multiply]
  have b : (aux_sym_4202 M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (aux_decl_370 M v * (aux_sym_5487 M v)⁻¹) := by simp [aux_sym_4202, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, aux_sym_260, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (aux_sym_5487 M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end aux_sym_3620.P

namespace AuxNs893.C
open aux_sym_9078 aux_sym_3620 aux_sym_3620.P aux_sym_3620.AuxNs931 Matrix
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym)

theorem aux_eq_lem_6860 {g : ℕ} {u v : complexDef_360 g} (e : sym u = sym v) : u = v :=
  funext fun p => (aux_lem_19690 _ p.2).symm.trans ((congrFun₂ e _ _).trans (aux_lem_19690 _ p.2))

theorem aux_mem_lem_2576 {g : ℕ} (t : AuxNs931.AuxStruct232 g → ℝ) : aux_sym_178 t ∈ aux_sym_6687 g := (le_of_dist_lem_4 (Metric.mem_closedBall_self (by positivity))).1

theorem aux_mem_lem_1550 (g : ℕ) (v : complexDef_360 g) (h : matrixDef_209 (sym v)) : v ∈ aux_sym_6687 g := by
  obtain ⟨t, e⟩ := aux_eq_lem_15239 (ψ := fun _ => 0) (T := aux_sym_178) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨aux_mem_lem_2576 t, add_zero _⟩) h
  exact aux_eq_lem_6860 e ▸ aux_mem_lem_2576 t

theorem aux_lem_11755 (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) (aux_sym_1508 : auxDef_13631) (alg : mvpolyComplexOptionDef_5) (aux_sym_4851 : AuxNs5340) : derivCardListDef := by
  refine ⟨aux_mem_lem_1550, fun g M b₀ aux_sym_1573 => ?_⟩
  obtain ⟨aux_sym_5653, adj, lin, -, h_step_3116⟩ := aux_sym_10360.all
  obtain ⟨φ, δ, s, hφ, h⟩ := complex_option_eq_lem aux_sym_7527 aux_sym_4847 aux_sym_1508 alg aux_sym_1573
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_2729 (aux_sym_8093 2 (aux_sym_1573.low.trans aux_sym_1573.le.1))
  have aux_sym_8675 : 65536 ≤ E 2 b₀ := aux_sym_1573.aux_sym_7269.E 2
  have aux_sym_9087 : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [aux_eq_lem_9873] at aux_sym_1186 aux_sym_9071
  change _ ≤ E 3 b₀ at aux_sym_1186 aux_sym_9071
  change E 3 b₀ ≤ _ at aux_sym_9087
  generalize E 3 b₀ = B at aux_sym_1186 aux_sym_9071 aux_sym_9087 ⊢
  generalize E 4 b₀ = B' at aux_sym_9087 ⊢
  generalize E 2 b₀ = b at h n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 aux_sym_8675
  have aux_sym_8407 : 500 * b ≤ B := by nlinarith
  obtain ⟨T, aux_sym_3156, aux_sym_10769, aux_sym_9608, Ti, aux_sym_9411, aux_sym_6854⟩ := aux_sym_10752 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, aux_sym_6438⟩ := aux_sym_6716 aux_sym_5653 adj h_step_3116 h n1 aux_sym_1186 aux_sym_3156 aux_sym_10769 aux_sym_9411
  obtain ⟨L₂, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_7381 lin h_step_3116 h n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 aux_sym_3156 aux_sym_10769 aux_sym_9411 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (aux_sym_425 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    aux_sym_6854 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 aux_sym_6438
  have g2 : ∀ i j, aux_sym_5576 L₂ 4 fun t => (aux_sym_4202 M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (aux_sym_10769 t).1).2
  obtain ⟨L₃, d1, d2, d3, aux_sym_5663⟩ := aux_mem_lem_2400 adj h_step_3116 (by omega) (show 4 * b ≤ B by omega)
    (aux_lem_31096 (det_card_lem g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) aux_sym_10146 aux_sym_10046
  refine ⟨AuxNs931.AuxStruct232 g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], aux_sym_5663, fun f hf => (d3 f hf).1,
    fun t => ⟨(aux_sym_10769 t).1, Ti t⟩, fun v aux_sym_6589 => (aux_sym_9608 _ aux_sym_6589).imp fun _ => aux_eq_lem_6860, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((aux_sym_4202 M (T t)).toBlocks₂₂.det)⁻¹ *
        ((aux_sym_4202 M (T t)).toBlocks₁₂ * (aux_sym_4202 M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, aux_lem_19690 _ p.2]
    rw [funext e]
    exact aux_lem_31096 (aux_lem_32003 d2 (aux_lem_26670 d1 (of_matrix_complex_lem_38 (fun i j => c2 (.inl i) (.inr j)) (matrix_card_lem_2 g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := aux_sym_4851 g M ⟨aux_sym_1573.low, dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, aux_sym_1403 M a (T t, 0) = MvPolynomial.eval (fun c => aux_sym_10248 M c (T t)) P := fun t => by
      rw [← p2 _ (aux_sym_10769 t).1]
      simp only [aux_sym_1403, aux_sym_3994, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, aux_sym_6281 (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine aux_lem_31096 ((h_step_3116 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => aux_sym_10248 M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact aux_lem_31096 (aux_lem_26670 d1 (aux_lem_26670 c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [aux_sym_10248, Sum.elim_inr, Sum.elim_inl, (aux_eq_lem_16543 M _ c.1 c.2).1]
      exact aux_lem_31096 (aux_lem_26670 d1 (c2 _ _)) (by omega)
    · simp only [aux_sym_10248, Sum.elim_inr, (aux_eq_lem_16543 M _ c.1 c.2).2]
      exact aux_lem_31096 (of_complex_lem_898 _ (aux_lem_32003 d2 (aux_lem_26670 d1 (of_matrix_complex_lem_38 (matrix_card_lem_2 g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end AuxNs893.C
