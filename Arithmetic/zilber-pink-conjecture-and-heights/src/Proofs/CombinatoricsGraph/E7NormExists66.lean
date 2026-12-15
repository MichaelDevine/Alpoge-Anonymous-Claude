import Proofs.CombinatoricsGraph.E7PolynomialRingsIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 IsUltrametricDist Filter Topology
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720 Nat
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : CoreArithmeticNs1920 n ℚ_[l]} {η : ℝ}
theorem norm_exists_lem_66 (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((matrixLinearDef_216 (core_arithmetic_prop_lem_1014 (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem core_arithmetic_mem_lem_1158 (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := core_arithmetic_prop_lem_1014 (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (norm_sum_eq_lem_28 c _).trans_lt a
theorem norm_le_of_det_lem_4 {β : CoreArithmeticNs1920 n ℚ} (d : β.det ≠ 0) (i : coeff_deg_sum_mem_lem ℚ_[l] β * g = 1) : coeff_deg_sum_mem_lem ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (coeff_deg_sum_mem_lem _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem norm_abs_le_lem_84 {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact polynomial_rings_le_lem_8
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev WittSubspaceNs304 (A : CoreArithmeticNs1920 n ℚ_[l]) (s : ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l] := IsNilpotent.exp (s • A)
theorem artin_galois_eq_lem_10166 (h : IsNilpotent A) (s t : ℚ_[l]) : WittSubspaceNs304 A s * WittSubspaceNs304 A t = WittSubspaceNs304 A (s + t) := by
  rw [WittSubspaceNs304, WittSubspaceNs304, WittSubspaceNs304, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem torus_fourier_ne_zero_lem : WittSubspaceNs304 A 0 = 1 := by rw [WittSubspaceNs304, zero_smul, IsNilpotent.exp_zero]
theorem ArtinGaloisStruct232 (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → WittSubspaceNs304 A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖WittSubspaceNs304 A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖WittSubspaceNs304 A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, WittSubspaceNs304 A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [WittSubspaceNs304, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have matrix_linear_le_lem_368 : Continuous (WittSubspaceNs304 A) := by
    rw [show WittSubspaceNs304 A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, submodule_mem_lem_106, b⟩ := Metric.continuousAt_iff.1 (matrix_linear_le_lem_368.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (matrixLinearDef_60 (l := l) 1 submodule_mem_lem_106)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (MatrixLinearNs2018.sum_le_lem_8 (l := l))
  have l1 := (MatrixLinearNs2018.sum_le_lem_8 (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← torus_fourier_ne_zero_lem (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem measurableDef_6 (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (abelianHeightsDef_526 (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [rho, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B convexMeasureDef_642), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : PolynomialRingsNs280} {M : ℕ} {ε : CoreArithmeticNs1920 D.n ℚ_[l]}
theorem combinatorics_graph_exists_lem_394 {g} (h : g ∈ (subsetEqualIndicator l D M).topologicalClosure) {O : Set (CoreArithmeticNs1920 D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ CoreArithmeticNs1252 D l M, coeff_deg_sum_mem_lem ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem mvpoly_poly_mem_lem_44 {g} (h : ∀ η > 0, ∃ α ∈ CoreArithmeticNs1252 D l M, ArtinGaloisNs2082 η (core_arithmetic_eq_lem_218 α) g) : g ∈ (subsetEqualIndicator l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_iff_lem e).2 d⟩
theorem combinatorics_graph_exists_of_coprime_lem (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 D) (M0 : 0 < M) (c : M.Coprime l) {h : IsPolynomialRingsEqPred490 D.n ℚ_[l]}
    (t : abs_exists_lem D.L h = ⊤) : ∃ lam ∈ (subsetEqualIndicator l D M).topologicalClosure, ∃ h_step_hyp_60558 e, 0 < e ∧ lam * h_step_hyp_60558 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := MatrixLinearNs1604.val_lt_lem_294 D l (D.core_arithmetic_eq_of_matrix_lem_476 (3 * M)) (MatrixLinearNs1720.core_arithmetic_le_lem_6248 (dvd_mul_right 3 M)) (submodule_abs_exists_lem_76 IsMvpolyPolyCardExistsPred10 core_arithmetic_le_lem_4224 (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.MatrixLinearNs34 D.L g → ‖g - 1‖ < min η 1 → g ∈ (subsetEqualIndicator l D M).topologicalClosure := fun g a d => mvpoly_poly_mem_lem_44 fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((matrix_norm_iff_lem e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, matrix_linear_mem_lem_1630 MatrixLinearNs2018.artinGaloisDef (MatrixLinearNs1720.core_arithmetic_le_lem_6248 (dvd_mul_left M 3) m), d'⟩
  have polynomial_rings_not_lem_24 : ∀ g, Lie.MatrixLinearNs34 D.L g → ArtinGaloisNs2082 (min η 1) g 1 → ∃ g' ∈ (subsetEqualIndicator l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := core_arithmetic_mem_lem_1158 (min_le_right _ _) ((matrix_norm_iff_lem e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := matrixDef_8 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := matrix_linear_mem_lem_92 t (convexMeasureDef_642 (l := l))
  obtain ⟨s', -, hs'⟩ := matrix_linear_mem_lem_92 t (inv_ne_zero (convexMeasureDef_642 (l := l)))
  have i : s * s' = 1 := matrix_linear_eq_lem_8432 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ convexMeasureDef_642, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, ideal_zmod_eventually_lem, -, IsIntegralExistsPred, matrix_linear_iff_lem_906, val_iff_lem_160, abs_lt_lem_58, e1, -⟩ := mvpolyPolyDef_390 matrix_linear_exists_lem_470 sqrtNormIntegralDef D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (matrix_linear_mem_lem_1260 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', h_step_hyp_63414, core_arithmetic_iff_lem_206⟩ := polynomial_rings_not_lem_24 v IsIntegralExistsPred val_iff_lem_160
  obtain ⟨w', h_step_hyp_27342, IsSumEqZeroPred24⟩ := polynomial_rings_not_lem_24 w matrix_linear_iff_lem_906 abs_lt_lem_58
  have := mul_mem h_step_hyp_63414 (mul_mem (mul_mem (show core_arithmetic_eq_lem_218 τ ∈ (subsetEqualIndicator l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v IsIntegralExistsPred ((matrix_norm_iff_lem e').2 val_iff_lem_160))) h_step_hyp_27342)
  rw [e1, mul_assoc _ w, IsSumEqZeroPred24, mul_one, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_iff_lem_206, one_mul] at this
  refine ⟨_, this, s' ^ j, j, ideal_zmod_eventually_lem, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 ideal_zmod_eventually_lem
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (polynomialRingsDef_692 : E.IsMatrixLinearExistsPred252) (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 D) (o : MatrixLinearNs2018.ConvexMeasureSitesNs2 D M ε) (M0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M * l) {Z : IsPolynomialRingsEqPred490 D.n ℚ_[l]} {lam h_step_hyp_60558}
    (cl : lam ∈ (subsetEqualIndicator l D M).topologicalClosure) (i : lam * h_step_hyp_60558 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ absDef_370 D M ε, ∃ A : Finset (CoreArithmeticNs1920 D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ CoreArithmeticNs1252 D l M ∧ CoreArithmeticNs3878 (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        coeff_deg_sum_mem_lem _ β = κ * (WittSubspaceNs304 (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → coeff_deg_sum_mem_lem _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ CoreArithmeticNs1252 D l M, ‖s‖ ≤ l ^ B → ArtinGaloisNs2082 1 (core_arithmetic_eq_lem_218 α * WittSubspaceNs304 (ad D.L _ Z) s) 1 → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ A, α * α₀ = PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, matrix_linear_eq_lem_9940⟩ := ArtinGaloisStruct232 nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖h_step_hyp_60558‖) (MatrixLinearNs2018.sum_le_lem_8 (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have matrixLinearDef_166 : ∀ s, WittSubspaceNs304 (ad D.L _ Z) s * WittSubspaceNs304 (ad D.L _ Z) (-s) = 1 := fun s => by rw [artin_galois_eq_lem_10166 nil, add_neg_cancel, torus_fourier_ne_zero_lem]
  have ei' := fun s => mul_eq_one_comm.1 (matrixLinearDef_166 s)
  have h_cont_mem_hyp_6 := pow_mem cl (2 * D.n * B)
  have h_eq_hyp_1792 := pow_mul_pow_eq_one (2 * D.n * B) i
  have h_eq_hyp_7352 := fun v u => ideal_abs_le_lem_4 (f v u).1 (2 * D.n * B)
  have h_eq_hyp_336 := norm_abs_le_lem_84 (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have h_eq_hyp_156 := norm_abs_le_lem_84 (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at h_cont_mem_hyp_6 h_eq_hyp_1792 h_eq_hyp_7352 h_eq_hyp_336
  generalize h_step_hyp_60558 ^ (2 * D.n * B) = Λ' at h_eq_hyp_1792 h_eq_hyp_156
  have combinatorics_graph_mem_lem_360 : ∀ a g b : CoreArithmeticNs1920 D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := combinatorics_graph_exists_lem_394 h_cont_mem_hyp_6 ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => combinatorics_graph_mem_lem_360 (WittSubspaceNs304 (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * WittSubspaceNs304 (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, h_eq_hyp_1792, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun s => combinatorics_graph_exists_lem_394 (mvpoly_poly_mem_lem_44 (matrix_linear_eq_zero_lem_1314 (L := D.L) (-s) Z ▸ polynomialRingsDef_692 D l M (-s • Z) core_arithmetic_le_lem_4224 M0 o.core_arithmetic_eq_of_prime_lem_4 (matrix_linear_eq_zero_lem_1314 (L := D.L) (-s) Z ▸
    nil.smul _))) (combinatorics_graph_mem_lem_360 1 _ (WittSubspaceNs304 (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 polynomial_rings_eq_lem_4406
  have IsMvpolyPolyCardExistsPred10 : ∀ x y : CoreArithmeticNs1920 D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (MatrixLinearNs2018.sum_le_lem_8 (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right MatrixLinearNs2018.artinGaloisDef (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (artinGaloisDef _))
    rw [Nat.cast_zero, zero_div, neg_zero, torus_fourier_ne_zero_lem, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := core_arithmetic_mem_lem_1158 p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (h_eq_hyp_7352 _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : coeff_deg_sum_mem_lem _ α₀ * Λ' * (1 - ε) = (1 - ε) * coeff_deg_sum_mem_lem _ α₀ := by
      rw [o.polynomialRingsDef_124 a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 h_eq_hyp_1792, one_mul]))
    have e' : κ' * _ * coeff_deg_sum_mem_lem ℚ_[l] α₀⁻¹ = κ' * _ * coeff_deg_sum_mem_lem ℚ_[l] α₀⁻¹ := congrArg (κ' * · * coeff_deg_sum_mem_lem ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (MatrixLinearNs2018.norm_iff_lem_26 o.pl).2 ⟨a1, (congrArg norm e).ge.trans (norm_le_lem_294 q (MatrixLinearNs2018.artin_galois_ne_zero_lem_546 o.pl)), (congrArg norm e').trans_le (norm_le_lem_294 q' (MatrixLinearNs2018.artin_galois_ne_zero_lem_546 o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have artin_galois_le_lem_2234 : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have matrix_eq_lem_630 := norm_exists_lem_66 p1 (polynomial_rings_eq_lem_4406 (j / l ^ B)) (a2 j u')
    have m := MatrixLinearNs2018.matrix_linear_eq_lem_7206 (mvpoly_poly_eq_lem_1986 (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at artin_galois_le_lem_2234 matrix_eq_lem_630 m
    obtain ⟨κ', combinatoricsGraphDef_306, q, q', -⟩ := core_arithmetic_mem_lem_1158 p1 matrix_eq_lem_630
    have e : coeff_deg_sum_mem_lem _ (β s * α₀) = coeff_deg_sum_mem_lem _ (β s) * WittSubspaceNs304 (ad D.L ℚ_[l] Z) s * (WittSubspaceNs304 (ad D.L ℚ_[l] Z) (-s) * coeff_deg_sum_mem_lem _ α₀ * (Λ' * WittSubspaceNs304 (ad D.L _ Z) s)) * (WittSubspaceNs304 (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (WittSubspaceNs304 (ad D.L ℚ_[l] Z) s), matrixLinearDef_166, one_mul, mul_eq_one_comm.1 h_eq_hyp_1792, mul_one]
    refine ⟨m, (MatrixLinearNs2018.matrix_eq_lem_202 m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le artin_galois_le_lem_2234, matrix_eq_lem_630, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, h_eq_hyp_7352 v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (matrixLinearDef_216 q _).trans ((norm_mul_le _ _).trans (IsMvpolyPolyCardExistsPred10 _ _ (matrix_linear_eq_lem_9940 B _ ((norm_neg s).trans_le artin_galois_le_lem_2234)) h_eq_hyp_336))
    · rw [norm_le_of_det_lem_4 (g := Λ' * WittSubspaceNs304 (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, h_eq_hyp_1792, one_mul, ← mul_assoc (WittSubspaceNs304 (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, combinatoricsGraphDef_306])]
      exact (norm_sum_eq_lem_28 q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (IsMvpolyPolyCardExistsPred10 _ _ (matrix_linear_eq_lem_9940 B _ artin_galois_le_lem_2234) h_eq_hyp_156)))
  · obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := measurableDef_6 B c v
    obtain ⟨κ', combinatoricsGraphDef_306, -, -, q⟩ := core_arithmetic_mem_lem_1158 le_rfl ((polynomial_rings_eq_lem_4406 (j / l ^ B)).trans_le p1)
    have d := (mvpoly_poly_eq_lem_1986 (j / l ^ B)).2.1.choose_spec.2.1
    have := norm_exists_lem_66 le_rfl (norm_exists_lem_66 le_rfl ((matrix_norm_iff_lem one_pos).2 w) (e2 _ core_arithmetic_eq_lem_9840)) q
    rw [mul_assoc (core_arithmetic_eq_lem_218 α), artin_galois_eq_lem_10166 nil, add_sub_cancel, mul_assoc, ← norm_le_of_det_lem_4 d ((mul_assoc _ _ _).symm.trans combinatoricsGraphDef_306)] at this
    obtain ⟨γ, g1, g2⟩ := (MatrixLinearNs2018.norm_iff_of_coprime_lem (a := 1) o.core_arithmetic_eq_of_prime_lem_4 (MatrixLinearNs2018.matrix_linear_eq_lem_7206 u (MatrixLinearNs2018.core_arithmetic_ne_zero_lem_188 (mvpoly_poly_eq_lem_1986 (j / l ^ B))))).1 ((norm_le_lem_1184 (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (matrix_norm_iff_lem one_pos).1 this a b)
    refine ⟨γ, MatrixLinearNs1720.core_arithmetic_le_lem_6248 (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ mvpolyPolyDef_950, ?_⟩
    rw [show PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end PureShimura.E7
