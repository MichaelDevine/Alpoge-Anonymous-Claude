import Proofs.Convex.ConvexMatrixDet4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.S.AuxNs6655
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set Topology
variable {n d : ℕ} {D : aux_sym_2482 n} {ξ ν μ μ₀ : aux_sym_3583 n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem aux_lem_12035 (x : aux_sym_3583 n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • aux_eq_lem_10312 (L := D.L) x x
theorem aux_sym_4428 {M : aux_sym_5046 n ℂ} (h : X * M = -X) : X * complexDef_523 M = X := by
  rw [complexDef_523, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem aux_sym_8706 (h : X * ad D.L ℂ μ = -X) (t : aux_sym_1065 D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (aux_lem_12035 (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem aux_sym_5284 (c : μ ∈ aux_sym_8060 D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← aux_sym_4428 h, Matrix.mul_assoc, aux_sym_1954 (aux_sym_1134 c) e, Matrix.mul_zero]
theorem aux_sym_110 (c₀ : μ₀ ∈ aux_sym_8060 D) (c : μ ∈ aux_sym_8060 D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : aux_sym_1065 D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := eq_of_complex_lem_516 (complex_eq_zero_lem_57 (aux_sym_1134 c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_10312 ξ μ₀, e, neg_neg, aux_lem_12035, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← aux_sym_5935, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := aux_sym_5284 c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [aux_sym_1065, s, add_mulVec, aux_lem_12035, add_zero, ← q, ← m, ← a.aux_sym_1028] at t
    have := aux_sym_5284 c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.aux_eq_lem_13733 b, a.aux_eq_lem_13733 b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem aux_sym_111 {P : aux_sym_5046 n ℂ} {K : Submodule ℂ (aux_sym_3583 n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (aux_sym_3583 d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    aux_eq_lem_4159 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), aux_eq_lem_4159 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem aux_sym_5420 (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem aux_sym_5862 {M : aux_sym_5046 n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem aux_sym_363 (h : μ₀ ∈ aux_sym_8060 D) : ∃ g g' y₀, AuxNs94 D y₀ ∧ aux_sym_10576 D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ aux_sym_7783 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = aux_sym_6220 D y v s} = aux_sym_94 D μ₀ := by
  obtain ⟨y, v, s, h, aux_sym_6589, hs, e⟩ := h
  obtain rfl : μ₀ = aux_sym_6220 D y v s := e
  obtain ⟨a, b, c⟩ := eq_of_complex_lem_1050 (y := y) aux_sym_6589 hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-aux_sym_135 v) * e2 D (-s)) *ᵥ μ, (complex_iff_lem_17 h aux_sym_6589 hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, complex_eq_lem_667 hs, ← aux_eq_lem_14735]
    exact of_complex_lem_550 h aux_sym_6589 hs hs (aux_mem_lem_2342 (aux_lem_33257 h aux_sym_6589 hs aux_sym_6589) ((complex_iff_lem_17 h aux_sym_6589 hs).2 q))
  · rw [← mulVec_mulVec, complex_eq_lem_667 ((G D ℂ 2).neg_mem hs), ← aux_eq_lem_11338, ← aux_eq_lem_14735]
    exact aux_mem_lem_2342 (aux_lem_33257 h aux_sym_6589 hs ((G D ℝ 1).neg_mem aux_sym_6589)) (of_complex_lem_550 h aux_sym_6589 hs ((G D ℂ 2).neg_mem hs) q)

theorem aux_sym_3015 : auxDef_6503 := fun n D μ₀ h₀ => by
  have c₀ := aux_sym_1134 h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, h_step_43457⟩ := aux_sym_363 h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := aux_sym_216 n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * complexDef_523 (ad D.L ℂ μ₀) = -complexDef_523 (ad D.L ℂ μ₀) := by rw [complexDef_523, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : complexDef_523 (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -complexDef_523 (ad D.L ℂ μ₀) := by rw [complexDef_523, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have aux_sym_838 : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → complexDef_523 (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, aux_sym_7858⟩ := aux_sym_111 (P := complexDef_523 (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := aux_sym_3558 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => aux_sym_838 v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have aux_sym_2443 : complexDef_523 (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, aux_sym_7858, Matrix.mul_one]
  have aux_sym_9633 : Y * complexDef_523 (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, aux_sym_7858, Matrix.one_mul]
  have aux_sym_7235 : ad D.L ℂ μ₀ * A = -A := by rw [← aux_sym_2443, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have aux_sym_1612 : Y * ad D.L ℂ μ₀ = -Y := by rw [← aux_sym_9633, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have aux_sym_4542 : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, aux_sym_7235, neg_mulVec]
  have aux_sym_2758 := fun w => (eq_of_complex_lem_516 (complex_eq_zero_lem_57 c₀ (aux_sym_4542 w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ aux_sym_94 D μ₀ := fun w q => h_step_43457.le ⟨_, aux_sym_2799.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → aux_sym_1065 D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (aux_sym_4882 _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have aux_sym_10871 := fun w q X => aux_sym_110 (X := X) (d := aux_sym_3558 D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (aux_sym_4542 w) (tr w q)
  have sj : ∀ μ ∈ aux_sym_94 D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ aux_sym_2799).trans h_step_43457).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, aux_sym_838 _ (by rw [e₀, ← a.aux_sym_1028, (aux_sym_4882 ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → AuxNs564 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (aux_sym_2758 w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (aux_sym_5862 (X := Y * e2 D (-(A *ᵥ w)))).2 ((aux_sym_10871 w q _).2 (by rw [k]; exact aux_sym_1612)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, aux_sym_7858, rank_one, Fintype.card_fin] at this
  have aux_sym_1952 : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → AuxNs564 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      AuxNs564 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (aux_sym_5862 (X := (of F)ᵀ)).1 f.2.1
    replace f' := (aux_sym_5862 (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (complex_eq_zero_lem_57 c₀ (aux_sym_4542 w)).1
      simpa only [Matrix.mul_assoc, aux_sym_2443, Matrix.zero_mul] using this
    have k := aux_sym_4428 ((aux_sym_10871 w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, aux_sym_2758, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (aux_sym_8706 f (tr w q)).trans (aux_sym_8706 f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (aux_sym_5420 _).comp (aux_sym_5420 w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (aux_sym_4882 _ q).2.1).mono fun w k => k ?_,
    aux_sym_9003.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => aux_sym_1952 w w' _ q q' (fr w q)
      ((congrArg (AuxNs564 D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (aux_sym_5420 _).comp ((aux_sym_4882 _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, aux_sym_2337, ← e₀], aux_sym_7235, by rw [← transpose_mul, aux_sym_7858, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.aux_decl_130 b).aux_sym_1028, aux_sym_4542, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [aux_sym_1952 w w' F q q' f f']

end AuxNs1671.S.AuxNs6655
