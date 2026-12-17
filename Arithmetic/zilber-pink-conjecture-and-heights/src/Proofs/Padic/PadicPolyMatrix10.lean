import Proofs.Matrix.MatrixSubmoduleLinearMapLt3
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E.AuxNs4262
variable {n l : ℕ} {L : MatrixSumStruct n}

section
variable {K : Type} [NormedField K] {b : aux_sym_5046 n K} {w : aux_sym_3583 n K}
def aux_sym_10729 (a : aux_sym_5046 n K) : Submodule K (aux_sym_3583 n K) where
  carrier := {v | ∃ R : ℝ, ∀ m : ℕ, ‖a ^ m *ᵥ v‖ ≤ R}
  add_mem' := fun ⟨R, a⟩ ⟨R', b⟩ => ⟨R + R', fun m => by rw [mulVec_add]; exact norm_add_le_of_le (a m) (b m)⟩
  zero_mem' := ⟨0, fun m => by rw [mulVec_zero, norm_zero]⟩
  smul_mem' := fun c _ ⟨R, a⟩ => ⟨‖c‖ * R, fun m => by
    rw [mulVec_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (a m) (norm_nonneg c)⟩
theorem aux_sym_7514 [IsUltrametricDist K] {k : ℕ} (h : (b - 1) ^ k *ᵥ w = 0) : w ∈ aux_sym_10729 b := by
  induction k generalizing w with
  | zero => rw [pow_zero, one_mulVec] at h; exact h ▸ zero_mem _
  | succ k ih =>
    obtain ⟨R, a⟩ := ih (w := (b - 1) *ᵥ w) (by rwa [mulVec_mulVec, ← pow_succ])
    refine ⟨max ‖w‖ R, fun m => ?_⟩
    induction m with
    | zero => rw [pow_zero, one_mulVec]; exact le_max_left _ _
    | succ m ih =>
      rw [show b ^ (m + 1) *ᵥ w = b ^ m *ᵥ w + b ^ m *ᵥ (b - 1) *ᵥ w by
        rw [mulVec_mulVec, mul_sub, mul_one, sub_mulVec, add_sub_cancel, pow_succ]]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((a m).trans (le_max_right _ _)))
theorem aux_lem_27236 (h : w ∈ aux_sym_10729 b) {c : K} (d : ‖c‖ = 1) (e : ℕ) : w ∈ aux_sym_10729 (c • b ^ e) := h.imp fun R a m => by
  rw [smul_pow, smul_mulVec, norm_smul, norm_pow, d, one_pow, one_mul, ← pow_mul]; exact a _
theorem aux_le_lem_6607 {μ : K} (h : w ∈ aux_sym_10729 b) (z : w ≠ 0) (e : b *ᵥ w = μ • w) : ‖μ‖ ≤ 1 := by_contra fun c => by
  obtain ⟨R, a⟩ := h
  obtain ⟨m, d⟩ := pow_unbounded_of_one_lt (R / ‖w‖) (not_le.1 c)
  have k : ∀ m, b ^ m *ᵥ w = μ ^ m • w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have := a m
  rw [k, norm_smul, norm_pow] at this
  exact ((div_lt_iff₀ (norm_pos_iff.2 z)).1 d).not_ge this
end

variable [Fact l.Prime] {g g' G G' : aux_sym_5046 n ℚ_[l]} {v w : aux_sym_3583 n ℚ_[l]} {c c' : ℚ_[l]}
abbrev up (l n : ℕ) [Fact l.Prime] : aux_sym_5046 n ℚ_[l] →ₐ[ℚ_[l]] aux_sym_5046 n (auxDef_8242 l) := (Algebra.ofId ℚ_[l] (auxDef_8242 l)).mapMatrix
theorem aux_decl_209 (φ : auxDef_8242 l →ₗ[ℚ_[l]] ℚ_[l]) {w : aux_sym_3583 n (auxDef_8242 l)} (h : w ∈ aux_sym_10729 (up l n g)) : φ ∘ w ∈ aux_sym_10729 g := by
  obtain ⟨R, a⟩ := h
  haveI := FiniteDimensional.span_of_finite ℚ_[l] (Set.finite_range w)
  obtain ⟨C, C0, hC⟩ := (φ.domRestrict (Submodule.span ℚ_[l] (Set.range w))).toContinuousLinearMap.bound
  have k : ∀ A : aux_sym_5046 n ℚ_[l], ‖A *ᵥ φ ∘ w‖ ≤ C * ‖up l n A *ᵥ w‖ := fun A =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg C0.le (norm_nonneg _))).2 fun i => by
      have e : (up l n A *ᵥ w) i = ∑ j, A i j • w j := by simp [mulVec, dotProduct, Algebra.smul_def, Algebra.ofId_apply]
      have e' : (A *ᵥ φ ∘ w) i = φ (∑ j, A i j • w j) := by simp [mulVec, dotProduct]
      have := norm_le_pi_norm (up l n A *ᵥ w) i
      rw [e] at this
      rw [e']
      exact (hC ⟨∑ j, A i j • w j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, rfl⟩)⟩).trans (mul_le_mul_of_nonneg_left this C0.le)
  exact ⟨C * R, fun m => (k _).trans (mul_le_mul_of_nonneg_left (by rw [map_pow]; exact a m) C0.le)⟩
theorem norm_ne_zero_lem_13 (μ : auxDef_8242 l) : ∃ e, 0 < e ∧ (μ ≠ 0 → ∃ i : ℤ, ‖μ‖ ^ e = ‖(l : ℚ_[l]) ^ i‖) := by
  have a := Algebra.IsIntegral.isIntegral (R := ℚ_[l]) μ
  refine ⟨_, minpoly.natDegree_pos a, fun z => ⟨((minpoly ℚ_[l] μ).coeff 0).valuation, ?_⟩⟩
  rw [show ‖μ‖ = _ from spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[l] (auxDef_8242 l) μ, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos a).ne', Padic.norm_p_zpow,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero a z)]
def aux_sym_1603 (G G' : aux_sym_5046 n ℚ_[l]) (i : ℤ) : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l]) := aux_sym_10729 ((l : ℚ_[l]) ^ (-i) • G) ⊓ aux_sym_10729 ((l : ℚ_[l]) ^ i • G')
theorem AuxNs336 (u : g * g' = 1) : ∃ e, 0 < e ∧ ⨆ i, aux_sym_1603 (g ^ e) (g' ^ e) i = ⊤ := by
  choose e e0 he using norm_ne_zero_lem_13 (l := l)
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep (Module.End.independent_maxGenEigenspace (toLinAlgEquiv' (up l n g)))
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ_[l] (auxDef_8242 l)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[l] (auxDef_8242 l)).injective)
  refine ⟨∏ μ ∈ fin.toFinset, e μ, Finset.prod_pos fun μ _ => e0 μ, top_unique fun v _ => ?_⟩
  rw [show v = φ ∘ (algebraMap ℚ_[l] (auxDef_8242 l) ∘ v) from funext fun i => (LinearMap.congr_fun hφ (v i)).symm]
  have u' : up l n g' * up l n g = 1 := by rw [← map_mul, mul_eq_one_comm.1 u, map_one]
  refine Submodule.iSup_induction _ (motive := fun w => φ ∘ w ∈ _) ((Module.End.iSup_maxGenEigenspace_eq_top
    (toLinAlgEquiv' (up l n g))).ge Submodule.mem_top) (fun μ w m => ?_) (Set.mem_of_eq_of_mem (funext fun _ => map_zero φ)
      (zero_mem _)) fun a b p q => Set.mem_of_eq_of_mem (funext fun _ => map_add φ _ _) (add_mem p q)
  by_cases z : w = 0
  · rw [z]; exact Set.mem_of_eq_of_mem (funext fun _ => map_zero φ) (zero_mem _)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem e (fin.mem_toFinset.2 fun c => z (c.le m))
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 m
  replace hk : (up l n g - μ • 1) ^ k *ᵥ w = 0 := by
    rwa [← toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]
  have z' : μ ≠ 0 := fun c => z (by
    rw [c, zero_smul, sub_zero] at hk
    rw [← one_mulVec w, ← pow_mul_pow_eq_one k u', ← mulVec_mulVec, hk, mulVec_zero])
  obtain ⟨i, hi⟩ := he μ z'
  have hE : ‖μ ^ (e μ * t)‖ = ‖(l : ℚ_[l]) ^ (i * t)‖ := by rw [norm_pow, pow_mul, hi, _root_.zpow_mul, zpow_natCast, norm_pow]
  have n0 := norm_ne_zero_iff.2 (zpow_ne_zero (i * t) (aux_sym_7933 (l := l)))
  rw [ht]
  generalize e μ * t = E at hE
  refine Submodule.mem_iSup_of_mem (i * t) ⟨aux_decl_209 φ ?_, aux_decl_209 φ ?_⟩ <;> rw [map_smul, map_pow]
  · convert aux_lem_27236 (aux_sym_7514 (b := μ⁻¹ • up l n g) (k := k) (by
      rw [show μ⁻¹ • up l n g - 1 = μ⁻¹ • (up l n g - μ • 1) by rw [smul_sub, inv_smul_smul₀ z'], smul_pow, smul_mulVec, hk,
        smul_zero])) (c := (l : ℚ_[l]) ^ (-(i * t)) • μ ^ E) (by
          rw [norm_smul, hE, _root_.zpow_neg, norm_inv, inv_mul_cancel₀ n0]) E using 2
    rw [smul_assoc, smul_pow, inv_pow, smul_inv_smul₀ (pow_ne_zero E z')]
  · convert aux_lem_27236 (aux_sym_7514 (b := μ • up l n g') (k := k) (by
      rw [show μ • up l n g' - 1 = -up l n g' * (up l n g - μ • 1) by
        rw [neg_mul, mul_sub, u', mul_smul_comm, mul_one, neg_sub], Commute.mul_pow (Commute.neg_left (Commute.sub_right
          (u'.trans (mul_eq_one_comm.1 u').symm) ((Commute.one_right _).smul_right μ))), ← mulVec_mulVec, hk, mulVec_zero]))
        (c := (l : ℚ_[l]) ^ (i * t) • (μ ^ E)⁻¹) (by rw [norm_smul, norm_inv, hE, mul_inv_cancel₀ n0]) E using 2
    rw [smul_assoc, smul_pow, inv_smul_smul₀ (pow_ne_zero E z')]
theorem aux_sym_8406 {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[l] E] (β : aux_sym_3583 n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_3583 n ℚ_[l] →ₗ[ℚ_[l]] E)
    (h : v ∈ aux_sym_10729 (c • G)) (h' : w ∈ aux_sym_10729 (c' • G)) : ∃ R : ℝ, ∀ m : ℕ, ‖(c * c') ^ m • β (G ^ m *ᵥ v) (G ^ m *ᵥ w)‖ ≤ R := by
  obtain ⟨R, a⟩ := h
  obtain ⟨R', a'⟩ := h'
  obtain ⟨C, C0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ v w, ‖β v w‖ ≤ C * ‖v‖ * ‖w‖ := ⟨_, norm_nonneg _,
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ β).toContinuousLinearMap.le_opNorm₂⟩
  refine ⟨C * R * R', fun m => le_trans (le_of_eq (congrArg _ ?_)) ((hC _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a m) C0)
    (a' m) (norm_nonneg _) (mul_nonneg C0 ((norm_nonneg _).trans (a 0)))))⟩
  rw [smul_pow, smul_pow, smul_mulVec, smul_mulVec, LinearMap.map_smul₂, map_smul, smul_smul, mul_pow]
theorem aux_mem_lem_807 (a : aux_sym_10576 L G) (h : v ∈ aux_sym_10729 (c • G)) (h' : w ∈ aux_sym_10729 (c' • G)) : ad L ℚ_[l] v *ᵥ w ∈ aux_sym_10729 ((c * c') • G) :=
  (aux_sym_8406 (toLin'.toLinearMap ∘ₗ aux_sym_5248 L ℚ_[l]) h h').imp fun R e m => by
    rw [smul_pow, smul_mulVec, (aux_lem_987 a m).aux_sym_1028, aux_eq_lem_15803]; exact e m
theorem eq_zero_of_norm_lem_5 (a : aux_sym_10576 L G) (u : G * G' = 1) (h : v ∈ aux_sym_10729 (c • G)) (h' : w ∈ aux_sym_10729 (c' • G)) (d : 1 < ‖c * c'‖) :
    v ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ w = 0 := by_contra fun z => by
  obtain ⟨R, e⟩ := aux_sym_8406 (toBilin' (aux_sym_9261 L ℚ_[l])) h h'
  obtain ⟨m, p⟩ := pow_unbounded_of_one_lt (R / ‖v ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ w‖) d
  have := e m
  rw [toBilin'_apply', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc,
    (aux_lem_987 a m).aux_sym_9261 (pow_mul_pow_eq_one m u), norm_smul, norm_pow] at this
  exact ((div_lt_iff₀ (norm_pos_iff.2 z)).1 p).not_ge this
theorem norm_le_lem_307 (h : aux_sym_10729 G = ⊤) : ∃ R : ℝ, ∀ m, ‖G ^ m‖ ≤ R := by
  choose R a using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨‖R‖, fun m => (aux_sym_10707 (norm_nonneg _)).2 fun i j => (congrArg norm (congrFun (mulVec_single_one _ j) i)).ge.trans
    ((norm_le_pi_norm _ i).trans ((a j m).trans ((le_abs_self _).trans (norm_le_pi_norm R j))))⟩
theorem aux_lem_12023 {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {A : aux_sym_5046 n K} {e : ℕ} (e0 : 0 < e) {R : ℝ}
    (h : ∀ m i j, ‖((A ^ e) ^ m) i j‖ ≤ R) : ‖A.trace‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simp [Matrix.trace]
  rw [trace_eq_sum_roots_charpoly]
  refine Multiset.sum_induction (fun μ : K => ‖μ‖ ≤ 1) _ (fun a b p q => (IsUltrametricDist.norm_add_le_max a b).trans (max_le p q))
    (norm_zero.trans_le zero_le_one) fun μ m => ?_
  obtain ⟨w, z, hw⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly A μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at hw
  have k : ∀ m, A ^ m *ᵥ w = μ ^ m • w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, ← hw, mulVec_smul, ih, smul_smul, pow_succ']
  have aux_sym_7579 := (norm_nonneg _).trans (h 0 (Classical.arbitrary _) (Classical.arbitrary _))
  have b : w ∈ aux_sym_10729 (A ^ e) := ⟨R * ‖w‖, fun m => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (h m i j) (norm_le_pi_norm w j) (norm_nonneg _) aux_sym_7579⟩
  have := aux_le_lem_6607 b z (k e)
  rwa [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) e0.ne'] at this
theorem aux_lem_10748 {e : ℕ} (e0 : 0 < e) {R : ℝ} (h : ∀ m, ‖(g ^ e) ^ m‖ ≤ R) : ‖g.trace‖ ≤ 1 := by
  have k : ∀ (A : aux_sym_5046 n ℚ_[l]) i j, up l n A i j = algebraMap ℚ_[l] (auxDef_8242 l) (A i j) := fun A i j => by simp [Algebra.ofId_apply]
  have := aux_lem_12023 (A := up l n g) e0 (R := R) fun m i j => by
    rw [← map_pow, ← map_pow, k, norm_algebraMap']
    exact (aux_sym_10707 ((norm_nonneg _).trans (h 0))).1 (h m) i j
  simp only [Matrix.trace, diag, k, ← map_sum, norm_algebraMap'] at this
  exact this

theorem aux_sym_10618 {V : ℤ → Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])} (t : ⨆ i, V i = ⊤) {A B : aux_sym_5046 n ℚ_[l]}
    (e : ∀ i, ∀ w ∈ V i, A *ᵥ w = B *ᵥ w) : A = B := mulVec_injective
  (funext fun w => (t.ge.trans (iSup_le (a := LinearMap.eqLocus A.mulVecLin B.mulVecLin) e)) (x := w) trivial)
theorem aux_sym_5438 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {V : ℤ → Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])} (t : ⨆ i, V i = ⊤)
    (o : ∀ i j, i + j ≠ 0 → ∀ v ∈ V i, ∀ w ∈ V j, v ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ w = 0)
    (aux_sym_1028 : ∀ i j, ∀ v ∈ V i, ∀ w ∈ V j, ad L ℚ_[l] v *ᵥ w ∈ V (i + j)) : ∃ h, ∀ i, V i ≤ aux_sym_7418 (ad L ℚ_[l] h) i := by
  classical
  have ind : iSupIndep V := fun i => Submodule.disjoint_def.2 fun w p q => by
    have k : ∀ j, V j ≤ LinearMap.ker (LinearMap.flip (toBilin' (aux_sym_9261 L ℚ_[l])) w) := fun j v m => by
      rw [LinearMap.mem_ker, LinearMap.flip_apply]
      by_cases s : j + i = 0
      · exact iSup₂_le (a := LinearMap.ker (toBilin' (aux_sym_9261 L ℚ_[l]) v))
          (fun k s' x y => (toBilin'_apply' _ _ _).trans (o j k (by omega) v m x y)) q
      · rw [toBilin'_apply']; exact o j i s v m w p
    refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 aux_sym_5952) (dotProduct_eq_zero_iff.1 fun v => ?_)
    rw [dotProduct_comm, ← toBilin'_apply']
    exact (LinearMap.flip_apply _ _ _).symm.trans (LinearMap.mem_ker.1 ((t.ge.trans (iSup_le k)) (x := v) trivial))
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_5046 n ℚ_[l], ∀ i, ∀ w ∈ V i, d *ᵥ w = (i : ℚ_[l]) • w := by
    have b := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind t
    refine ⟨LinearMap.toMatrix' (DirectSum.toModule ℚ_[l] ℤ _ (fun i => (i : ℚ_[l]) • (V i).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) b).symm.toLinearMap), fun i w m => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
      (DirectSum.coeLinearMap_of V i ⟨w, m⟩).symm]
    exact DirectSum.toModule_lof ℚ_[l] i _
  obtain ⟨h, rfl⟩ := eq_of_matrix_lem_467 aux_sym_5952 (δ := d) fun x => aux_sym_10618 t fun j w q => by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 (d *ᵥ x), aux_eq_lem_10312 x w, aux_eq_lem_10312 x, mulVec_neg, mulVec_mulVec,
      mulVec_mulVec, ← neg_mulVec, ← neg_mulVec, ← neg_mulVec, ← sub_mulVec]
    refine congrArg (· *ᵥ x) (aux_sym_10618 t fun i x p => ?_)
    simp only [sub_mulVec, neg_mulVec, ← mulVec_mulVec]
    rw [hd j w q, hd i x p, hd _ _ (aux_sym_1028 j i w q x p), aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add]
    module
  exact ⟨h, fun i w m => aux_iff_lem_1556.2 (hd i w m)⟩
theorem aux_mem_lem_2529 {A B : aux_sym_5046 n ℚ_[l]} (c : Commute A B) (h : w ∈ aux_sym_10729 B) : A *ᵥ w ∈ aux_sym_10729 B := by
  obtain ⟨R, m⟩ := h
  obtain ⟨C, C0, hC⟩ := A.mulVecLin.toContinuousLinearMap.bound
  refine ⟨C * R, fun k => ?_⟩
  rw [mulVec_mulVec, ← (c.pow_right k).eq, ← mulVec_mulVec]
  exact (hC _).trans (mul_le_mul_of_nonneg_left (m k) C0.le)
theorem norm_le_of_i_sup_lem (t : ⨆ i, aux_sym_1603 G G' i = ⊤) {A σ : aux_sym_5046 n ℚ_[l]} {c : ℤ → ℚ_[l]} (p : Commute A G) (q : Commute A G')
    (r : ∀ i, ∀ w ∈ aux_sym_1603 G G' i, σ *ᵥ w = c i • w) (b : ∀ i, aux_sym_1603 G G' i ≤ aux_sym_10729 (c i • A)) :
    Commute A σ ∧ ∃ R : ℝ, ∀ m, ‖(A * σ) ^ m‖ ≤ R := by
  have cm : Commute A σ := aux_sym_10618 t fun i w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, r i w m, r i _ ⟨aux_mem_lem_2529 (p.smul_right _) m.1, aux_mem_lem_2529 (q.smul_right _) m.2⟩, mulVec_smul]
  refine ⟨cm, norm_le_lem_307 (top_unique (t.ge.trans (iSup_le fun i w m => (b i m).imp fun R e k => ?_)))⟩
  have : σ ^ k *ᵥ w = c i ^ k • w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, r i w m, mulVec_smul, ih, smul_smul, pow_succ']
  rw [cm.mul_pow, ← mulVec_mulVec, this, mulVec_smul, ← smul_mulVec, ← smul_pow]
  exact e k

theorem aux_decl_456 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (a : aux_sym_10576 L g) (u : g * g' = 1) : ∃ (e : ℕ) (h : aux_sym_3583 n ℚ_[l]) (s k k' : aux_sym_5046 n ℚ_[l]) (R : ℝ),
    0 < e ∧ ⨆ i, aux_sym_7418 (ad L ℚ_[l] h) i = ⊤ ∧ Lie.AuxNs120 L s ∧ (∀ w ∈ aux_sym_7418 (ad L ℚ_[l] h) 0, s *ᵥ w = w) ∧ aux_sym_10576 L k' ∧ k' * k = 1 ∧
      Commute s k ∧ g ^ e = s * k ∧ ∀ m, ‖k' ^ m‖ ≤ R ∧ ‖k ^ m‖ ≤ R := by
  classical
  obtain ⟨e, e0, t⟩ := AuxNs336 u
  refine ⟨e, ?_⟩
  replace a := aux_lem_987 a e
  replace u := pow_mul_pow_eq_one e u
  generalize g ^ e = G at *
  generalize g' ^ e = G' at *
  have u' := mul_eq_one_comm.1 u
  have a' := a.aux_decl_130 u
  have z := aux_sym_7933 (l := l)
  obtain ⟨h, le⟩ := aux_sym_5438 aux_sym_5952 t (fun i j s v p w q => s.lt_or_gt.elim
      (fun s => eq_zero_of_norm_lem_5 a' u' p.2 q.2 (by rw [← zpow_add₀ z, norm_zpow]; exact one_lt_zpow_of_neg₀ aux_sym_6612 aux_decl_167 s))
      fun s => eq_zero_of_norm_lem_5 a u p.1 q.1 (by rw [← zpow_add₀ z, norm_zpow]; exact one_lt_zpow_of_neg₀ aux_sym_6612 aux_decl_167 (by omega)))
    fun i j v p w q => ⟨by rw [neg_add, zpow_add₀ z]; exact aux_mem_lem_807 a p.1 q.1, by rw [zpow_add₀ z]; exact aux_mem_lem_807 a' p.2 q.2⟩
  have t' := top_unique (t.ge.trans (iSup_mono le))
  obtain ⟨s, as, hs⟩ := eq_of_i_sup_lem t' z
  obtain ⟨s', aux_sym_859, hs'⟩ := eq_of_i_sup_lem t' (inv_ne_zero z)
  have i : s * s' = 1 := eq_of_i_sup_lem_3 t' fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z, _root_.one_zpow,
      one_smul, one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have cG : Commute G G' := u.trans u'.symm
  obtain ⟨c1, R, h1⟩ := norm_le_of_i_sup_lem t (.refl G) cG (fun i w m => hs' i w (le i m)) fun i w m => by rw [_root_.inv_zpow']; exact m.1
  obtain ⟨c2, R', h2⟩ := norm_le_of_i_sup_lem t cG.symm (.refl G') (fun i w m => hs i w (le i m)) fun i w m => m.2
  have e1 : s * (G * s') = G := by rw [c1.eq, ← mul_assoc, i, one_mul]
  exact ⟨h, s, G * s', G' * s, max R R', e0, t', ⟨.of_mul_eq_one _ i, as⟩, fun w m => by rw [hs 0 w m, zpow_zero, one_smul],
    a'.mul as, by rw [mul_assoc, e1, u'], e1.trans (by rw [mul_assoc, i', mul_one]), e1.symm, fun m =>
      ⟨(h2 m).trans (le_max_right _ _), (h1 m).trans (le_max_left _ _)⟩⟩

end aux_sym_6671.aux_sym_2639.aux_sym_8648
