import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.Matrix.MatrixSubmoduleEq
import Proofs.Matrix.MatrixDetTraceEq40
import Proofs.Polynomial.PolyMatrixDetEq68

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.aux_sym_8426
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_6270 Submodule
open Module.End (eigenspace mem_eigenspace_iff)
open scoped aux_sym_6671.N.aux_sym_10325
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}

theorem aux_sym_138 {m : ℕ} (S : Subfield ℂ) (ρ : aux_sym_3583 H.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ) (h : ∀ u v, ρ (ad H.L ℂ u *ᵥ v) = ρ u * ρ v - ρ v * ρ u) {y : aux_sym_3583 H.n ℂ}
    (c : ad H.L ℂ y ^ 3 = -ad H.L ℂ y) : (ρ y * ρ y).trace ∈ S := by
  have ev : ∀ μ v, v ≠ 0 → ρ y *ᵥ v = μ • v → I * μ ∈ S := fun μ v v0 e => by
    let W := ⨆ ν ∈ {ν | I * (ν - μ) ∈ S}, eigenspace (ρ y).mulVecLin ν
    have m : ∀ ν w, I * (ν - μ) ∈ S → ρ y *ᵥ w = ν • w → w ∈ W := fun ν w a b =>
      mem_iSup_of_mem ν (mem_iSup_of_mem a (mem_eigenspace_iff.2 b))
    obtain ⟨P, p1, p2⟩ := proj W
    have pp : P * P = P := by simpa using p2 1 fun _ k => by rwa [one_mulVec]
    have sh : ∀ x a, I * a ∈ S → ad H.L ℂ y *ᵥ x = a • x → P * ρ x * P = ρ x * P := fun x a s k => p2 _ fun w u =>
      (iSup₂_le fun ν n w u => m (ν + a) (ρ x *ᵥ w) (by rw [add_sub_right_comm, mul_add]; exact add_mem n s) (by
        have := h y x
        rw [k, map_smul, eq_sub_iff_add_eq] at this
        rw [mulVec_mulVec, ← this, add_mulVec, smul_mulVec, ← mulVec_mulVec, show ρ y *ᵥ w = ν • w from mem_eigenspace_iff.1 u,
          mulVec_smul, add_smul, add_comm]) : W ≤ W.comap (ρ x).mulVecLin) u
    have st : ∀ x, P * ρ x * P = ρ x * P := fun x => by
      have k := congrArg (· *ᵥ x) c
      simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at k
      have s : ∀ a : ℂ, a * a = -1 → I * a ∈ S → _ := fun a q s => sh (ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x + a • ad H.L ℂ y *ᵥ x) a s (by
        rw [mulVec_add, k, mulVec_smul, smul_add, smul_smul, q, neg_one_smul, add_comm])
      have s0 := sh (x + ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x) 0 (by simp) (by rw [mulVec_add, k, add_neg_cancel, zero_smul])
      have s1 := s I I_mul_I (by simp)
      have s2 := s (-I) (by simp) (by simp)
      simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at s0 s1 s2
      linear_combination (norm := module) s0 - (2⁻¹ : ℂ) • s1 - (2⁻¹ : ℂ) • s2
    have t0 : (ρ y * P).trace = 0 := aux_sym_3853 ((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ρ)) (fun u v => by
      change trace (ρ _ * P) = 0
      rw [h, sub_mul, trace_sub, mul_assoc, mul_assoc, ← st v, ← st u, mul_assoc P, mul_assoc P, ← mul_assoc, ← mul_assoc (ρ v),
        trace_mul_comm, sub_self]) y
    have t1 : P.trace = Module.finrank ℂ W := (trace_toLin'_eq P).symm.trans (LinearMap.IsProj.trace
      ⟨fun x => (p1 _).1 ((mulVec_mulVec ..).trans (congrArg (· *ᵥ x) pp)), fun x k => (p1 x).2 k⟩)
    have t2 : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, m μ v (by simp) e⟩, fun k => v0 (congrArg Subtype.val k)⟩).ne'
    have aux_sym_9222 : (ρ y * P - μ • P).trace ∈ S.toAddSubgroup.comap (AddMonoidHom.mulLeft I) := by
      rw [trace_eq_sum_roots_charpoly]
      refine multiset_sum_mem _ fun ν k => by_contra fun n => ?_
      obtain ⟨w, aux_sym_6643, k⟩ := aux_sym_196.1 k
      have n0 : ν ≠ 0 := fun z => n (z ▸ zero_mem _)
      have f : P *ᵥ w = w := smul_right_injective _ n0 (show ν • _ = ν • _ by
        rw [← mulVec_smul, ← k, mulVec_mulVec, mul_sub, ← mul_assoc, st, mul_smul_comm, pp])
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, f, sub_eq_iff_eq_add, ← add_smul] at k
      exact aux_sym_6643 (disjoint_def.1 ((Module.End.eigenspaces_iSupIndep (ρ y).mulVecLin).disjoint_biSup (x := ν + μ)
        (y := {ν | I * (ν - μ) ∈ S}) fun z => n (by simpa using z)) w (mem_eigenspace_iff.2 k) ((p1 w).1 f))
    rw [trace_sub, t0, trace_smul, t1] at aux_sym_9222
    have := S.div_mem (neg_mem (show I * _ ∈ S from aux_sym_9222)) (natCast_mem S (Module.finrank ℂ W))
    rwa [zero_sub, mul_neg, neg_neg, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ t2] at this
  rw [trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun ν k => ?_
  obtain ⟨w, aux_sym_6643, k⟩ := aux_sym_196.1 k
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self ν
  have : I * s ∈ S := by
    by_cases z : ρ y *ᵥ w + s • w = 0
    · simpa using ev (-s) w aux_sym_6643 (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z)
    · exact ev s _ z (by rw [mulVec_add, mulVec_mulVec, k, mulVec_smul, smul_add, smul_smul, add_comm])
  rw [show s * s = -(I * s * (I * s)) by linear_combination s * s * I_mul_I]
  exact neg_mem (mul_mem this this)
theorem aux_sym_7017 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) {y : aux_sym_3583 H.n ℝ} (c : ad H.L ℝ y ^ 3 = -ad H.L ℝ y) :
    ∃ q : ℚ, (aux_sym_4062 φ *ᵥ y) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_4062 φ *ᵥ y = q := by
  have hc : ∀ Z, ad D.L ℂ ((aux_sym_4062 φ).map ofReal *ᵥ Z) * (aux_sym_4062 φ).map ofReal = (aux_sym_4062 φ).map ofReal * ad H.L ℂ Z := fun Z => by
    obtain ⟨u, v, rfl⟩ := aux_sym_9828 Z
    have r : ∀ x, ad D.L ℂ (aux_sym_135 (aux_sym_4062 φ *ᵥ x)) * (aux_sym_4062 φ).map ofReal = (aux_sym_4062 φ).map ofReal * ad H.L ℂ (aux_sym_135 x) :=
      fun x => by rw [complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, aux_eq_lem_124 a]
    rw [mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759]
    exact aux_eq_lem_3490 (r u) (aux_eq_lem_2081 I (r v))
  obtain ⟨q, e⟩ := aux_sym_138 (Rat.castHom ℂ).fieldRange (aux_sym_5248 D.L ℂ ∘ₗ ((aux_sym_4062 φ).map ofReal).mulVecLin) (fun u v =>
    (congrArg (ad D.L ℂ) (aux_sym_6373 (hc u) v).symm).trans (aux_eq_lem_5927 _ _)) (y := aux_sym_135 y) (by
      rw [complex_eq_lem_106]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans ((congrArg _ c).trans (map_neg ofRealHom.mapMatrix _)))
  refine ⟨q, ofReal_injective ?_⟩
  change (q : ℂ) = (ad D.L ℂ (_ *ᵥ _) * ad D.L ℂ (_ *ᵥ _)).trace at e
  rw [trace_eq_lem_82, ofReal_ratCast, e, ← eq_of_matrix_lem_759, complex_eq_lem_106, ← aux_eq_lem_11993]
  simp [trace]
theorem aux_lem_18108 : auxDef_12215 := fun H D φ s a => by
  have u := (det_ne_zero_lem_7 (R := ℚ) H.mem).isUnit
  obtain ⟨ω, e⟩ : ∃ ω, aux_sym_6671.aux_sym_9261 H.L ℚ * ω = φᵀ * aux_sym_6671.aux_sym_9261 D.L ℚ * φ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have w : ω ∈ aux_sym_6671.W.auxDef_2239 H := fun z => ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, e, ← neg_inj, ← neg_mul (_ * _) ω, ← aux_eq_lem_351, mul_assoc _ _ ω, e, Matrix.mul_assoc _ φ, a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, a, transpose_mul, Matrix.mul_assoc φᵀ,
      Matrix.mul_assoc φᵀ _ᵀ, aux_eq_lem_351, Matrix.mul_neg, Matrix.neg_mul])
  obtain ⟨r, f, p, f1, -⟩ := aux_sym_6671.aux_sym_10278.A.aux_lem_23334 H
  obtain ⟨i, n⟩ : ∃ i, f i *ᵥ H.y₀ ≠ 0 := by_contra fun k => s.1 (by
    rw [← one_mulVec H.y₀, ← f1, sum_mulVec]; exact Finset.sum_eq_zero fun i _ => by_contra fun n => k ⟨i, n⟩)
  obtain ⟨c, hc⟩ := (p i).2.2.2 _ (aux_sym_6529.aux_sym_7990.aux_sym_2907 w)
  have aux_sym_3044 : ad H.L ℝ (f i *ᵥ H.y₀) ^ 3 = -ad H.L ℝ (f i *ᵥ H.y₀) := by
    rw [(p i).1.ad, Commute.mul_pow ((p i).1 _).symm, H.mem.1, pow_three, (p i).2.1, (p i).2.1, mul_neg]
  have aux_sym_5270 := (aux_sym_1771 aux_sym_10665.P.aux_sym_4150).aux_lt_lem_13 n
  rw [aux_sym_6529.aux_sym_5268.aux_eq_lem_2690 (show ad H.L ℝ H.y₀ *ᵥ _ = 0 by rw [mulVec_mulVec, (p i).1, ← mulVec_mulVec, aux_sym_6513, mulVec_zero])] at aux_sym_5270
  replace hc : aux_sym_4062 ω *ᵥ f i *ᵥ H.y₀ = c • f i *ᵥ H.y₀ := by rw [mulVec_mulVec, hc, smul_mulVec]
  generalize f i *ᵥ H.y₀ = y at n aux_sym_3044 aux_sym_5270 hc
  obtain ⟨q, h⟩ := aux_sym_7017 a aux_sym_3044
  obtain ⟨q', h'⟩ := aux_sym_7017 (φ := (1 : aux_sym_5046 H.n ℚ)) (fun x => by simp) aux_sym_3044
  rw [aux_eq_lem_4667, one_mulVec] at h'
  replace h : y ⬝ᵥ ((aux_sym_4062 φ)ᵀ * aux_sym_6671.aux_sym_9261 D.L ℝ * aux_sym_4062 φ) *ᵥ y = q := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose, h]
  rw [← aux_sym_6529.aux_sym_5268.aux_eq_lem_3976, show (aux_sym_4062 φ)ᵀ = aux_sym_4062 φᵀ from rfl, ← aux_eq_lem_15563,
    ← aux_eq_lem_15563, ← e, aux_eq_lem_15563, aux_sym_6529.aux_sym_5268.aux_eq_lem_3976, ← mulVec_mulVec, hc, mulVec_smul, dotProduct_smul, h'] at h
  obtain rfl : c = (q / q' : ℚ) := by
    rw [Rat.cast_div]; exact eq_div_of_mul_eq (h' ▸ neg_ne_zero.1 aux_sym_5270.ne') h
  refine ⟨q / q', ?_⟩
  rw [← e, show ω = (q / q') • 1 from sub_eq_zero.1 (by_contra fun z => n (Top.AuxNs5526.matrix_injective_lem_10 (LinearMap.ker_eq_bot.2 (aux_sym_6529.aux_sym_5268.aux_lem_3428 s
    (aux_sym_6529.aux_sym_5268.aux_sym_840 w fun x => by simp) z)) (show aux_sym_4062 _ *ᵥ y = aux_sym_4062 _ *ᵥ 0 by
      rw [sub_eq_add_neg, ← neg_smul, aux_sym_6529.aux_sym_5268.eq_of_matrix_lem_295, aux_sym_6529.aux_sym_5268.eq_of_matrix_lem_110, aux_eq_lem_4667, add_mulVec, hc, smul_mulVec, one_mulVec, mulVec_zero,
        Rat.cast_neg, neg_smul, add_neg_cancel]))), mul_smul_comm, mul_one]

end aux_sym_4729.aux_sym_6445.aux_sym_8426
