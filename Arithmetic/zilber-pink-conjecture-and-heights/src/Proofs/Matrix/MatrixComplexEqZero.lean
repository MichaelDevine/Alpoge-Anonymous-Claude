import Proofs.Matrix.MatrixTraceComplex6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex
variable {D : AuxStruct54} (K : aux_sym_2962.AuxStruct76 D) {e Ψ g g' g₂ g₂' z z' : aux_sym_5046 D.n ℂ} {J J' J₂ h_step_24015 : aux_sym_5046 K.N ℂ} (m : aux_sym_7899 e Ψ) (p : aux_sym_3628 e g g' J J')
include m
omit K in
theorem aux_sym_7899.pp : e * D.aux_sym_68 D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.aux_sym_905 D.y₀ * e = 0 := (m.c _).symm.trans m.aux_sym_3129
  simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, aux_sym_5116 m.aux_sym_3129, m.aux_sym_3129, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem aux_sym_7899.aux_sym_2 : e * aux_sym_2 K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← aux_eq_lem_7912, aux_sym_5116 m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, aux_sym_5116 m.pp.2.1, Matrix.zero_mul],
    by rw [← aux_eq_lem_13427, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem aux_sym_7899.e2 {x : aux_sym_3583 D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, aux_eq_lem_10312, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [AuxStruct54.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, aux_sym_5116 a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem aux_sym_3783 : e * R (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J')))ᵀ * aux_sym_9261 D.L ℂ * e = 0 :=
  complex_eq_zero_lem_4 m.c (by rw [aux_sym_5116 p.eg.1, aux_sym_5116 (m.aux_sym_2 K).1, Matrix.zero_mul]) (by rw [aux_sym_5116 p.eg.1, aux_sym_5116 (m.aux_sym_2 K).2.1, Matrix.zero_mul])
theorem aux_sym_178 : let S := S' (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (aux_sym_5116 (aux_sym_3783 K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(aux_sym_3783 K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, aux_eq_lem_2381 p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, trace_complex_eq_lem_5 K p.aux_sym_4775,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, aux_sym_5116 u, one_mul, aux_sym_5116 m.aux_sym_6886, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.aux_sym_2758, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.aux_sym_2758, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem aux_sym_62 : aux_sym_4202 K e g J J' * matrixComplexDef_89 K e Ψ g g' J J' = 1 := by
  rw [aux_sym_4202, matrixComplexDef_89, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.aux_sym_2758]
  exact (congrArg (· + e) (aux_sym_178 K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : aux_sym_3628 e g₂ g₂' J₂ h_step_24015) (h : aux_sym_10576 D.L z) (u : z * z' = 1) (hs : g₂ * (aux_sym_2 K * J₂ᵀ) = z * (g * (aux_sym_2 K * Jᵀ)))
    (hy : g₂ *ᵥ aux_sym_135 D.y₀ = z *ᵥ g *ᵥ aux_sym_135 D.y₀) : e * z = z * e ∧ aux_sym_4202 K e g₂ J₂ h_step_24015 = (z * (1 - e) + e) * aux_sym_4202 K e g J J' ∧
      matrixComplexDef_89 K e Ψ g₂ g₂' J₂ h_step_24015 * (z * (1 - e) + e) = matrixComplexDef_89 K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * aux_sym_9261 D.L ℂ * (z * (1 - e) + e) = aux_sym_9261 D.L ℂ := by
  have aux_sym_2424 := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * h_step_24015) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have aux_sym_5270 : aux_sym_10576 D.L k := hk ▸ (q.hm.aux_decl_130 q.gg).mul (h.mul p.hm)
    have aux_sym_2730 := aux_sym_5270.aux_sym_9261 (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, aux_sym_5116 p.gg, aux_sym_5116 u, one_mul, aux_sym_2424])
    have aux_sym_5702 : k * D.aux_sym_905 D.y₀ = D.aux_sym_905 D.y₀ * k := by
      have := aux_sym_5270 (aux_sym_135 D.y₀)
      rwa [show k *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, aux_sym_2424, one_mulVec]] at this
    have aux_sym_4428 : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [AuxStruct54.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, aux_sym_5116 aux_sym_5702, aux_sym_5702]
    have aux_sym_1211 : aux_sym_2 K * J₂ᵀ = k * (aux_sym_2 K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, aux_sym_5116 aux_sym_2424, Matrix.one_mul]
    have aux_sym_1197 : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (aux_sym_9261 D.L ℂ * k)) aux_sym_1211
      rw [mul_assoc] at aux_sym_2730
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, aux_sym_2730, aux_sym_5116 (complex_eq_lem_727 K), complex_eq_lem_727] using this
    have ak' : K.A * k = h_step_24015 * (J * K.A) := by rw [← aux_sym_1197, aux_sym_5116 q.aux_sym_4775, Matrix.one_mul]
    have : k * (K.B * J') = K.B * h_step_24015 := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, aux_sym_5116 aux_sym_4428, ← K.aux_sym_1303.2]
      simp only [Matrix.mul_assoc, aux_sym_5116 ak', aux_sym_5116 K.aux_sym_1303.1, Matrix.one_mul, mul_eq_one_comm.1 p.aux_sym_4775, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, aux_sym_5116 q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := aux_sym_178 K m p
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_sym_178 K m q
  obtain ⟨c1, c2⟩ := aux_sym_3783 K m p
  have aux_sym_10146 := (aux_sym_3783 K m q).2
  rw [aux_sym_4202, matrixComplexDef_89, aux_sym_4202, matrixComplexDef_89]
  rw [hs, ht] at aux_sym_8407 aux_sym_6691 aux_sym_7089 aux_sym_4226 aux_sym_10146 ⊢
  have s := aux_eq_lem_2381 (s := g * (aux_sym_2 K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (aux_sym_2 K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (aux_sym_2 K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← aux_sym_6135, aux_sym_5116 s.symm, mul_assoc, aux_sym_5116 aux_sym_8407, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← aux_sym_4226, mul_assoc, aux_sym_5116 s, mul_assoc, a2, mul_zero, mul_zero]
  have aux_sym_3994 : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have aux_sym_7073 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.aux_sym_2758, sub_self]
  have aux_sym_8275 : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, aux_sym_3994, mul_one, one_mul]
  have aux_sym_8706 := h.aux_sym_9261 u
  have aux_sym_8806 : (1 - e)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, complex_eq_lem_246 m.c, mul_sub, one_mul, mul_one]
  refine ⟨aux_sym_3994, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (aux_eq_lem_10700 h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, aux_sym_7073, mul_zero, zero_add, m.aux_sym_2758]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← aux_sym_6135, aux_sym_5116 s.symm, mul_assoc, aux_sym_5116 aux_sym_4226, ← mul_assoc, ← aux_sym_8275, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.aux_sym_2758, Matrix.mul_assoc _ σ₂, mul_add, t, aux_sym_9087, Matrix.mul_add, aux_sym_10146, add_zero, (aux_eq_lem_10700 h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), aux_sym_5116 aux_sym_8706, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * aux_sym_9261 D.L ℂ * e = 0 := by rw [aux_sym_8275, transpose_mul, mul_assoc, mul_assoc, aux_sym_5116 aux_sym_8806, mul_assoc, aux_sym_7073, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, complex_eq_lem_246 m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.aux_sym_2758, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), aux_sym_5116 aux_sym_8706, aux_sym_5116 aux_sym_8806, mul_assoc, mul_sub (1 - e), aux_sym_7073, add_zero, ← mul_add]
    simp
theorem aux_decl_311 (v : aux_sym_3583 D.n ℂ) : ((∃ u, g *ᵥ aux_sym_2 K *ᵥ u = v) ↔ ∃ u, (aux_sym_4202 K e g J J' * AuxNs238 K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (aux_sym_4202 K e g J J' * AuxNs78 K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : aux_sym_4202 K e g J J' * AuxNs238 K = g * (aux_sym_2 K * (Jᵀ * (K.Bᵀ * aux_sym_9261 D.L ℂ))) := by
    simp only [aux_sym_4202, R, AuxNs238, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * aux_sym_4202 K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [aux_sym_4202, (aux_eq_lem_10700 p.hm).1, mul_fromCols, aux_sym_5116 u, Matrix.one_mul, mul_fromCols, aux_eq_lem_14302, ← p.eg.2, aux_sym_5116 u, one_mul, (m.aux_sym_2 K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨aux_sym_2 K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨matrixComplexDef_89 K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (aux_sym_2 K), complex_eq_lem_674, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.aux_sym_4775, transpose_one, one_mulVec]
  · have o : aux_sym_4202 K e g J J' *ᵥ matrixComplexDef_89 K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, aux_sym_62 K m p, one_mulVec]
    generalize matrixComplexDef_89 K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.aux_sym_4775, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [AuxNs78, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [AuxNs78, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end aux_sym_4729.AuxNs475.AuxStruct153
