module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart2
public import Proofs.MatrixLinear.CurveReductionMvpolyPolySupp
public import Proofs.ArtinGalois.CurveReductionDegLe
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart9

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

omit [IsAlgClosed k] [IsAlgClosed coreArithmeticDef_352] in
private theorem ArtinGaloisNs1984.artin_galois_lt_lem_818 {t : L} (ht : R.ArtinGaloisNs1984 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (core_arithmetic_eq_lem_15176 : R.artinGaloisDef_2 f < 1) : R.artinGaloisDef_2 (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
  · simp
  obtain ⟨c, hc⟩ := ht.matrix_linear_eq_lem_2412 core_arithmetic_eq_zero_lem_46
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := val_iff_lem_396.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.artinGaloisDef_2 (algebraMap k L c⁻¹) = R.artinGaloisDef_2 f := by
    have h := congrArg R.artinGaloisDef_2 e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have artin_galois_eq_lem_6832 : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [artin_galois_eq_lem_6832, Algebra.smul_def, map_mul, hvc]
  calc R.artinGaloisDef_2 f * R.artinGaloisDef_2 (d (c • f)) ≤ R.artinGaloisDef_2 f * 1 :=
        mul_le_mul_of_nonneg_left (val_iff_lem_396.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed coreArithmeticDef_352] in
private theorem ArtinGaloisNs1984.artin_galois_eq_lem_4766 {t : L} (ht : R.ArtinGaloisNs1984 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.combinatoricsGraphDef_30 f = R.combinatoricsGraphDef_30 g) :
    R.combinatoricsGraphDef_30 (d f) = R.combinatoricsGraphDef_30 (d g) := by
  have core_arithmetic_eq_lem_15176 : R.artinGaloisDef_2 (f - g) < 1 :=
    (val_iff_lem_16 (sub_mem hf hg)).1 (by rw [artin_galois_eq_lem_4492 hf hg, hfg, sub_self])
  have h := ht.artin_galois_lt_lem_818 d hd core_arithmetic_eq_lem_15176
  rw [map_sub] at h
  have h0 := (val_iff_lem_16 (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [artin_galois_eq_lem_4492 (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed coreArithmeticDef_352] in
theorem ArtinGaloisNs1984.artin_galois_mem_lem_498 {t : L} (ht : R.ArtinGaloisNs1984 t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ cont_sum_eq_lem_2 : Derivation coreArithmeticDef_352 MatrixLinearNs380 MatrixLinearNs380, ∀ f ∈ R.W, R.combinatoricsGraphDef_30 (d f) = cont_sum_eq_lem_2 (R.combinatoricsGraphDef_30 f) := by
  choose lift h_step_hyp_20754 hlift using R.artin_galois_exists_lem_348
  have hφ : ∀ f ∈ R.W, R.combinatoricsGraphDef_30 (d (lift (R.combinatoricsGraphDef_30 f))) = R.combinatoricsGraphDef_30 (d f) :=
    fun f hf => ht.artin_galois_eq_lem_4766 d hd (h_step_hyp_20754 _) hf (hlift _)
  let φ : MatrixLinearNs380 →ₗ[coreArithmeticDef_352] MatrixLinearNs380 :=
    { toFun := fun b => R.combinatoricsGraphDef_30 (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.combinatoricsGraphDef_30 (lift b + lift c) := by
          rw [polynomial_rings_eq_lem_3710 (h_step_hyp_20754 b) (h_step_hyp_20754 c), hlift, hlift]
        rw [e, hφ _ (add_mem (h_step_hyp_20754 b) (h_step_hyp_20754 c)), map_add,
          polynomial_rings_eq_lem_3710 (hd _ (h_step_hyp_20754 b)) (hd _ (h_step_hyp_20754 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.artin_galois_exists_lem_430 a
        have hs := artin_galois_mem_lem_782 hα (h_step_hyp_20754 b)
        have e : R.submoduleDef_212 α • b = R.combinatoricsGraphDef_30 (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (artin_galois_mem_lem_782 hα (hd _ (h_step_hyp_20754 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.combinatoricsGraphDef_30 (lift b * lift c) := by
      rw [polynomial_rings_eq_lem_2366 (h_step_hyp_20754 b) (h_step_hyp_20754 c), hlift, hlift]
    have hb := hd _ (h_step_hyp_20754 b)
    have hc := hd _ (h_step_hyp_20754 c)
    show R.combinatoricsGraphDef_30 (d (lift (b * c))) = b • R.combinatoricsGraphDef_30 (d (lift c)) + c • R.combinatoricsGraphDef_30 (d (lift b))
    rw [e, hφ _ (mul_mem (h_step_hyp_20754 b) (h_step_hyp_20754 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      polynomial_rings_eq_lem_3710 (mul_mem (h_step_hyp_20754 b) hc) (mul_mem (h_step_hyp_20754 c) hb), polynomial_rings_eq_lem_2366 (h_step_hyp_20754 b) hc,
      polynomial_rings_eq_lem_2366 (h_step_hyp_20754 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem ArtinGaloisNs1984.artin_galois_prop_lem_38 {x : L} (hx : R.ArtinGaloisNs1984 x) (hs : IsDerivCoeffExistsPred2 k x)
    (hs' : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) : R.ArtinGaloisNs92 x := by
  obtain ⟨y, hy, hfr⟩ := hx.finrank_eq_lem_8 hs'
  have hmem : ∀ f ∈ R.W, matrixLinearDef_196 k x f ∈ R.W := fun f hf =>
    hfr.artin_galois_mem_lem_1104 hy hs' (matrixLinearDef_196 k x) (by rw [artin_galois_eq_lem_9070 hs]; exact one_mem _) hf
  obtain ⟨cont_sum_eq_lem_2, hdb⟩ := hx.artin_galois_mem_lem_498 (matrixLinearDef_196 k x) hmem
  have h1 : cont_sum_eq_lem_2 (R.combinatoricsGraphDef_30 x) = 1 := by rw [← hdb x hx.mem, artin_galois_eq_lem_9070 hs, val_le_lem_132]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, artin_galois_eq_lem_10390 hs' cont_sum_eq_lem_2, Derivation.smul_apply, h1, one_smul]

private theorem deg_le_lem_2 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem ArtinGaloisNs20.artin_galois_exists_lem_326 (h : R.ArtinGaloisNs20) :
    ∃ x, R.ArtinGaloisNs1984 x ∧ IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) := by
  classical
  obtain ⟨t, ht⟩ := h.prop_fld_1206
  obtain ⟨Q, hQ⟩ := prime_spectrum_ideal_prop_lem ht.transcendental (0 : coreArithmeticDef_352)
  have h_step_hyp_45786 : Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := artin_galois_exists_lem_156 ht.transcendental h_step_hyp_45786
  obtain ⟨m₁, hm₁⟩ := ht.artin_galois_exists_lem_320 h.finrank_mem_lem_8
  set m := max m₀ m₁
  obtain ⟨b, hbL, polynomial_rings_eq_lem_496, h_eq_hyp_9456, h_le_hyp_6578⟩ := hm₀ m (le_max_left _ _) (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻.support
  obtain ⟨a, h_lt_hyp_154, h_step_hyp_27878, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have h_step_hyp_53628 : Transcendental coreArithmeticDef_352 b := by
    rw [artin_galois_iff_lem_116]
    rintro ⟨c, rfl⟩
    rw [CoreArithmeticNs226.artin_galois_ne_zero_lem_566] at h_eq_hyp_9456
    exact zero_ne_one h_eq_hyp_9456
  have hle : m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻ ≤ (val_iff_lem_160 coreArithmeticDef_352 b)⁻ := by
    intro P
    by_cases hP : P ∈ (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((artin_galois_iff_lem_302).2 h_step_hyp_45786)
      have h_step_hyp_30152 := h_le_hyp_6578 P hP hPQ
      rw [← supp_eq_lem_4] at h_step_hyp_30152
      rw [negPart_def (val_iff_lem_160 coreArithmeticDef_352 b), Finsupp.sup_apply, Finsupp.neg_apply, h_step_hyp_30152, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (val_iff_lem_160 coreArithmeticDef_352 b)) P
  refine ⟨a, artin_galois_prop_of_deg_lem (hab ▸ h_step_hyp_53628) (nsmul_nonneg (negPart_nonneg _) m) h_lt_hyp_154 ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.deg_eq_lem_112, ← map_nsmul]
    exact deg_le_lem_2 hle
  · rw [hab]
    exact ⟨h_step_hyp_53628, separable_ne_zero_lem Q h_eq_hyp_9456⟩

theorem ArtinGaloisNs20.artin_galois_exists_lem_418 [CharZero k] (h : R.ArtinGaloisNs20) : ∃ x, R.ArtinGaloisNs92 x := by
  obtain ⟨x, hx, hs'⟩ := h.artin_galois_exists_lem_326
  have matrix_linear_mem_lem_1702 := matrix_linear_eq_lem_2086 hx.transcendental
  have := separable_exists_lem_6 matrix_linear_mem_lem_1702
  exact ⟨x, hx.artin_galois_prop_lem_38 ⟨matrix_linear_mem_lem_1702, inferInstance⟩ hs'⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
