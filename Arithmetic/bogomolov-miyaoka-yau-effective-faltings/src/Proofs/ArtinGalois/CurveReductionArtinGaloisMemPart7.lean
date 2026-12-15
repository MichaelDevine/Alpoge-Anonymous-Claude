module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolySupp
public import Proofs.MatrixLinear.CurveReductionSumLeFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem artin_galois_mem_lem_708 {c : F} {u : L} (hc : R.artinGaloisDef_2 (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.combinatoricsGraphDef_30 (algebraMap F L c * u) = R.submoduleDef_212 (algebraMap F k c) • R.combinatoricsGraphDef_30 u := by
  have h_step_hyp_42952 : algebraMap F L c ∈ R.W := val_iff_lem_396.mpr hc
  refine ⟨mul_mem h_step_hyp_42952 hu, ?_⟩
  rw [polynomial_rings_eq_lem_2366 h_step_hyp_42952 hu, IsScalarTower.algebraMap_apply F k L, artin_galois_eq_lem_10354, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem artin_galois_eq_zero_lem_76 : R.submoduleDef_212 1 = 1 := by
  apply (algebraMap coreArithmeticDef_352 MatrixLinearNs380).injective
  rw [← artin_galois_eq_lem_10354, map_one, map_one, val_le_lem_132]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem sum_eq_zero_lem_136 : R.submoduleDef_212 0 = 0 := by
  apply (algebraMap coreArithmeticDef_352 MatrixLinearNs380).injective
  rw [← artin_galois_eq_lem_10354, map_zero, map_zero, polynomial_rings_eq_zero_lem_280]

theorem artin_galois_prop_of_sum_lem_28 {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.MatrixLinearNs2368 u)
    {constantZero : L} (hB0 : R.artinGaloisDef_2 constantZero = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, constantZero * g a = ∑ q, algebraMap F L (w a q) * u q)
    (core_arithmetic_eq_lem_15176 : ∀ a q, R.artinGaloisDef_2 (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (matrix_eq_zero_lem_168 : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.MatrixLinearNs2368 g := by
  have h_mem_hyp_2348 : constantZero ∈ R.W := val_iff_lem_396.mpr hB0.le
  have h_ne_zero_hyp_14 : constantZero ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have h_abs_hyp_36 : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (artin_galois_mem_lem_708 (core_arithmetic_eq_lem_15176 a q) (hu.mem q)).1
  have h_mem_hyp_1238 : ∀ a, constantZero * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => h_abs_hyp_36 a q
  have h_mem_hyp_906 : ∀ a, g a ∈ R.W := fun a => by
    have := (artin_galois_mem_lem_960 (h_mem_hyp_1238 a) hB0).1
    rwa [mul_div_cancel_left₀ _ h_ne_zero_hyp_14] at this
  refine ⟨h_mem_hyp_906, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.combinatoricsGraphDef_30 (constantZero * g a) =
      ∑ q, R.submoduleDef_212 (algebraMap F k (w a q)) • R.combinatoricsGraphDef_30 (u q) := fun a => by
    rw [hg a, sum_mem_lem_1140 fun q _ => h_abs_hyp_36 a q]
    exact Finset.sum_congr rfl fun q _ => (artin_galois_mem_lem_708 (core_arithmetic_eq_lem_15176 a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.submoduleDef_212 (algebraMap F k (w a q))) • R.combinatoricsGraphDef_30 (u q) = 0 := by
    have h1 : ∑ a, l a • R.combinatoricsGraphDef_30 (constantZero * g a) = R.combinatoricsGraphDef_30 constantZero * ∑ a, l a • R.combinatoricsGraphDef_30 (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [polynomial_rings_eq_lem_2366 h_mem_hyp_2348 (h_mem_hyp_906 a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [matrix_eq_zero_lem_168] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [artin_galois_eq_zero_lem_76] using hc
  · intro a _ hab
    simp [hab, sum_eq_zero_lem_136]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem IsFrame.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := matrix_linear_eq_lem_2086 h.val_fld_4866.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem coeff_prop_of_nat_deg_sum_lem_12 {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem IsFrame.sum_exists_lem_138 [CoreArithmeticNs2252 k L]
    (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.artinGaloisDef_2 (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.matrix_linear_prop_lem F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.matrix_linear_eq_lem_2412 F (h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hP)
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 (mul_ne_zero (C_ne_zero.mpr core_arithmetic_exists_lem_828) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem IsFrame.finrank_eq_of_submodule_lem_30 [CoreArithmeticNs2252 k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.MatrixLinearNs2368 fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, h_step_hyp_31994, hc⟩ := h.sum_exists_lem_138 (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have mvpoly_poly_coeff_eq_lem_106 : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_prop_of_nat_deg_sum_lem_12 (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun mvpoly_poly_coeff_eq_lem_106 f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, matrix_eq_zero_lem_168, core_arithmetic_eq_lem_15176⟩ := finrank_exists_of_submodule_lem_14 (R.artinGaloisDef_2.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.MatrixLinearNs2368 fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.lin_indep_eq_lem_102.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have h_step_hyp_7524 : R.MatrixLinearNs2368 fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine artin_galois_prop_of_sum_lem_28 hu h_step_hyp_31994 (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => core_arithmetic_eq_lem_15176 a q)
      (J := J) (fun a b => matrix_eq_zero_lem_168 a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert h_step_hyp_7524.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem ArtinGaloisNs2934.finrank_eq_of_submodule_lem_30 [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] (h : R.ArtinGaloisNs2934 K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.MatrixLinearNs2368 fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.finrank_matrix_exists_of_submodule_lem
  exact hy.finrank_eq_of_submodule_lem_30 E

theorem ArtinGaloisNs1984.finrank_eq_of_submodule_lem_2 [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {t : L} (h : R.ArtinGaloisNs1984 t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional coreArithmeticDef_352 (R.submoduleSubmoduleDef_6 E) ∧ finrank coreArithmeticDef_352 (R.submoduleSubmoduleDef_6 E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.finrank_matrix_exists_of_submodule_lem
  have hy' : R.IsFrame (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := IsFrame.finrank_eq_of_submodule_lem_30 (F := k) hy' E
  have matrix_linear_eq_zero_lem_1192 : R.MatrixLinearNs2368 fun a => (e a : L) := by simpa using he
  have h_mem_hyp_2074 : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.submoduleSubmoduleDef_6 E = Submodule.span coreArithmeticDef_352 (Set.range fun a => R.combinatoricsGraphDef_30 (e a : L)) :=
    (congrArg R.submoduleSubmoduleDef_6 h_mem_hyp_2074).symm.trans matrix_linear_eq_zero_lem_1192.submodule_eq_lem_462
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite coreArithmeticDef_352 (Set.finite_range _)
  · rw [hres, finrank_span_eq_card matrix_linear_eq_zero_lem_1192.linearIndependent, Fintype.card_fin]

theorem ArtinGaloisNs1984.finrank_le_of_submodule_lem_6 [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {t : L} (h : R.ArtinGaloisNs1984 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule coreArithmeticDef_352 MatrixLinearNs380} [FiniteDimensional coreArithmeticDef_352 E']
    (hE : ∀ f ∈ E, R.combinatoricsGraphDef_30 f ∈ E') : finrank k E ≤ finrank coreArithmeticDef_352 E' := by
  rw [← (h.finrank_eq_of_submodule_lem_2 E).2]
  exact Submodule.finrank_mono (artin_galois_iff_of_submodule_lem.mpr hE)

theorem ArtinGaloisNs1984.artin_galois_eq_of_finrank_submodule_lem [CoreArithmeticNs2252 k L] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {t : L} (h : R.ArtinGaloisNs1984 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule coreArithmeticDef_352 MatrixLinearNs380} [FiniteDimensional coreArithmeticDef_352 E']
    (hE : ∀ f ∈ E, R.combinatoricsGraphDef_30 f ∈ E') (hd : finrank coreArithmeticDef_352 E' ≤ finrank k E) : R.submoduleSubmoduleDef_6 E = E' :=
  Submodule.eq_of_le_of_finrank_le (artin_galois_iff_of_submodule_lem.mpr hE) ((h.finrank_eq_of_submodule_lem_2 E).2 ▸ hd)

end MatrixLinearNs112

end Arithmetic2.CurveReduction
