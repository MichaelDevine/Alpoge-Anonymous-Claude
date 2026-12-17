module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq7
public import Proofs.Valuation.ValuationDetFinrankLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem alg_hom_eq_lem_211 {c : F} {u : L} (hc : R.valuationDef (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.aux_sym_269 (algebraMap F L c * u) = R.auxDef_8635 (algebraMap F k c) • R.aux_sym_269 u := by
  have h_step_37944 : algebraMap F L c ∈ R.W := aux_iff_lem_1694.mpr hc
  refine ⟨mul_mem h_step_37944 hu, ?_⟩
  rw [aux_eq_lem_5377 h_step_37944 hu, IsScalarTower.algebraMap_apply F k L, alg_hom_eq_lem_411, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem aux_eq_lem_1895 : R.auxDef_8635 1 = 1 := by
  apply (algebraMap aux_sym_1352 aux_sym_1288).injective
  rw [← alg_hom_eq_lem_411, map_one, map_one, aux_eq_lem_7411]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem aux_eq_zero_lem_1126 : R.auxDef_8635 0 = 0 := by
  apply (algebraMap aux_sym_1352 aux_sym_1288).injective
  rw [← alg_hom_eq_lem_411, map_zero, map_zero, aux_eq_zero_lem_1071]

theorem of_alg_hom_sum_lem_4 {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.AuxNs5679 u)
    {aux_sym_9577 : L} (hB0 : R.valuationDef aux_sym_9577 = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, aux_sym_9577 * g a = ∑ q, algebraMap F L (w a q) * u q)
    (aux_sym_6589 : ∀ a q, R.valuationDef (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (aux_sym_5952 : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.AuxNs5679 g := by
  have h_step_30538 : aux_sym_9577 ∈ R.W := aux_iff_lem_1694.mpr hB0.le
  have h_step_621 : aux_sym_9577 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have h_step_12338 : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (alg_hom_eq_lem_211 (aux_sym_6589 a q) (hu.mem q)).1
  have h_step_15167 : ∀ a, aux_sym_9577 * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => h_step_12338 a q
  have h_step_11129 : ∀ a, g a ∈ R.W := fun a => by
    have := (aux_eq_lem_11679 (h_step_15167 a) hB0).1
    rwa [mul_div_cancel_left₀ _ h_step_621] at this
  refine ⟨h_step_11129, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.aux_sym_269 (aux_sym_9577 * g a) =
      ∑ q, R.auxDef_8635 (algebraMap F k (w a q)) • R.aux_sym_269 (u q) := fun a => by
    rw [hg a, sum_eq_of_finset_lem_95 fun q _ => h_step_12338 a q]
    exact Finset.sum_congr rfl fun q _ => (alg_hom_eq_lem_211 (aux_sym_6589 a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.auxDef_8635 (algebraMap F k (w a q))) • R.aux_sym_269 (u q) = 0 := by
    have h1 : ∑ a, l a • R.aux_sym_269 (aux_sym_9577 * g a) = R.aux_sym_269 aux_sym_9577 * ∑ a, l a • R.aux_sym_269 (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [aux_eq_lem_5377 h_step_30538 (h_step_11129 a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [aux_sym_5952] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [aux_eq_lem_1895] using hc
  · intro a _ hab
    simp [hab, aux_eq_zero_lem_1126]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem AuxNs564.aeval_ne_zero_lem_27 (h : R.AuxNs564 (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := aux_lem_4948 h.fld_2138.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem coeff_aeval_eq_of_poly_lem_7 {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem AuxNs564.poly_alg_hom_ne_zero_lem_9 [aux_sym_6047 k L]
    (h : R.AuxNs564 (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.valuationDef (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.aux_lem_27 F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.aux_eq_lem_3014 F (h.aeval_ne_zero_lem_27 hP)
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.aeval_ne_zero_lem_27 (mul_ne_zero (C_ne_zero.mpr aux_sym_6653) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem AuxNs564.finrank_alg_hom_exists_of_submodule_lem [aux_sym_6047 k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.AuxNs564 (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.AuxNs5679 fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, h_step_28211, hc⟩ := h.poly_alg_hom_ne_zero_lem_9 (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have aux_sym_5060 : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_aeval_eq_of_poly_lem_7 (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun aux_sym_5060 f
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
  obtain ⟨e', J, aux_sym_5952, aux_sym_6589⟩ := finrank_le_of_submodule_lem_20 (R.valuationDef.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.AuxNs5679 fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.aux_lem_33136.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have h_step_6597 : R.AuxNs5679 fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine of_alg_hom_sum_lem_4 hu h_step_28211 (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => aux_sym_6589 a q)
      (J := J) (fun a b => aux_sym_5952 a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert h_step_6597.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem AuxNs6404.finrank_alg_hom_exists_of_submodule_lem [aux_sym_6047 k L] [aux_sym_6047 aux_sym_1352 aux_sym_1288] (h : R.AuxNs6404 K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.AuxNs5679 fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.aux_exists_lem_370
  exact hy.finrank_alg_hom_exists_of_submodule_lem E

theorem AuxNs4300.finrank_eq_of_submodule_lem [aux_sym_6047 k L] [aux_sym_6047 aux_sym_1352 aux_sym_1288] {t : L} (h : R.AuxNs4300 t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional aux_sym_1352 (R.submoduleDef_56 E) ∧ finrank aux_sym_1352 (R.submoduleDef_56 E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.aux_exists_lem_370
  have hy' : R.AuxNs564 (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := AuxNs564.finrank_alg_hom_exists_of_submodule_lem (F := k) hy' E
  have aux_sym_7719 : R.AuxNs5679 fun a => (e a : L) := by simpa using he
  have h_step_26873 : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.submoduleDef_56 E = Submodule.span aux_sym_1352 (Set.range fun a => R.aux_sym_269 (e a : L)) :=
    (congrArg R.submoduleDef_56 h_step_26873).symm.trans aux_sym_7719.submodule_lem_28
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite aux_sym_1352 (Set.finite_range _)
  · rw [hres, finrank_span_eq_card aux_sym_7719.linearIndependent, Fintype.card_fin]

theorem AuxNs4300.finrank_le_of_submodule_lem_5 [aux_sym_6047 k L] [aux_sym_6047 aux_sym_1352 aux_sym_1288] {t : L} (h : R.AuxNs4300 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule aux_sym_1352 aux_sym_1288} [FiniteDimensional aux_sym_1352 E']
    (hE : ∀ f ∈ E, R.aux_sym_269 f ∈ E') : finrank k E ≤ finrank aux_sym_1352 E' := by
  rw [← (h.finrank_eq_of_submodule_lem E).2]
  exact Submodule.finrank_mono (iff_of_submodule_lem_4.mpr hE)

theorem AuxNs4300.eq_of_finrank_submodule_lem [aux_sym_6047 k L] [aux_sym_6047 aux_sym_1352 aux_sym_1288] {t : L} (h : R.AuxNs4300 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule aux_sym_1352 aux_sym_1288} [FiniteDimensional aux_sym_1352 E']
    (hE : ∀ f ∈ E, R.aux_sym_269 f ∈ E') (hd : finrank aux_sym_1352 E' ≤ finrank k E) : R.submoduleDef_56 E = E' :=
  Submodule.eq_of_le_of_finrank_le (iff_of_submodule_lem_4.mpr hE) ((h.finrank_eq_of_submodule_lem E).2 ▸ hd)

end AuxNs353

end aux_sym_5167.aux_sym_3096
