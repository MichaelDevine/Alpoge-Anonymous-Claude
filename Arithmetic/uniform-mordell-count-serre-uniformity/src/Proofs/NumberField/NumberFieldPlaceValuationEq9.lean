module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank15

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem exp_eq_of_nnreal_lem {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem norm_lem_16 (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def normDef_32 :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [norm_lem_16, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, exp_eq_of_nnreal_lem,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] normDef_32

private theorem aux_lem_15028 : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] aux_lem_15028

private theorem alg_hom_norm_eq_lem_5 (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have aux_sym_6589 : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    norm_lem_16, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log aux_sym_6589]

private abbrev auxDef_8221 := AlgebraicClosure (w.adicCompletion F)

private noncomputable def algHomDef_196 :
    AlgebraicClosure F →ₐ[F] auxDef_8221 w :=
  IsAlgClosed.lift

private theorem aux_injective_lem_328 : Function.Injective (algHomDef_196 w) :=
  (algHomDef_196 w).toRingHom.injective

private theorem mem_of_poly_aeval_lem {q : F[X]} (hq : q ≠ 0) {z : auxDef_8221 w}
    (hz : aeval z q = 0) : z ∈ Set.range (algHomDef_196 w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have aux_sym_5102 : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (algHomDef_196 w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) aux_sym_5102
  exact ⟨y, hy⟩

private theorem aux_lem_17797 (τ : auxDef_8221 w ≃ₐ[w.adicCompletion F]
    auxDef_8221 w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, algHomDef_196 w (σ a) = τ (algHomDef_196 w a) := by
  let ι := algHomDef_196 w
  let g : AlgebraicClosure F →ₐ[F] auxDef_8221 w :=
    ((τ.restrictScalars F : auxDef_8221 w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := mem_of_poly_aeval_lem w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (aux_injective_lem_328 w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (aux_injective_lem_328 w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def auxDef_1934 : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (auxDef_8221 w) (algHomDef_196 w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (auxDef_8221 w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (auxDef_8221 w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (aux_injective_lem_328 w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem aux_eq_lem_9886 {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (algHomDef_196 w a) =
      minpoly (w.adicCompletion F) (algHomDef_196 w b)) :
    auxDef_1934 w a = auxDef_1934 w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def algHomDef_27 : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (algHomDef_196 w (σ a)) =
    minpoly (w.adicCompletion F) (algHomDef_196 w a)}

private theorem alg_hom_norm_lem_2 (x : F) :
    auxDef_1934 w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (auxDef_8221 w), spectralNorm_extends]

private theorem aux_lem_11219 (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ algHomDef_27 w, σ x = y) ∧
        auxDef_1934 w (∏ y ∈ s, y) = auxDef_1934 w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := algHomDef_196 w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have h_step_27069 : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ algHomDef_27 w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (auxDef_8221 w)).mp hy
      obtain ⟨σ, hσ⟩ := aux_lem_17797 w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], aux_injective_lem_328 w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, aux_injective_lem_328 w⟩ =
      (P.aroots (auxDef_8221 w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h_step_49800 := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero h_step_27069, by rw [← h_step_49800]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have h_step_50983 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := mem_of_poly_aeval_lem w hq h_step_50983
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, aux_injective_lem_328 w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, h_step_50983, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_step_27069) hz
          (minpoly.monic h_step_27069)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, aux_injective_lem_328 w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := auxDef_8221 w)
        (minpoly.irreducible h_step_27069).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := alg_hom_norm_eq_lem_5 w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have aux_sym_3246 : ∀ y ∈ s, auxDef_1934 w y = auxDef_1934 w x := fun y hy =>
    aux_eq_lem_9886 w (Finset.mem_filter.mp hy).2
  rw [alg_hom_norm_lem_2, hc, map_prod, Finset.prod_congr rfl aux_sym_3246, Finset.prod_const, hcard]
  change spectralNorm K (auxDef_8221 w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos h_step_27069).ne']

theorem aux_lem_28432 : numberFieldDef_105 := by
  intro F _ _ w
  refine ⟨auxDef_1934 w, algHomDef_27 w, ?_, fun a => rfl, ?_, ?_, aux_lem_11219 w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have aux_sym_6589 : w.valuation F x ≠ 0 := by simpa using hx
    rw [alg_hom_norm_lem_2, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, norm_lem_16, ← WithZero.exp_log aux_sym_6589, exp_eq_of_nnreal_lem, aux_sym_7900, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact aux_eq_lem_9886 w (hσ a)

end Construction

end AuxNs3019
