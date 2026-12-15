import Proofs.ArtinGalois.PArtinGaloisNs3170
import Proofs.MatrixLinear.MatrixLinearNs1384MatrixLinearIff
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs1922.P
open IntermediateField Set UniformBounds UniformBounds.MatrixLinearNs1384 UniformPoints2.P MatrixLinearNs2160.MatrixLinearNs718.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem submodule_iff_lem_40 {g : K} : g ∈ ArtinGaloisNs3170 K D m ↔ algebraMap K N g ∈ CombinatoricsGraphNs470 D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((CombinatoricsGraphNs470 D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem IsConvexMeasureLePred102 (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : MatrixLinearRingNs4 k O) : MatrixLinearRingNs4 k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (f : ArtinGaloisNs1316 (k := k) (algebraMap K N ∘ z) D)
include matrixLinearDef_1116 f
theorem polynomialRingsDef_124 (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (matrixLinearDef_1116 k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem matrix_det_mem_lem_6 (s : N ≃ₐ[K] N) (u : σ → N) : IsDerivExistsPred14 D (s ∘ u) = s (IsDerivExistsPred14 D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => polynomialRingsDef_124 matrixLinearDef_1116 f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem core_arithmetic_eq_lem_90 (s : N ≃ₐ[K] N) {g : N} (h : g ∈ CombinatoricsGraphNs470 D m) : s g ∈ CombinatoricsGraphNs470 D m := matrix_linear_iff_lem_834.2 fun O o => by
  obtain ⟨u, p, q⟩ := matrix_linear_iff_lem_834.1 h _ (IsConvexMeasureLePred102 s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [matrix_det_mem_lem_6 matrixLinearDef_1116 f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem artin_galois_iff_lem_284 (f' : ArtinGaloisNs1316 (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ ArtinGaloisNs3170 K D m ↔ c ^ m * g ∈ ArtinGaloisNs3170 K D' m := by
  obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 f.tb f'.tb
  obtain ⟨c0, hc⟩ := (matrixLinearDef_1116 k N f.fg σ _ f.tb).2 _ _ (matrix_linear_eq_lem_3746 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (IsDerivExistsPred14 (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (matrix_det_mem_lem_6 matrixLinearDef_1116 (z := z' ∘ e) (matrix_linear_eq_lem_3746 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [submodule_iff_lem_40, submodule_iff_lem_40, matrix_linear_iff_lem_834, matrix_linear_iff_lem_834]
  refine forall₂_congr fun O _ => ?_
  rw [← matrix_linear_iff_lem_538 D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit matrixLinearDef_1116 f in
theorem submoduleDef_162 {ι : Type} [Fintype ι] {x : ι → K} {g : K} : ArtinGaloisNs636 D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ ArtinGaloisNs3170 K D m ∧ ∀ i, x i * g ∈ ArtinGaloisNs3170 K D m := by
  simp only [matrix_linear_iff_lem_1250, submodule_iff_lem_40, map_mul, Function.comp_apply]
theorem artin_galois_exists_lem_422 : MatrixLinearNs2718 k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ ArtinGaloisNs3170 K D m ∧ ∀ i, y i * g ∈ ArtinGaloisNs3170 K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, matrixLinearDef_936, h⟩
    obtain ⟨c, c0, hc⟩ := artin_galois_iff_lem_284 matrixLinearDef_1116 f' f
    obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) matrixLinearDef_936, (hc m g).1 (submoduleDef_162.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((submoduleDef_162.1 h).2 _)⟩
  · rintro ⟨y, tb, g, matrixLinearDef_936, h⟩
    obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := artin_galois_iff_lem_284 matrixLinearDef_1116 f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) matrixLinearDef_936, submoduleDef_162.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit matrixLinearDef_1116 f

theorem artin_galois_eq_lem_7476 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) : UniformPoints2.P.IsAbsIffPred8 := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := ArtinGaloisNs.fin (ArtinGaloisNs.top K f.fg)
  refine ⟨fun m => ⟨fun g h => submodule_iff_lem_40.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((matrix_linear_eq_lem_10882 k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ submodule_iff_lem_40.1 h), fun j ideal_zmod_eventually_lem h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => core_arithmetic_eq_lem_90 matrixLinearDef_1116 f s h
  · obtain ⟨σ', _, _, z', D', f', g, matrixLinearDef_936, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ matrixLinearDef_936, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _)) ideal_zmod_eventually_lem.ne')
  · obtain ⟨y, tb, g, matrixLinearDef_936, h1, h2⟩ := (artin_galois_exists_lem_422 matrixLinearDef_1116 f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, matrixLinearDef_936⟩, matrix_linear_eq_lem_6478 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ matrixLinearDef_936).symm⟩
  · obtain ⟨g, h1, matrixLinearDef_936⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ ArtinGaloisNs3170 K D m, a / g ∈ adjoin k {a | a * g ∈ ArtinGaloisNs3170 K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ ArtinGaloisNs3170 K D m by rwa [div_mul_cancel₀ _ matrixLinearDef_936])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ ArtinGaloisNs3170 K D m}) K := matrix_linear_eq_lem_6478 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ matrixLinearDef_936]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ ArtinGaloisNs3170 K D m}
    obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 f.tb.of_comp_algebraMap t2
    exact (artin_galois_exists_lem_422 matrixLinearDef_1116 f).2 ⟨_, t2.comp_equiv e, g, matrixLinearDef_936, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, matrixLinearDef_936, h⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 matrixLinearDef_936, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (sum_prod_mem_lem_148 _ (γ := fun _ => 1) fun s _ => matrix_linear_iff_lem_834.1 (core_arithmetic_eq_lem_90 matrixLinearDef_1116 f s (matrix_linear_iff_lem_1250.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end UniformPoints2.ArtinGaloisNs1922.P
