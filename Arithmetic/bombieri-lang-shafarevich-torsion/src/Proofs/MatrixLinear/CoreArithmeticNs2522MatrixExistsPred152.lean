import Proofs.ArtinGalois.CoreArithmeticNs2522AbsExistsPred238
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.WittSubspace.PolynomialRingsNs410WittSubspaceEq
import Proofs.SchemesCurves.PolynomialRingsNs410Pow
import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNePart2
import Proofs.WittSubspace.TAbsExists308
import Proofs.WittSubspace.TWittSubspace234

namespace CoreArithmeticNs2522

open MvPolynomial Matrix CoreArithmeticNs1168.K PolynomialRingsNs410

open SchemesCurvesGaloisNs4 in
def IsMatrixExistsPred152 : Prop := ∀ g, ∃ (K : AlgClosureLoc10) (_ : NumberField K) (X : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ ArtinGaloisNs1088 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ SchemesCurvesStruct78 (U := U) t u ∧ MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem matrix_linear_exists_lem_280 (h : WittSubspaceNs24 e Λ f) : ∃ s : Finset ArtinGaloisNs790.AlgebraicNumbers, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, IsSchemesCurvesExistsPred122 f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι ArtinGaloisNs790.AlgebraicNumbers)
    {p : MvPolynomial ι ArtinGaloisNs790.AlgebraicNumbers | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => SchemesCurvesNs286.T.WittSubspaceNs580.submodule_mem_lem_6 ⟨h.diff, h.ne, h.inj, h.core_arithmetic_eq_lem_19028, h.matrix_linear_exists_lem_198, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem prod_eq_lem_202 (h : WittSubspaceNs24 e Λ f) :
    WittSubspaceNs24 e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.matrix_linear_exists_lem_198
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.core_arithmetic_eq_lem_19028 (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem matrix_linear_exists_lem_780 (h : WittSubspaceNs24 e Λ f) :
    ∃ (K : ArtinGaloisNs790.AlgClosureLoc10) (_ : NumberField K) (A : ArtinGaloisNs790.SchemesCurvesNs602 K) (c u : _), SchemesCurvesNs866 e A c Λ f u := by
  obtain ⟨s, hs⟩ := matrix_linear_exists_lem_280 (prod_eq_lem_202 h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set ArtinGaloisNs790.AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.witt_subspace_exists_lem_108 _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', IsSchemesCurvesExistsPred122 f σ z w ∧ IsSchemesCurvesExistsPred122 f σ z' w' ∧ IsSchemesCurvesExistsPred122 f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (core_arithmetic_eq_of_prod_lem (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine schemes_curves_prop_lem_856 h (Q := IsSchemesCurvesExistsPred122 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [schemes_curves_iff_lem_46 h k, add_sub_add_comm]
  exact add_mem ((schemes_curves_iff_lem_46 h a').1 a) ((schemes_curves_iff_lem_46 h b').1 b)

theorem matrix_linear_exists_lem_1038 (e : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ ArtinGaloisNs790.AlgebraicNumbers ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem matrix_linear_eq_lem_10984 : IsMatrixExistsPred152 := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := artin_galois_exists_lem_716 Set.finite_empty
  have h := polynomial_rings_eq_lem_6646 (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : ArtinGaloisNs790.AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : ArtinGaloisNs790.AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := SchemesCurvesNs286.T.witt_subspace_iff_lem_84 h
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have tor : WittSubspaceNs24 e Λ (abelianHeightsDef_556 4 _) := ⟨k.diff, k.ne, k.inj, k.core_arithmetic_eq_lem_19028, k.matrix_linear_exists_lem_198, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := abelian_heights_eq_lem_2260 g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => matrix_linear_exists_lem_1038 e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : core_arithmetic_eq_lem_118 (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show core_arithmetic_nonempty_lem 4 _ _ = CoreArithmeticNs1168.K.suppCoeffDef 4 _ a from funext fun b => witt_subspace_ne_zero_lem_248 h _ b, h.complex_analytic_eq_lem_190,
      ← eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := matrix_linear_exists_lem_780 tor
  obtain rfl : SchemesCurvesGaloisNs4.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := core_arithmetic_exists_lem_1310 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end CoreArithmeticNs2522
