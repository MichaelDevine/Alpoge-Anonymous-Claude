import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
open Matrix PureShimura.H
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920)

theorem det_exists_lem_56 {N : ℕ} (T : CoreArithmeticNs1920 N ℂ) (s : ℂ) (v : Fin N → ℂ) : core_arithmetic_eq_lem_17920 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [core_arithmetic_eq_lem_17920, mulVec, dotProduct, Fin.sum_univ_succ]

theorem submodule_mem_lem_416 {F ι : Type} [Field F] [Algebra F ℂ] [Fintype ι] (u : ι → ℂ) :
    u ∈ Submodule.span ℂ (Set.range fun (l : ℂ →ₗ[F] F) i => algebraMap F ℂ (l (u i))) := by
  classical
  have B := Module.Basis.ofVectorSpace F ℂ
  refine Set.mem_of_eq_of_mem (funext fun i => ?_) (Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ.biUnion fun i =>
    (B.repr (u i)).support) => Submodule.smul_mem _ (B k) (Submodule.subset_span ⟨B.coord k, rfl⟩))
  rw [Finset.sum_apply]
  refine (B.linearCombination_repr (u i)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
    (fun i => (B.repr (u i)).support) (Finset.mem_univ i)) (fun k a => a • B k) fun _ _ => zero_smul _ _).trans
      (Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).trans (mul_comm _ _)))

theorem norm_le_of_matrix_abs_lem_2 : IsSumExistsPred130 := fun N J W T matrix_eq_zero_lem_168 h0 hW e top h1 => by
  obtain ⟨J, rfl⟩ : ∃ J' : CoreArithmeticNs1920 (N + 1) (algebraicClosure ℚ ℂ), J'.map (algebraMap _ ℂ) = J :=
    ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (matrix_eq_zero_lem_168 i j)⟩, rfl⟩
  have mvpolyPolyAbsDef_78 := mulVec_injective_of_det_ne_zero hW
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ, PolynomialRingsNs410 μ ∧ T *ᵥ v = μ • v ∧ ∀ i, PolynomialRingsNs410 ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v core_arithmetic_eq_lem_15176 => ?_)
    replace core_arithmetic_eq_lem_15176 : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 core_arithmetic_eq_lem_15176
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, core_arithmetic_eq_lem_15176, c, one_smul, one_mulVec, sub_self]))
    have k : J.map (algebraMap _ ℂ) *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, det_exists_lem_56, core_arithmetic_eq_lem_15176, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : PolynomialRingsNs410 μ := IsAlgebraic.restrictScalars ℚ (IsIntegral.isAlgebraic (R := algebraicClosure ℚ ℂ) ⟨_, J.charpoly_monic, by
      rw [← Polynomial.eval_map, ← charpoly_map, eval_charpoly]
      by_contra c
      have := eq_zero_of_mulVec_eq_zero hW (eq_zero_of_mulVec_eq_zero c (by
        rw [sub_mulVec, k, scalar_apply, diagonal_const_mulVec, sub_self]))
      exact z (funext fun i => congrFun this i.succ)⟩)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (submodule_mem_lem_416 (F := algebraicClosure ℚ ℂ) _))
    rintro _ ⟨l, rfl⟩
    generalize W *ᵥ Fin.cons 0 v = u at k
    have k' : (J.map (algebraMap _ ℂ) *ᵥ fun i => algebraMap _ ℂ (l (u i))) = μ • fun i => algebraMap _ ℂ (l (u i)) :=
      funext fun i => by
        have := congrArg (fun x => algebraMap _ ℂ (l x)) (show ∑ j, J i j • u j =
          (⟨μ, mem_algebraicClosure_iff.2 al⟩ : algebraicClosure ℚ ℂ) • u i from congrFun k i)
        simp only [map_sum, _root_.map_smul, smul_eq_mul, map_mul] at this
        exact this
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) fun i => algebraMap _ ℂ (l (u i))
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, det_exists_lem_56, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (mvpolyPolyAbsDef_78 k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, al, funext fun i => congrFun (mvpolyPolyAbsDef_78 k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    exact mem_algebraicClosure_iff.1 (l (u i)).2
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ, PolynomialRingsNs410 μ ∧ T *ᵥ v = μ • v ∧ ∀ i, PolynomialRingsNs410 ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (sqrtNormIntegralDef k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, core_arithmetic_eq_lem_17920] using h0 i
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, core_arithmetic_eq_lem_17920, mulVec, dotProduct] using core_arithmetic_le_lem_1308 k i

end PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
