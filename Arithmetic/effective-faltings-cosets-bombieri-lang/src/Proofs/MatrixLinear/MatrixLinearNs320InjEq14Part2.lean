module
public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472

public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module AmpleCotangent.MatrixLinearNs326

namespace MatrixLinearNs2392

variable {K : Type} [Field K] {q N : ℕ}

theorem inj_eq_lem_14 : Function.Injective (PolynomialRingsNs1082.IsCardLePred2 : PolynomialRingsNs1082 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [PolynomialRingsNs1082.IsCardLePred2] using this

theorem inj_supp_deg_mem_lem (μ : PolynomialRingsNs1082 q N) : μ.IsCardLePred2.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [PolynomialRingsNs1082.IsCardLePred2] using μ.2

theorem deg_lt_lem_40 {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : PolynomialRingsNs1082 q N, μ.IsCardLePred2 = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [PolynomialRingsNs1082.IsCardLePred2]

def coeffDef_2 : homogeneousSubmodule (Fin q) K N →ₗ[K] PolynomialRingsNs1082 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.IsCardLePred2
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem submodule_inj_deg_eq_lem : Function.Injective (coeffDef_2 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := deg_lt_lem_40 hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem submodule_surj_coeff_eq_lem : Function.Surjective (coeffDef_2 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.IsCardLePred2 (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (inj_supp_deg_mem_lem μ)
  · funext ν
    simp only [coeffDef_2, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [inj_eq_lem_14.ne hμ]
    · simp

def submoduleDef_196 : Basis (PolynomialRingsNs1082 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective coeffDef_2 ⟨submodule_inj_deg_eq_lem, submodule_surj_coeff_eq_lem⟩)

theorem mvpoly_poly_eq_of_submodule_lem_6 (p : homogeneousSubmodule (Fin q) K N) (μ : PolynomialRingsNs1082 q N) :
    submoduleDef_196.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.IsCardLePred2 := by
  simp [submoduleDef_196, coeffDef_2]

theorem mvpoly_poly_eq_of_submodule_lem (v : PolynomialRingsNs1082 q N → homogeneousSubmodule (Fin q) K N) :
    IsMatrixCoeffMatrixLePred (fun k => (v k : MvPolynomial (Fin q) K)) = submoduleDef_196.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, mvpoly_poly_eq_of_submodule_lem_6]
  rfl

theorem matrix_eq_lem_42 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end MatrixLinearNs2392

open MatrixLinearNs2392 in
theorem finrank_submodule_eq_lem_44 : MatrixLinearNs2392 := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis submoduleDef_196, fun G e he => ?_⟩
  classical
  let v : PolynomialRingsNs1082 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : IsMatrixCoeffMatrixLePred e = submoduleDef_196.toMatrix v := mvpoly_poly_eq_of_submodule_lem v
  have h2 : (IsMatrixCoeffMatrixLePred fun k => subst G (e k)) = submoduleDef_196.toMatrix (fun k => mvpolyPolyDef_306 G N (v k)) :=
    mvpoly_poly_eq_of_submodule_lem (fun k => mvpolyPolyDef_306 G N (v k))
  rw [h2, matrix_eq_lem_42, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
