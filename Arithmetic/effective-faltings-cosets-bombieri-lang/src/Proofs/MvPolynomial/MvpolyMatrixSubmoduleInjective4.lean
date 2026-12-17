module
public import Proofs.NumberField.NumberFieldMvpolyMatrix105

public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module AuxNs3151.AuxNs963

namespace AuxNs5722

variable {K : Type} [Field K] {q N : ℕ}

theorem aux_injective_lem_11 : Function.Injective (AuxNs3235.finsuppDef_2 : AuxNs3235 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [AuxNs3235.finsuppDef_2] using this

theorem aux_eq_lem_5845 (μ : AuxNs3235 q N) : μ.finsuppDef_2.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [AuxNs3235.finsuppDef_2] using μ.2

theorem aux_eq_lem_15033 {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : AuxNs3235 q N, μ.finsuppDef_2 = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [AuxNs3235.finsuppDef_2]

def aux_decl_325 : homogeneousSubmodule (Fin q) K N →ₗ[K] AuxNs3235 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.finsuppDef_2
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem linear_map_injective_lem : Function.Injective (aux_decl_325 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := aux_eq_lem_15033 hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem linear_map_surjective_lem : Function.Surjective (aux_decl_325 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.finsuppDef_2 (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (aux_eq_lem_5845 μ)
  · funext ν
    simp only [aux_decl_325, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [aux_injective_lem_11.ne hμ]
    · simp

def linearMapDef_74 : Basis (AuxNs3235 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective aux_decl_325 ⟨linear_map_injective_lem, linear_map_surjective_lem⟩)

theorem mvpoly_coeff_eq_lem_53 (p : homogeneousSubmodule (Fin q) K N) (μ : AuxNs3235 q N) :
    linearMapDef_74.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.finsuppDef_2 := by
  simp [linearMapDef_74, aux_decl_325]

theorem mvpoly_eq_lem_75 (v : AuxNs3235 q N → homogeneousSubmodule (Fin q) K N) :
    matrixCoeffDef_6 (fun k => (v k : MvPolynomial (Fin q) K)) = linearMapDef_74.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, mvpoly_coeff_eq_lem_53]
  rfl

theorem linear_map_eq_lem {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end AuxNs5722

open AuxNs5722 in
theorem aux_lem_25557 : AuxNs5722 := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis linearMapDef_74, fun G e he => ?_⟩
  classical
  let v : AuxNs3235 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : matrixCoeffDef_6 e = linearMapDef_74.toMatrix v := mvpoly_eq_lem_75 v
  have h2 : (matrixCoeffDef_6 fun k => subst G (e k)) = linearMapDef_74.toMatrix (fun k => auxDef_2944 G N (v k)) :=
    mvpoly_eq_lem_75 (fun k => auxDef_2944 G N (v k))
  rw [h2, linear_map_eq_lem, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end aux_sym_5167.AuxNs409.AuxNs952
