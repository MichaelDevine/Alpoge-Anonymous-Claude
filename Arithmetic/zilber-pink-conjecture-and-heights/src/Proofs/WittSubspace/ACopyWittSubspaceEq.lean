import Proofs.MatrixLinear.AMatrixLinearLePart2
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_subspace_eq_lem_720 witt_eq_lem_10 witt_subspace_mem_lem_462 matrix_linear_eq_lem_11036)

section core_arithmetic_eq_lem_6186
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem witt_subspace_eq_lem_2384 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (z : ArtinGaloisNs1088 p ι S) :
    ev K h_step_hyp_6540 (fun k => z (φ k)) = (ev K dep z).comp (rename (IsPrimeEqPred54 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ideal_eq_lem_354, ideal_eq_lem_354]
  rfl

theorem witt_subspace_mem_lem_290 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K h_step_hyp_6540}
    (hQ : Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K (fun k => ω (φ k)) γ) : rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ deg_ne_lem p ω _
  rw [matrix_linear_eq_lem_11036]
  exact hQ (mem_support_iff.2 hb)

end core_arithmetic_eq_lem_6186

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem witt_subspace_eq_lem_2172 :
    matrixLinearDef_244 p K d r m i = rename (IsPrimeEqPred54 (fun y : ArtinGaloisFramesNs r => (y, i)) (h_step_hyp_6540 := matrixLinearDef_134 r m) (dep := primeDef_68 d r m) fun _ => rfl) :=
  witt_subspace_eq_lem_720 (p := p) _

theorem witt_eq_lem_154 (y : ArtinGaloisFramesNs r) :
    WittVector.map (matrixLinearDef_244 p K d r m i).toRingHom (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y) = threeSiteGhzOrWittVar p (primeDef_68 d r m) K (y, i) := by
  rw [witt_subspace_eq_lem_2172]
  exact witt_eq_lem_10 _ y

theorem witt_subspace_eq_lem_3032 :
    ArtinGaloisNs1088.map (matrixLinearDef_244 p K d r m i : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →+* CoreArithmeticNs16 K (primeDef_68 d r m)) (matrixLinearDef_780 p K r m) = fun j => submoduleDef_308 p K d r m (j, i) := by
  funext j
  simp only [ArtinGaloisNs1088.map, matrixLinearDef_780, submoduleDef_308]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_eq_lem_154 p K d r m i y

theorem witt_subspace_le_lem_86 (k : ℕ) : (submoduleDef_232 p K r m k).map (matrixLinearDef_244 p K d r m i).toLinearMap ≤ submoduleDef_148 p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (IsPrimeEqPred54 (fun j : Fin 7 => (j, i))
    (h_step_hyp_6540 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_290 (ω := 1) _ _ hA'.1, witt_subspace_mem_lem_462 (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [witt_eq_lem_238, witt_subspace_eq_lem_3032, witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (submoduleDef_308 p K d r m),
    AlgHom.comp_apply]

theorem witt_subspace_eq_of_mvpoly_poly_lem_174 (f : MvPolynomial (ArtinGaloisFramesNs r) K) :
    matrixLinearDef_244 p K d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K f) = IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (matrixLinearDef_244 p K d r m i).comp (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K) = (IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow,
      ← witt_eq_lem_154 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem witt_subspace_mem_lem_232 (τ : ArtinGaloisFramesNs r → ℝ) (x : ℝ) (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ x) :
    matrixLinearDef_244 p K d r m i Q ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) K (fun y => τ y.1) x := by
  rw [witt_subspace_eq_lem_2172]
  exact witt_subspace_mem_lem_462 (ω := fun y : ArtinGaloisFramesNs r × Fin d => τ y.1) _ hQ

end copy

theorem witt_subspace_eq_lem_2094 : WittSubspaceNs1074 := fun p _ d r m k i =>
  ⟨witt_subspace_le_lem_86 p _ d r m i k, witt_subspace_eq_of_mvpoly_poly_lem_174 p _ d r m i, fun τ x Q hQ => witt_subspace_mem_lem_232 p _ d r m i τ x Q hQ⟩

end Arithmetic2.A
