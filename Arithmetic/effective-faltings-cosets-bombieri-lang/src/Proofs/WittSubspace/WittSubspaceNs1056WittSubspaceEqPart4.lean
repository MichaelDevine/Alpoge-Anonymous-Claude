module
public import Proofs.WittSubspace.WittSubspaceNs1056ArtinGaloisNs2116
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_subspace_eq_lem_720 witt_eq_lem_10 witt_subspace_mem_lem_462 matrix_linear_eq_lem_11036)

namespace WittSubspaceNs1074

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

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_126 :
    matrixLinearDef_244 p K d r m i =
      rename (IsPrimeEqPred54 (fun y : CoreArithmeticNs2806 r => (y, i)) (h_step_hyp_6540 := matrixLinearDef_134 r m) (dep := wittSubspaceDef_56 d r m) fun _ => rfl) :=
  witt_subspace_eq_lem_720 (p := p) _

theorem witt_eq_lem_54 (y : CoreArithmeticNs2806 r) :
    WittVector.map (matrixLinearDef_244 p K d r m i).toRingHom (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y) = threeSiteGhzOrWittVar p (wittSubspaceDef_56 d r m) K (y, i) := by
  rw [witt_subspace_eq_lem_126]
  exact witt_eq_lem_10 _ y

theorem witt_prop_lem_22 :
    (WittVector.map (p := p) (matrixLinearDef_244 p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) =
      WittVector.map (p := p) (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (matrixLinearDef_244 p K d r m i).commutes (x.coeff n)

theorem witt_subspace_eq_of_witt_mvpoly_lem_24 (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    ArtinGaloisNs1088.map (matrixLinearDef_244 p K d r m i : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d r m)) (matrixLinearDef_780 p K r m (ρ i)) =
      fun j => wittMvpolyDef_12 p K d r m ρ (j, i) := by
  funext j
  simp only [ArtinGaloisNs1088.map, matrixLinearDef_780, wittMvpolyDef_12]
  rw [eval₂_comp_left]
  have h := witt_prop_lem_22 p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact witt_eq_lem_54 p K d r m i y

theorem witt_subspace_le_of_witt_mvpoly_lem_6 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    (submoduleDef_232 p K r m k (ρ i)).map (matrixLinearDef_244 p K d r m i).toLinearMap ≤ submoduleDef_148 p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (IsPrimeEqPred54 (fun j : Fin 5 => (j, i))
    (h_step_hyp_6540 := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_290 (ω := 1) _ _ hA'.1, witt_subspace_mem_lem_462 (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [witt_eq_lem_238, witt_subspace_eq_of_witt_mvpoly_lem_24, witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (wittMvpolyDef_12 p K d r m ρ),
    AlgHom.comp_apply]

theorem witt_subspace_eq_of_mvpoly_poly_lem_106 (f : MvPolynomial (CoreArithmeticNs2806 r) K) :
    matrixLinearDef_244 p K d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K f) = IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (matrixLinearDef_244 p K d r m i).comp (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K) =
      (IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow,
      ← witt_eq_lem_54 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_74 (τ : CoreArithmeticNs2806 r → ℝ) (x : ℝ) (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ x) :
    matrixLinearDef_244 p K d r m i Q ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K (fun y => τ y.1) x := by
  rw [witt_subspace_eq_lem_126]
  exact witt_subspace_mem_lem_462 (ω := fun y : CoreArithmeticNs2806 r × Fin d => τ y.1) _ hQ

end WittSubspaceNs1074

open WittSubspaceNs1074 in
theorem witt_subspace_eq_lem_2094 : WittSubspaceNs1074 := fun p _ K _ d r m k ρ i =>
  ⟨witt_subspace_le_of_witt_mvpoly_lem_6 p K d r m i k ρ, witt_subspace_eq_of_mvpoly_poly_lem_106 p K d r m i,
    fun τ x Q hQ => witt_subspace_mem_lem_74 p K d r m i τ x Q hQ⟩

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
