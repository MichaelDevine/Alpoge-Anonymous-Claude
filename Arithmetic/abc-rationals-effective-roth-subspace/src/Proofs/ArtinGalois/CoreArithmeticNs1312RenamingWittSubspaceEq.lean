import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_subspace_eq_lem_720 witt_eq_lem_10 witt_subspace_mem_lem_462
  matrix_linear_eq_lem_11036 polynomial_rings_eq_lem_1690)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_subspace_eq_lem_2384 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (z : ArtinGaloisNs1088 p ι S) :
    ev K h_step_hyp_6540 (fun k => z (φ k)) = (ev K dep z).comp (rename (IsPrimeEqPred54 φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, ideal_eq_lem_354]; rfl

private theorem matrix_linear_mem_lem_1562 (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : CoreArithmeticNs16 K h_step_hyp_6540} (hQ : Q ∈ IsSubmoduleAbsLePred4 p h_step_hyp_6540 K (fun k => ω (φ k)) γ) :
    rename (IsPrimeEqPred54 φ h) Q ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ deg_ne_lem p ω _
  rw [matrix_linear_eq_lem_11036]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem coeff_eq_of_mvpoly_poly_lem_152 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K (map (Int.castRingHom K) f) =
      (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) p := ExpChar.prime Fact.out
  have h : (IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, IsPolynomialRingsExistsPred102, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem artin_galois_mem_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (map (Int.castRingHom _) (Arithmetic2.WittSubspaceNs70.rel r j)) ∈
      submoduleDef_166 p (AlgClosureLoc6 p) r m k := by
  have : CharP (AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgClosureLoc6 p)).injective p
  let v : ConvexMeasureNs106 fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [polynomial_rings_eq_lem_1690, val_iff_lem_160]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, IsPolyCoeffNatDegLePred6]
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [coeff_eq_of_mvpoly_poly_lem_152, AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_126 :
    matrixLinearDef_244 p K d r m i = rename (IsPrimeEqPred54 (fun y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r => (y, i)) (h_step_hyp_6540 := matrixLinearDef_1212 r m)
      (dep := primeDef_132 d r m) fun _ => rfl) :=
  witt_subspace_eq_lem_720 (p := p) _

private theorem witt_eq_lem_54 (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    WittVector.map (matrixLinearDef_244 p K d r m i).toRingHom (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y) =
      threeSiteGhzOrWittVar p (primeDef_132 d r m) K (y, i) := by
  rw [witt_subspace_eq_lem_126]
  exact witt_eq_lem_10 _ y

private theorem artin_galois_eq_lem_3358 :
    ArtinGaloisNs1088.map (matrixLinearDef_244 p K d r m i : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) →+* CoreArithmeticNs16 K (primeDef_132 d r m))
      (submoduleDef_218 p K r m) = fun j => submoduleDef_154 p K d r m (j, i) := by
  funext j
  unfold ArtinGaloisNs1088.map submoduleDef_218 submoduleDef_154
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_eq_lem_54 p K d r m i y

end Copy

theorem artin_galois_le_of_prime_lem_24 (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (submoduleDef_166 p (AlgClosureLoc6 p) r m k).map (matrixLinearDef_244 p (AlgClosureLoc6 p) d r m i).toLinearMap ≤
      submoduleDef_300 p (AlgClosureLoc6 p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := IsPrimeEqPred54 (fun j : Fin 7 => (j, i)) (h_step_hyp_6540 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨matrix_linear_mem_lem_1562 (ω := 1) _ _ hA.1, witt_subspace_mem_lem_462 (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, witt_eq_lem_238,
    artin_galois_eq_lem_3358, witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem witt_subspace_eq_of_mvpoly_poly_lem_106 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (AlgClosureLoc6 p)) :
    matrixLinearDef_244 p _ d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _ f) =
      IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (matrixLinearDef_244 p (AlgClosureLoc6 p) d r m i).comp (IsPolynomialRingsExistsPred102 p (matrixLinearDef_1212 r m) _) =
      (IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow,
      ← witt_eq_lem_54 p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem artin_galois_mem_of_prime_lem_12 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (x :
    ℝ)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ τ x) :
    matrixLinearDef_244 p _ d r m i Q ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) _ (fun y => τ y.1) x := by
  rw [witt_subspace_eq_lem_126]
  exact witt_subspace_mem_lem_462 (ω := fun y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d => τ y.1) _ hQ

end ExplicitBounds.CoreArithmeticNs1312
