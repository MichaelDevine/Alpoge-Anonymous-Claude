import Proofs.MatrixLinear.ProjectiveVarietiesDefsFlat

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.PolynomialRingsNs120
open MvPolynomial IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem ideal_exists_of_prime_lem (artin_galois_le_lem_2234 : IsIdealIffPred12) : IsIdealEqPred12 := by
  rintro N n d a b A _ _ _ I m fl l ⟨i, hi⟩
  have combinatoricsGraphDef_556 : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have h_step_hyp_15034 : IsAbsExistsPred10 I = I := (congrArg IsAbsExistsPred10 combinatoricsGraphDef_556).trans ((artin_galois_le_lem_2234 N A _).2.1.trans combinatoricsGraphDef_556.symm)
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := m.integral (FractionRing A) (algebraMap _ _)
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := m.integral _ (residue A)
  have e : I = Q.comap (map (algebraMap A (FractionRing A))) := le_antisymm (fun f h => (core_arithmetic_exists_lem_182 _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩) fun f h => h_step_hyp_15034.le fun j => by
    obtain ⟨e, he⟩ := (core_arithmetic_exists_lem_182 _).1 h j
    rw [← map_X (algebraMap A (FractionRing A)), ← map_pow, ← map_mul] at he
    obtain ⟨_, ⟨u, hu, rfl⟩, t⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (CombinatoricsGraphNs8 N (FractionRing A)) I _).1 he
    exact ⟨e, fl u _ (nonZeroDivisors.ne_zero hu) t⟩
  have pr : I.IsPrime := e ▸ Ideal.comap_isPrime _ Q
  have k : (⊥ : Ideal (CombinatoricsGraphNs8 N (ResidueField A))).comap (map (residue A)) = (maximalIdeal A).map C := (MvPolynomial.ker_map _).trans (congrArg _ ker_residue)
  refine ⟨I, P.comap (map (residue A)), pr, Ideal.comap_isPrime _ P, le_rfl, fun f h => (p2 _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩,
    fun u h => by_contra fun u0 => pr.ne_top ((Ideal.eq_top_iff_one I).2 (fl u 1 u0 (I.mul_mem_right _ h))), k ▸ Ideal.comap_mono bot_le, fun h => ?_, fun f h => ?_⟩
  · have := congrArg (eval (Pi.single i 1)) (core_arithmetic_ne_zero_lem_70 _ h ((IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (l j) j).map _))
    simp [Pi.single_apply] at this
    exact this hi
  obtain ⟨e, he⟩ := (p2 _).1 h i
  rw [← map_X (residue A), ← map_pow, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), k] at he
  refine ⟨X i ^ e, fun t => X_ne_zero i (core_arithmetic_ne_zero_lem_70 _ (p1.mem_of_pow_mem e ?_) (isHomogeneous_X _ i)), he⟩
  rwa [Ideal.mem_comap, map_pow, map_X] at t
end ProjectiveVarieties.PolynomialRingsNs120
