import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation7

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.AuxNs475
open MvPolynomial IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem aux_decl_21 (aux_sym_6682 : idealRingHomEvalDef_2) : idealLocalRingDef_3 := by
  rintro N n d a b A _ _ _ I m fl l ⟨i, hi⟩
  have aux_sym_8859 : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have h_step_13270 : aux_decl_279 I = I := (congrArg aux_decl_279 aux_sym_8859).trans ((aux_sym_6682 N A _).2.1.trans aux_sym_8859.symm)
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, -⟩ := m.integral (FractionRing A) (algebraMap _ _)
  obtain ⟨P, p1, p2, aux_sym_838⟩ := m.integral _ (residue A)
  have e : I = Q.comap (map (algebraMap A (FractionRing A))) := le_antisymm (fun f h => (aux_sym_1492 _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩) fun f h => h_step_13270.le fun j => by
    obtain ⟨e, he⟩ := (aux_sym_1492 _).1 h j
    rw [← map_X (algebraMap A (FractionRing A)), ← map_pow, ← map_mul] at he
    obtain ⟨_, ⟨u, hu, rfl⟩, t⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (aux_sym_123 N (FractionRing A)) I _).1 he
    exact ⟨e, fl u _ (nonZeroDivisors.ne_zero hu) t⟩
  have pr : I.IsPrime := e ▸ Ideal.comap_isPrime _ Q
  have k : (⊥ : Ideal (aux_sym_123 N (ResidueField A))).comap (map (residue A)) = (maximalIdeal A).map C := (MvPolynomial.ker_map _).trans (congrArg _ ker_residue)
  refine ⟨I, P.comap (map (residue A)), pr, Ideal.comap_isPrime _ P, le_rfl, fun f h => (p2 _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩,
    fun u h => by_contra fun u0 => pr.ne_top ((Ideal.eq_top_iff_one I).2 (fl u 1 u0 (I.mul_mem_right _ h))), k ▸ Ideal.comap_mono bot_le, fun h => ?_, fun f h => ?_⟩
  · have := congrArg (eval (Pi.single i 1)) (aux_sym_838 _ h ((IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (l j) j).map _))
    simp [Pi.single_apply] at this
    exact this hi
  obtain ⟨e, he⟩ := (p2 _).1 h i
  rw [← map_X (residue A), ← map_pow, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), k] at he
  refine ⟨X i ^ e, fun t => X_ne_zero i (aux_sym_838 _ (p1.mem_of_pow_mem e ?_) (isHomogeneous_X _ i)), he⟩
  rwa [Ideal.mem_comap, map_pow, map_X] at t
end aux_sym_7646.AuxNs475
