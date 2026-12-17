module
public import Proofs.NumberField.NumberFieldMvpoly8
public import Proofs.NumberField.NumberFieldDerivationMvpoly29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs4389

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def derivationRingHomDef_6 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, alg_hom_eq_zero_of_derivation_lem_3, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem eq_of_derivation_lem_459 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    derivationRingHomDef_6 (k := k) δ y = δ y := rfl

theorem AuxNs3590.submodule_eq_lem_7 (ω : AuxNs3590 ρ) (aux_sym_2720 : ω.aux_decl_392) (Z : AuxNs455 k r) (aux_sym_5944 : ω.auxDef_5983 Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨f, aux_sym_706, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr aux_sym_8036)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have aux_sym_4336 : ∀ a, Z.aux_sym_198 ω.aux_sym_4606 a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.aux_sym_198 ω.aux_sym_4606 a (∑ i, v i • Z.D i) = f (fun i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) := by
      rw [hf]
      simp only [AuxNs455.aux_sym_198, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have h_step_12634 := aux_sym_2720 Z.K Z.o Z.ξ aux_sym_5944 (derivationRingHomDef_6 (∑ i, v i • Z.D i)) fun a => aux_sym_4336 a
  have aux_sym_6035 : ∑ i, v i • Z.D i = 0 :=
    eq_zero_of_intermediate_field_number_field_lem Z.ξ Z.adjoin _ fun l => h_step_12634 l
  have aux_sym_10642 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v aux_sym_6035
  exact aux_sym_706 (LinearMap.ext fun w => by simp [hf, aux_sym_10642])

theorem AuxNs3590.eq_of_derivation_lem_99 (ω : AuxNs3590 ρ) (aux_sym_446 : ω.aux_sym_223) (Z : AuxNs455 k r) (aux_sym_5944 : ω.auxDef_5983 Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.aux_sym_198 ω.aux_sym_4606 a δ') - δ' (Z.aux_sym_198 ω.aux_sym_4606 a δ) = Z.aux_sym_198 ω.aux_sym_4606 a ⁅δ, δ'⁆ := by
  have h := aux_sym_446 Z.K Z.o Z.ξ aux_sym_5944 a (derivationRingHomDef_6 δ) (derivationRingHomDef_6 δ')
  simpa [AuxNs3590.aux_sym_42, AuxNs455.aux_sym_198, Derivation.commutator_apply] using h

end AuxNs3019.AuxNs3294
