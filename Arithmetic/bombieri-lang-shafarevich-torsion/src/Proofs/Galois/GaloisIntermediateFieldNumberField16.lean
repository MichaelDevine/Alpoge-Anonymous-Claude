import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs372.aux_sym_2246

open NumberField IntermediateField AuxNs1944
section
variable (k : Type) [Field k] [NumberField k] [Algebra k aux_sym_4014]

theorem aux_sym_2496 : IsGalois k aux_sym_4014 := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k aux_sym_4014 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k aux_sym_4014

instance : SMulCommClass (aux_sym_4014 ≃ₐ[k] aux_sym_4014) (𝓞 k) (𝓞 aux_sym_4014) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k aux_sym_4014 a * x) = algebraMap k aux_sym_4014 a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 aux_sym_4014) (aux_sym_4014 ≃ₐ[k] aux_sym_4014) := ⟨fun x hx => by
  have := aux_sym_2496 k
  have h1 : (x : aux_sym_4014) ∈ (⊥ : IntermediateField k aux_sym_4014) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k aux_sym_4014).toIntAlgHom (algebraMap k aux_sym_4014).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k aux_sym_4014 q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem aux_lem_28708 (P Q : Ideal (𝓞 aux_sym_4014)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : aux_sym_4014 ≃ₐ[k] aux_sym_4014, ∀ x : 𝓞 aux_sym_4014, x ∈ Q ↔ g • x ∈ P := by
  have := aux_sym_2496 k
  have := invariant k
  let _ : TopologicalSpace (𝓞 aux_sym_4014) := ⊥
  have : DiscreteTopology (𝓞 aux_sym_4014) := ⟨rfl⟩
  have : ContinuousSMul (aux_sym_4014 ≃ₐ[k] aux_sym_4014) (𝓞 aux_sym_4014) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : aux_sym_4014) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := aux_sym_4014 ≃ₐ[k] aux_sym_4014) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : aux_sym_4014 →+* PadicAlgCl p} {e' : aux_sym_4014 →+* PadicAlgCl p'}
end AuxNs372.aux_sym_2246
