import Proofs.General.AuxLemmas259
import Proofs.Scheme.SchemeSheafIntermediateFieldEq
import Proofs.Scheme.SchemeSheafMvpolyEq2
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.Matrix.MatrixFilter2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open NumberField IsDedekindDomain

namespace aux_sym_270

theorem aux_sym_8583 (K : IntermediateField ℚ aux_sym_7787) (A : AuxNs6036 K)
    (hd : A.dim = 0) : A.matrixRingHomComplexDef_12 := by
  obtain ⟨c⟩ := AuxNs372.aux_lem_22947 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K aux_sym_7787)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have aux_sym_6739 : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, aux_sym_6739 ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem alg_hom_surjective_lem {F : Type} [Field F] (A : AuxNs6036 F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.auxDef_212) := by
  have h := aux_lem_28800 F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ aux_sym_2750 F A x (h.isAlgebraic x).isIntegral

theorem finset_exists_of_intermediate_field_number_field_lem (K : IntermediateField ℚ aux_sym_7787) [NumberField K] (A : AuxNs6036 K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.algHomDef_122 w := by
  obtain ⟨-, S, good⟩ := AuxNs4304.aux_sym_1929 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [SchemeGaloisNs.aux_sym_4569] using hm) hP⟩

end aux_sym_270

theorem aux_sym_7232 : auxDef_12201 := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨aux_sym_270.aux_sym_8583 K A hd,
    aux_sym_270.alg_hom_surjective_lem A hd⟩, aux_sym_270.finset_exists_of_intermediate_field_number_field_lem K A⟩

end aux_sym_5167.aux_sym_6953.Dual
