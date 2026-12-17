module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra aux_sym_7787 ℂ] {K L : aux_decl_563} {A : AuxNs6036 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem aux_lem_2693 (𝒞 : aux_sym_280 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent aux_sym_7787 (aux_decl_202 𝒞.p 𝒞.f b)) (i : ι) : auxDef_11208 (aux_decl_202 𝒞.p 𝒞.f b) (aux_sym_177 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨h_step_12015, aux_sym_5102⟩ := hE i
  set u := aux_decl_202 𝒞.p 𝒞.f b
  set F : IntermediateField aux_sym_7787 ℂ := adjoin aux_sym_7787 (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin aux_sym_7787 _ ⟨j, rfl⟩⟩
  have aux_sym_1515 : ∀ P : MvPolynomial (Fin G) aux_sym_7787,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := h_step_12015.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (aux_sym_1515 P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * aux_sym_177 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, h_step_12015.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact aux_sym_5102 b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [aux_sym_1515]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : aux_sym_177 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * aux_sym_177 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem aux_lem_28704 (𝒞 : aux_sym_280 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent aux_sym_7787 (aux_decl_202 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin aux_sym_7787 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), auxDef_11208 (aux_decl_202 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField aux_sym_7787 ℂ := adjoin aux_sym_7787 (Set.range (aux_decl_202 𝒞.p 𝒞.f b))
  have hle : adjoin aux_sym_7787 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars aux_sym_7787 := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (aux_lem_2693 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (aux_lem_2693 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
