import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurent
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurent5

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem AuxNs353.AuxNs562.aux_lem_5575 {D : AuxNs353 F K g} {j : K →ₐ[F] F⸨X⸩} {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩}
    {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩} (hE : D.AuxNs562 j Φ τ j') (c : AuxNs66) (pl : AuxNs1230) (gp : auxDef_88)
    (aux_sym_5923 : AuxNs315) (aux_sym_3558 : AuxNs82) (hΦ : auxDef_8378 μ Φ) (hτ : Function.Surjective τ) (hj : ∃ t, (j t).order = 1)
    (hj' : ∃ t, (j' t).order = 1) {d : ℕ} (hd : 2 * g ≤ d) : ∃ y ∈ (regularOff_2 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩),
      AuxNs2916 d y ∧ AuxNs381 (algebraMap D.O F).range y := by
  have := (aux_sym_5923 F K g D).1
  have hP := (pl F K g j D.aux_sym_2928.1 hj).1
  obtain ⟨hf, e, -⟩ := finrank_eq_of_laurent_alg_hom_lem_2 c j hP (gp F K g j D.aux_sym_2928.1 hj).1 hd
  obtain ⟨_, e', z, hz, hm⟩ :=
    finrank_eq_of_laurent_alg_hom_lem_2 c j' (pl _ _ g j' D.aux_sym_2928.2 hj').1 (gp _ _ g j' D.aux_sym_2928.2 hj').1 hd
  obtain ⟨W, hW, hdim⟩ := aux_sym_3558 F K g D _ hf
  have low : ∀ {f : D.V} {y : D.O⸨X⸩}, f.1 ∈ laurentSubmoduleAlgHomDef j d → y.map D.O.subtype = Φ (j f.1) →
      ∀ n < -(d : ℤ), y.coeff n = 0 := fun hf hy n hn =>
    Subtype.ext ((congrArg (HahnSeries.coeff · n) hy).trans ((hΦ _ _ hf.2).1 n hn))
  have key : W = laurentSubmoduleAlgHomDef j' d := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h, y, hy, hy'⟩ := hE f hf.1
    exact ⟨h, fun n hn => by rw [← hy', HahnSeries.map_coeff, low hf hy n hn, map_zero]⟩
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hz)
  obtain ⟨-, y, hy, hy'⟩ := hE f hf.1
  obtain ⟨b, hb⟩ := ((iff_of_local_ring_ring_hom_lem hτ (y.coeff (-(d : ℤ)))).1 (by
    rw [← HahnSeries.map_coeff, hy', hm.1]; exact one_ne_zero)).exists_left_inv
  have co : ∀ n, (algebraMap F F⸨X⸩ b * Φ (j f.1)).coeff n = (b * y.coeff n : D.O) := fun n => by
    simp [← hy, LaurentSeries.algebraMap_apply]
  exact ⟨algebraMap F F⸨X⸩ b * Φ (j f.1), mul_mem (Subalgebra.algebraMap_mem _ _)
    ⟨_, (hP _).2 ⟨f, hf.1, rfl⟩, rfl⟩, ⟨by rw [co, hb]; rfl,
    fun n hn => by rw [co, low hf hy n hn, mul_zero]; rfl⟩, fun n => ⟨b * y.coeff n, (co n).symm⟩⟩

end aux_sym_5167.aux_sym_7962.Field
