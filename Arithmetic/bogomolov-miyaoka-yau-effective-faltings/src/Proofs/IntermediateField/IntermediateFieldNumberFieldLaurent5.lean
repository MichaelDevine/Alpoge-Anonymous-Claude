import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff4
import Proofs.IntermediateField.IntermediateFieldLaurentAlgHomIff

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace AuxNs353
variable (D : AuxNs353 F K g)

def AuxNs562 (j : K →ₐ[F] F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) : Prop :=
  ∀ f : D.V, laurentAlgHomDef_5 j f.1 → laurentAlgHomDef_5 j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

variable {D} {j : K →ₐ[F] F⸨X⸩} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩}

variable (D) in
private theorem aux_lem_31443 (aux_sym_5923 : AuxNs315) {f : K} (hf : laurentAlgHomDef_5 j f) (h0 : f ≠ 0) :
    ∃ a ≠ (0 : F), ∃ h : D.V, h.1 = a • f ∧ D.V.valuation h.1 = 1 ∧ laurentAlgHomDef_5 j h.1 := by
  obtain ⟨a, ha⟩ := (aux_sym_5923 F K g D).2.2.1 f
  have aux_sym_6589 : D.V.valuation f ≠ 0 := (map_ne_zero _).2 h0
  have h1 : D.V.valuation (a⁻¹ • f) = 1 := by
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ aux_sym_6589]
  refine ⟨a⁻¹, inv_ne_zero (by rintro rfl; simp [ha] at aux_sym_6589), ⟨_, (D.V.valuation_le_one_iff _).1 h1.le⟩, rfl, h1,
    fun P hP h => ?_⟩
  change a⁻¹ • f ∈ P
  rw [Algebra.smul_def]
  exact P.mul_mem _ _ (hP _) (hf P hP h)

theorem AuxNs562.aux_lem_11091 (hE : D.AuxNs562 j Φ τ j') (aux_sym_5923 : AuxNs315) {f : K} (hf : laurentAlgHomDef_5 j f) :
    ∃ a ≠ (0 : F), AuxNs381 (algebraMap D.O F).range (a • Φ (j f)) := by
  obtain rfl | h0 := eq_or_ne f 0
  · exact ⟨1, one_ne_zero, fun n => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, h, e, -, hh⟩ := aux_lem_31443 D aux_sym_5923 hf h0
  obtain ⟨-, y, hy, -⟩ := hE h hh
  refine ⟨a, ha, fun n => ⟨y.coeff n, ?_⟩⟩
  rw [← eq_of_laurent_alg_hom_lem_27, ← aux_eq_lem_1433, ← e, ← hy]
  rfl

theorem AuxNs562.aux_mem_lem_23 (hE : D.AuxNs562 j Φ τ j') (aux_sym_5923 : AuxNs315) (hτ : Function.Surjective τ) {f : K} (hf : laurentAlgHomDef_5 j f)
    {y : D.O⸨X⸩} (hy : y.map D.O.subtype = Φ (j f)) : y.map τ ∈ regularOff_2 j' := by
  by_cases hV : f ∈ D.V
  · obtain ⟨h1, z, hz, e⟩ := hE ⟨f, hV⟩ hf
    obtain rfl : y = z := HahnSeries.ext (funext fun n =>
      Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) (hy.trans hz.symm)))
    exact e ▸ Algebra.subset_adjoin ⟨_, h1, rfl⟩
  obtain ⟨a, ha, h, e, h1, hh⟩ := aux_lem_31443 D aux_sym_5923 hf (by rintro rfl; exact hV D.V.zero_mem)
  have hn : a⁻¹ ∉ D.O := fun H => hV <| by
    have := D.V.mul_mem _ _ ((D.aux_sym_5914 _).2 H) h.2
    rwa [e, ← Algebra.smul_def, inv_smul_smul₀ ha] at this
  have h_step_15612 : a ∈ D.O := (D.aux_sym_5914 a).1 <| (D.V.mem_or_inv_mem _).resolve_right fun H =>
    hn ((D.aux_sym_5914 _).1 (by rwa [map_inv₀]))
  have h_step_1968 : τ ⟨a, h_step_15612⟩ = 0 := by_contra fun H => by
    obtain ⟨b, hb⟩ := ((iff_of_local_ring_ring_hom_lem hτ _).1 H).exists_right_inv
    exact hn (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb) ▸ b.2)
  obtain ⟨-, z, hz, e'⟩ := hE h hh
  rw [e, aux_eq_lem_1433, eq_of_laurent_alg_hom_lem_27, ← hy] at hz
  refine absurd ((D.aux_iff_lem_664 h).1 ((map_eq_zero j').1 (e' ▸ HahnSeries.ext (funext fun n => ?_)))) h1.not_lt
  have : z.coeff n = ⟨a, h_step_15612⟩ * y.coeff n := Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) hz)
  change τ (z.coeff n) = 0
  rw [this, map_mul, h_step_1968, zero_mul]

end AuxNs353

end aux_sym_5167.aux_sym_7962.Field
