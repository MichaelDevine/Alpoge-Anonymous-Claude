import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace AuxNs353
variable (D : AuxNs353 F K g)

theorem aux_sym_7359 (pl : AuxNs1230) (aux_sym_5923 : AuxNs315) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (aux_sym_6589 : v ∈ D.ring ψ) (aux_sym_10642 : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : laurentAlgHomDef_5 j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have h_step_14081 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.aux_decl_130.2]
  refine ⟨(-(j f).order).toNat + 1, ((aux_sym_5923 F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.aux_lem_21301 D.V h_step_14081 (fun a => (D.const a).2) aux_sym_6589) _) hf, (alg_hom_iff_lem_61 _ _).2 fun P hP h_step_29585 => ?_⟩⟩
  have aux_sym_10432 := D.aux_lem_21301 P h_step_29585 (fun a => hP a) aux_sym_6589
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem aux_sym_10432 _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.aux_sym_2928.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | aux_sym_706 := eq_or_ne f 0
  · simp
  have h1 := (coeff_iff_of_laurent_lem_9 (h v aux_sym_10432)).2 ⟨(map_ne_zero j).2 h0, aux_sym_10642 (h ψ h_step_29585)⟩
  rw [aux_eq_lem_16077 j (pow_ne_zero _ h0) aux_sym_706, aux_eq_lem_5846]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem mem_of_alg_hom_lem_27 (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.aux_iff_lem_664 _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.aux_lem_21301 Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.alg_hom_eq_lem_396 a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end AuxNs353

end aux_sym_5167.aux_sym_7962.Field
