import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentMem

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem AuxNs353.of_laurent_alg_hom_lem_17 (D : AuxNs353 F K g) (cl : AuxNs101) (pl : AuxNs1230) (aux_sym_5923 : AuxNs315) (on : AuxNs3403)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.auxDef_68 j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (aux_sym_1515 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.aux_sym_27 f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.aux_sym_27 f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.aux_sym_27 s)).order) (hu : (j' (D.aux_sym_27 u)).coeff 0 ≠ 0)
    (aux_sym_2075 : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : laurentAlgHomDef_5 j f.1) :
    laurentAlgHomDef_5 j' (D.ρ f) := by
  rintro P hκ ⟨y, h_step_49800, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ aux_sym_6589 aux_sym_10642 hP h1
    obtain ⟨d, hd⟩ := D.aux_sym_7359 pl aux_sym_5923 j hj.1 hψ aux_sym_6589 aux_sym_10642 f.2 hf
    have h := D.mem_of_alg_hom_lem_27 P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.aux_sym_27 a = D.aux_sym_27 b + algebraMap D.κ D.L ((j' (D.aux_sym_27 a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := aux_sym_1515 a
      refine ⟨a - ⟨_, (D.alg_hom_mem_lem_18 _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (alg_hom_coeff_eq_of_laurent_lem_2 j _).2, sub_self]
      · rw [hc', D.alg_hom_eq_lem_396, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.aux_sym_27 b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.mem_of_alg_hom_lem_27 P hκ (f := D.aux_sym_362 b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.aux_sym_362 b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.aux_sym_27 s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [aux_eq_lem_3735]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := coeff_ne_zero_of_laurent_alg_hom_lem_2 j' D.aux_sym_27.range
      (by rintro _ ⟨a, rfl⟩; exact (aux_sym_1515 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.aux_ne_zero_lem_507 cl aux_sym_5923 on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, aux_sym_2075 b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have aux_sym_989 : D.aux_sym_27 b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff aux_sym_989] at hab
    have ha : (j' (D.aux_sym_27 a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, aux_eq_lem_16077 j' (inv_ne_zero hy0) aux_sym_989]
      linarith [(aux_sym_1515 b).1]
    obtain ⟨a', ha', aux_sym_9233⟩ := split a
    obtain ⟨b', hb', h_step_51704⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.aux_sym_27 b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.aux_sym_27 b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.aux_sym_27 b) = 1 := by
      rw [h_step_51704, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at aux_sym_9233
    rw [← aux_sym_9233, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 h_step_49800)
  · have hlt : P.valuation (D.ρ D.aux_decl_130) < 1 := by
      rw [D.aux_lem_12347, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have h_step_1004 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.aux_eq_lem_13284
    refine clear D.aux_decl_130 (1 - D.const ⟨_, hj.2.2⟩ * D.aux_decl_130) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.alg_hom_mem_lem_18 _).2 ⟨_, hj.2.2⟩) (D.alg_hom_mem_lem_18 _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.alg_hom_eq_lem_396, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.aux_decl_130)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, coeff_eq_lem_89 (alg_hom_lem_58 j _).ge h, (alg_hom_coeff_eq_of_laurent_lem_2 j _).2,
      ← coeff_eq_lem_89 hj.2.1 h, ← map_mul, show D.φ.1 * D.aux_decl_130 = 1 from mul_inv_cancel₀ h_step_1004, sub_self]

end aux_sym_5167.aux_sym_7962.Field
