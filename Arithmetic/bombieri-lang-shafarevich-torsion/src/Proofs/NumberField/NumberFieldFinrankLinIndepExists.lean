module
public import Proofs.General.Coeff2
public import Proofs.Scheme.SchemeSheafIntermediateFieldEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module NumberField AuxNs4886

namespace AuxNs6221

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem ring_hom_exists_of_alg_hom_lem (a : K →+* aux_sym_7787) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* aux_sym_7787, AuxNs3603 a ψ ∧ AuxNs769 (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* aux_sym_7787 := a.comp e.symm.toRingHom
  have h_step_17533 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have h_step_43690 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_step_17533 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap aux_sym_7787 aux_sym_7787).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent aux_sym_7787 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent aux_sym_7787 (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero h_step_43690, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [aux_sym_198, inv_mul_cancel₀ h_step_43690]

section h_step_37456

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
  {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ}

theorem coeff_eq_of_ring_hom_complex_lem (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ) (m : AuxNs1953 L K g)
    (σ : aux_sym_7787 →+* ℂ) : m.integralRingHomAlgHomDef (σ.comp a) = ringHomComplexEnnrealDef σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis aux_sym_8036 σ).symm

theorem aux_lem_30748 (hL : AuxNs2346) (hB : AuxNs1853) (hψ : AuxNs3603 a ψ) (m : AuxNs1953 L K g)
    (hm : m.AuxNs315) : AuxNs19 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr aux_sym_8036, fun σ => ?_⟩
  rw [← coeff_eq_of_ring_hom_complex_lem hL hB hψ m σ]
  exact hm _

end h_step_37456

end AuxNs6221

public theorem aux_lem_19820 : auxDef_8227 := by
  intro h_step_42221 hAB aux_sym_7773 hN h_step_50624 h_step_51366 h_step_27821 R C C' aux_sym_5944 hLog K _ A m hm
  obtain ⟨S, hS⟩ := (h_step_50624 K A).2
  have aux_sym_10764 := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F) (ψ : A.auxDef_212 →+* F),
      AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧ AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((h_step_50624 K A).1 h0).2
      have aux_sym_8036 : (m.coeff : A.auxDef_212) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := AuxNs6221.ring_hom_exists_of_alg_hom_lem (algebraMap K aux_sym_7787) hs h0 _
        (fun j => (m.coord j : A.auxDef_212)) aux_sym_8036
      exact ⟨aux_sym_7787, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := aux_sym_5944 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_step_54985, h_step_1799, h_step_16825, _c, hψ, aux_sym_2720, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K aux_sym_7787) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := AuxNs6221.aux_lem_30748 h_step_42221 hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (aux_sym_2720.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        aux_sym_7773.1 F F (AlgHom.id aux_sym_7787 F) A.dim φ₀ x₀ _ _ c₁ aux_sym_2720.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := h_step_51366 K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.ringHomComplexLogDef ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) aux_sym_10764
  refine ⟨m.ringHomComplexLogDef.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.ringHomComplexLogDef.toReal / finrank ℚ K) = m.ringHomComplexLogDef.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := h_step_27821 A.dim K A.auxDef_212 m H
      (fun y hy => aux_sym_2750 K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end aux_sym_5167.aux_sym_6953.Dual
