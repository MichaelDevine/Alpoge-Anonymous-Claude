module
public import Proofs.CoreArithmetic.DualArtinGaloisNs1564
public import Proofs.SchemesCurves.AbelianHeightsFinrankEq318

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module NumberField Neron

namespace MatrixLinearNs2650

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem matrix_linear_prop_of_surj_lem_2 (a : K →+* ArtinGaloisStruct462) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* ArtinGaloisStruct462, SchemesCurvesNs520 a ψ ∧ CombinatoricsGraphNs90 (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* ArtinGaloisStruct462 := a.comp e.symm.toRingHom
  have h_norm_mem_hyp_6 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have h_ne_zero_hyp_1598 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => h_norm_mem_hyp_6 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap ArtinGaloisStruct462 ArtinGaloisStruct462).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent ArtinGaloisStruct462 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent ArtinGaloisStruct462 (ψ ∘ y)) := by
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
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero h_ne_zero_hyp_1598, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [sum_eq_lem_32, inv_mul_cancel₀ h_ne_zero_hyp_1598]

section h_step_hyp_42430

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F]
  {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ}

theorem coeff_eq_lem_342 (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ) (m : AbelianHeightsNs168 L K g)
    (σ : ArtinGaloisStruct462 →+* ℂ) : m.IsCoeffNormSumEqPred (σ.comp a) = IsCoeffEqPred6 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis coeff_ne_zero_of_val_lem σ).symm

theorem coeff_eq_lem_936 (hL : ArtinGaloisNs1014) (hB : PolynomialRingsModelNs) (hψ : SchemesCurvesNs520 a ψ) (m : AbelianHeightsNs168 L K g)
    (hm : m.Regular2) : LinearRecurrenceNs (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have coeff_ne_zero_of_val_lem : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr coeff_ne_zero_of_val_lem, fun σ => ?_⟩
  rw [← coeff_eq_lem_342 hL hB hψ m σ]
  exact hm _

end h_step_hyp_42430

end MatrixLinearNs2650

public theorem matrix_linear_eq_lem_8416 : IsCoreArithmeticEqPred1774 := by
  intro h_le_hyp_11758 hAB val_fld_4704 hN h_step_hyp_57186 h_step_hyp_58062 h_log_hyp_276 R C C' IsConvexMeasureExistsPred82 hLog K _ A m hm
  obtain ⟨S, hS⟩ := (h_step_hyp_57186 K A).2
  have mvpoly_poly_ideal_exists_lem_42 := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F) (ψ : A.SchemesCurvesStruct8 →+* F),
      SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧ CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((h_step_hyp_57186 K A).1 h0).2
      have coeff_ne_zero_of_val_lem : (m.coeff : A.SchemesCurvesStruct8) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := MatrixLinearNs2650.matrix_linear_prop_of_surj_lem_2 (algebraMap K ArtinGaloisStruct462) hs h0 _
        (fun j => (m.coord j : A.SchemesCurvesStruct8)) coeff_ne_zero_of_val_lem
      exact ⟨ArtinGaloisStruct462, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := IsConvexMeasureExistsPred82 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, h_step_hyp_62114, h_step_hyp_2080, h_step_hyp_19024, _c, hψ, mvpoly_poly_submodule_exists_lem_6, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K ArtinGaloisStruct462) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := MatrixLinearNs2650.coeff_eq_lem_936 h_le_hyp_11758 hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (mvpoly_poly_submodule_exists_lem_6.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        val_fld_4704.1 F F (AlgHom.id ArtinGaloisStruct462 F) A.dim φ₀ x₀ _ _ c₁ mvpoly_poly_submodule_exists_lem_6.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := h_step_hyp_58062 K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.mvpolyPolyIdealDef_80 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) mvpoly_poly_ideal_exists_lem_42
  refine ⟨m.mvpolyPolyIdealDef_80.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.mvpolyPolyIdealDef_80.toReal / finrank ℚ K) = m.mvpolyPolyIdealDef_80.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := h_log_hyp_276 A.dim K A.SchemesCurvesStruct8 m H
      (fun y hy => schemes_curves_eq_lem_956 K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end Arithmetic2.AbelianHeights.Dual
