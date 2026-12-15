module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial
open scoped NNReal ENNReal

namespace SchemesCurvesNs280

section WittSubspaceWeightsNs4
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem coeff_eq_of_mvpoly_poly_lem_10 {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : sum_eq_lem_32 L φ x = sum_eq_lem_32 L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [sum_eq_lem_32, exteriorPower.zeroEquiv_ιMulti] using this

theorem abelian_heights_mem_of_prime_spectrum_lem_4 {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : RegularOn L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end WittSubspaceWeightsNs4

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
    have hfin : Module.finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    have : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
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

theorem schemes_curves_eq_of_surj_lem_12 (hs : Function.Surjective (algebraMap K E)) : LinearRecurrenceNs4 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem schemes_curves_prop_lem_970 (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ IsDerivCoeffExistsPred w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end SchemesCurvesNs280

open SchemesCurvesNs280 in
public theorem schemes_curves_eq_lem_2944 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred452 → IsCoeffExistsPred36 := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := matrix_linear_prop_of_surj_lem_2 (algebraMap K ArtinGaloisStruct462) hs h0 (m.coeff : A.SchemesCurvesStruct8)
    (fun j => (m.coord j : A.SchemesCurvesStruct8)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have h_step_hyp_31174 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K ArtinGaloisStruct462 d := RingHom.congr_fun hψ.1
  let _ : Algebra ArtinGaloisStruct462 ℂ := (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : IsMvpolyPolySuppEqPred s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap ArtinGaloisStruct462 ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.SchemesCurvesStruct8 →+* ℂ := (algebraMap ArtinGaloisStruct462 ℂ).comp ψ
  let B := Subfield.closure (Set.range (ArtinGaloisStruct12 K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => schemes_curves_prop_lem_970 w B y hy)
    A.SchemesCurvesStruct8 0 Fin.elim0 ζ (schemes_curves_eq_of_surj_lem_12 hs) (RingHom.ext fun d => by simp [ζ, h_step_hyp_31174])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, h_step_hyp_31174]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.SchemesCurvesStruct8 c * m.coeff ∈ O := by
    refine abelian_heights_mem_of_prime_spectrum_lem_4 (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.SchemesCurvesStruct8 (m.coord j : A.SchemesCurvesStruct8)) ?_
    simpa [AbelianHeightsNs168.primeSpectrumCoeffDef, smul_smul] using hreg
  have h1 : s.v (algebraMap K ArtinGaloisStruct462 c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, h_step_hyp_31174] using this
  simp only [artinGaloisDef_1520, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨core_arithmetic_eq_lem_15176, T₀, χ, -, e, rfl⟩ := ht
  have hχ := coeff_eq_of_mvpoly_poly_lem_10 h0 e
  have h_step_hyp_5984 : v χ = s.v χ := by simpa using core_arithmetic_eq_lem_15176.const χ
  rw [← hχ, map_mul] at *
  rw [h_step_hyp_5984, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end Arithmetic2.AbelianHeights.RelativeForm
