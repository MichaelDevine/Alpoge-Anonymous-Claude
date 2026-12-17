module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial
open scoped NNReal ENNReal

namespace NumberFieldValuationNs3

section AuxNs5246
variable {L F : Type} [Field L] [Field F] [Algebra L F]

theorem aux_sym_213 {g : ℕ} (hg : g = 0) {φ χ : F} {x y : Fin g → F} (h : aux_sym_198 L φ x = aux_sym_198 L χ y) : φ = χ := by
  subst hg
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) h
  simpa [aux_sym_198, exteriorPower.zeroEquiv_ιMulti] using this

theorem mem_of_subalgebra_lem_28 {g : ℕ} (hg : g = 0) {R : Type} [CommRing R] [Algebra R F] (O : Subalgebra R F) {φ : F}
    {x : Fin g → Ω[F⁄L]} (h : RegularOnInternal L (O : Set F) (φ • exteriorPower.ιMulti F g x)) : φ ∈ O := by
  subst hg
  obtain ⟨n, a, f, ha, e⟩ := h
  have := congrArg (exteriorPower.zeroEquiv F Ω[F⁄L]) e
  simp only [map_smul, map_sum, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at this
  rw [this]
  exact O.sum_mem fun j _ => (ha j).1
end AuxNs5246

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
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero h_step_43690, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [aux_sym_198, inv_mul_cancel₀ h_step_43690]

theorem of_alg_hom_lem_162 (hs : Function.Surjective (algebraMap K E)) : AuxNs146 K (Fin.elim0 : Fin 0 → E) := by
  have : Module.Finite K E := Module.Finite.equiv
    (AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv
  exact ⟨algebraicIndependent_empty_type, inferInstance⟩

theorem of_valuation_subfield_lem (w : Valuation ℂ ℝ≥0) (B : Subfield ℂ) (y : ℂ) (hy : y ∈ B) :
    IsAlgebraic B y ∧ auxDef_173 w B y := by
  refine ⟨isAlgebraic_algebraMap (⟨y, hy⟩ : B), ⟨y, hy, rfl⟩, fun h1 => ⟨X - C y, fun i => ?_, ?_, ?_⟩⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | (exfalso; omega) | simp [B.one_mem, B.zero_mem, B.neg_mem hy, h1]
  · simp
  · simp

end NumberFieldValuationNs3

open NumberFieldValuationNs3 in
public theorem aux_lem_24128 : AuxStruct341 → algHomComplexDef_22 → subalgebraDef_27 → ringHomAlgHomCoeffDef_3 := by
  intro k hG hS K _ A m _ h0
  have hs := ((k.small K A).1 h0).2
  obtain ⟨ψ, hψ, hc⟩ := ring_hom_exists_of_alg_hom_lem (algebraMap K aux_sym_7787) hs h0 (m.coeff : A.auxDef_212)
    (fun j => (m.coord j : A.auxDef_212)) (by simpa using m.coeff_ne_zero)
  refine ⟨ψ, hψ, hc, fun c hc s => ?_⟩
  have h_step_27512 : ∀ d : K, ψ (algebraMap K _ d) = algebraMap K aux_sym_7787 d := RingHom.congr_fun hψ.1
  let _ : Algebra aux_sym_7787 ℂ := (IsAlgClosed.lift (R := ℚ) (S := aux_sym_7787) (M := ℂ)).toRingHom.toAlgebra
  let T : PEmpty → ℂ := PEmpty.elim
  obtain ⟨⟨w, T', hT'⟩, hG₂⟩ := hG s PEmpty
  have hT : valuationMvpolyComplexDef s w T := by rwa [show T = T' from funext fun i => i.elim]
  have hw : ∀ d, w (algebraMap aux_sym_7787 ℂ d) = s.v d := (hG₂ w T hT).2.1
  let ζ : A.auxDef_212 →+* ℂ := (algebraMap aux_sym_7787 ℂ).comp ψ
  let B := Subfield.closure (Set.range (aux_sym_363 K) ∪ Set.range T)
  obtain ⟨O, hO, hle⟩ := hS K PEmpty s w T B B hT rfl le_rfl (fun y hy => of_valuation_subfield_lem w B y hy)
    A.auxDef_212 0 Fin.elim0 ζ (of_alg_hom_lem_162 hs) (RingHom.ext fun d => by simp [ζ, h_step_27512])
    (fun y => by
      obtain ⟨d, rfl⟩ := hs y
      exact Subfield.subset_closure (Or.inl ⟨d, by simp [ζ, h_step_27512]⟩))
  have hreg := hc O hO fun r => by
    rw [← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  have hmem : algebraMap K A.auxDef_212 c * m.coeff ∈ O := by
    refine mem_of_subalgebra_lem_28 (L := K) h0 O
      (x := fun j => KaehlerDifferential.D K A.auxDef_212 (m.coord j : A.auxDef_212)) ?_
    simpa [AuxNs1953.kaehlerAlgHomCoeffDef, smul_smul] using hreg
  have h1 : s.v (algebraMap K aux_sym_7787 c * ψ m.coeff) ≤ 1 := by
    have := hle _ hmem
    simpa [ζ, hw, h_step_27512] using this
  simp only [valuationEnnrealNnrealDef, ENNReal.mul_iSup]
  refine iSup₂_le fun v t => iSup_le fun ht => ?_
  obtain ⟨aux_sym_6589, T₀, χ, -, e, rfl⟩ := ht
  have hχ := aux_sym_213 h0 e
  have h_step_5235 : v χ = s.v χ := by simpa using aux_sym_6589.const χ
  rw [← hχ, map_mul] at *
  rw [h_step_5235, ← hχ]
  exact_mod_cast (by simpa [map_mul] using h1)

end aux_sym_5167.aux_sym_6953.AuxNs108
