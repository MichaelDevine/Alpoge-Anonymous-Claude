import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs340
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def CoreArithmeticNs3170 (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem artin_galois_eventually_lem_132 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : CoreArithmeticNs3170 R κ ϑ g) (hh' : CoreArithmeticNs3170 R κ ϑ h) : CoreArithmeticNs3170 R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem artin_galois_prop_lem_1800 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : CoreArithmeticNs3170 R κ ϑ g) : CoreArithmeticNs3170 R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem schemes_curves_prop_lem_1026 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, CoreArithmeticNs3170 R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : CoreArithmeticNs3170 R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact artin_galois_eventually_lem_132 (hR hx') (hR hy') hx hy

end SchemesCurvesNs340

theorem SchemesCurvesNs340 : IsSchemesCurvesEqPred10 := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ val_fld_2606 z
  have hη : sum_eq_lem_44 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have mvpoly_poly_submodule_exists_lem_6 : sum_eq_lem_44 φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have h_step_hyp_37286 : Φ.c (sum_eq_lem_44 φ.q) ≠ 0 := (hS Φ (sum_eq_lem_44 φ.q)).1
  have hunit : IsUnitAt (sum_eq_lem_44 φ.q) (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q)) := (hS Φ (φ.i z)).2.2.1 _ mvpoly_poly_submodule_exists_lem_6
  obtain ⟨⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have matrix_linear_le_lem_1358 : ∀ a b α β, Value2 φ.q a α → Value2 φ.q b β → Value2 φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨polynomial_rings_lt_lem_106, rfl⟩ := (core_arithmetic_eq_lem_15176 _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (core_arithmetic_eq_lem_15176 _ _).1 hb
    exact (core_arithmetic_eq_lem_15176 _ _).2 ⟨mul_mem polynomial_rings_lt_lem_106 hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have h_le_hyp_5262 : κ ≠ 0 := (abs_sum_le_lem_246 _).2 hunit
  have h_step_hyp_39124 : Value2 φ.q (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q)) κ := (core_arithmetic_eq_lem_15176 _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.WittSubspaceWeightsNs (Φ.c (φ.i z)) F e → e ∈ SmoothCurve.localRing (φ.i z) → ∀ f',
      Value2 φ.q F f' → ∃ e' ∈ SmoothCurve.localRing z, (IsUnitAt z e' ↔ IsUnitAt (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e polynomial_rings_eq_lem_5442 he f' hf'
    obtain ⟨e', h_le_hyp_13664, h_step_hyp_24616, h_step_hyp_2844, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', h_step_hyp_24616, h_step_hyp_2844, val_fld_2606.2 F (e * (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q))) f' (e' * κ) ?_ hf'
      (matrix_linear_le_lem_1358 _ _ _ _ h_le_hyp_13664 h_step_hyp_39124)⟩
    unfold SchemesCurvesNs914.WittSubspaceWeightsNs at polynomial_rings_eq_lem_5442 ⊢
    rw [polynomial_rings_eq_lem_5442]
    congr 1
    field_simp
  refine ⟨κ, h_le_hyp_5262, h_step_hyp_39124, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, h_step_hyp_3004⟩ := Φ.convex_measure_exists_lem_112 (φ.i z)
    have h_mem_hyp_338 : sum_eq_lem_44 φ.q ∈ χ.U := mvpoly_poly_submodule_exists_lem_6.mem_open χ.U.isOpen h_step_hyp_3004
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.toArtinGaloisNs1844).1 h_mem_hyp_338
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.toArtinGaloisNs1844).2 t ρ hres
    have h_mem_hyp_906 : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact h_mem_hyp_338
    have h_le_hyp_14420 : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := h_step_hyp_3004
    have h_step_hyp_7826 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) h_mem_hyp_906
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ SmoothCurve.localRing z := by
      intro g hg
      rw [hadj] at hg
      exact (h_step_hyp_7826.2.1 g).1 hg z h_le_hyp_14420
    have hgen : ∀ s ∈ Set.range ρ, SchemesCurvesNs340.CoreArithmeticNs3170 (SmoothCurve.localRing z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have h_lt_hyp_644 := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) h_step_hyp_3004).1
      obtain ⟨e, he, polynomial_rings_eq_lem_5442⟩ := (hS Φ (φ.i z)).2.2.2 _ h_lt_hyp_644
      obtain ⟨e', matrix_linear_eq_zero_lem_1192, -, hD⟩ := step _ e polynomial_rings_eq_lem_5442 he (ρ a) (hres.2.2 a)
      exact ⟨e', matrix_linear_eq_zero_lem_1192, hD⟩
    obtain ⟨s, h_step_hyp_13802, hs0, h_mem_hyp_2552, h_step_hyp_26620⟩ := (h_step_hyp_7826.2.2 hW).1 z h_le_hyp_14420 f hf
    rw [← hadj] at h_step_hyp_13802 h_step_hyp_26620
    have hgs := SchemesCurvesNs340.schemes_curves_prop_lem_1026 hsub hgen h_step_hyp_13802
    have h_eq_hyp_8086 := SchemesCurvesNs340.schemes_curves_prop_lem_1026 hsub hgen h_step_hyp_26620
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact SchemesCurvesNs340.artin_galois_eventually_lem_132 (hsub h_step_hyp_26620) h_mem_hyp_2552 h_eq_hyp_8086 (SchemesCurvesNs340.artin_galois_prop_lem_1800 h_mem_hyp_2552 hgs)
  · obtain ⟨F, hF', e, polynomial_rings_eq_lem_5442, h_submodule_mem_hyp_8⟩ := (hN Φ E φ).1 z
    obtain ⟨f', h_step_hyp_9774, h_step_hyp_37650, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, h_step_hyp_2844, hD⟩ := step F e polynomial_rings_eq_lem_5442 h_submodule_mem_hyp_8.2.1 f' h_step_hyp_9774
    exact ⟨f', h_step_hyp_37650, e', h_step_hyp_2844.2 h_submodule_mem_hyp_8, hD⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
