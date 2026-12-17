module
public import Proofs.Polynomial.PolyPrimeLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs5345

theorem of_poly_lem_165 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem prod_mem_of_poly_finset_lem_2 (f : ℤ[X]) (S : Finset ℤ) :
    (prodDef_37 f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [prodDef_37, Polynomial.map_prod, Polynomial.map_comp]

theorem alg_hom_complex_mem_of_poly_lem {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def polyAlgHomComplexDef_3 (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem norm_le_of_poly_alg_hom_lem {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ polyAlgHomComplexDef_3 g := by
  classical
  unfold polyAlgHomComplexDef_3
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem of_poly_lem_119 {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : polyAlgHomComplexDef_3 g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := norm_le_of_poly_alg_hom_lem (alg_hom_complex_mem_of_poly_lem hg h.1) (alg_hom_complex_mem_of_poly_lem hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end AuxNs5345

theorem aux_lem_29842 : AuxNs5345 := by
  unfold AuxNs5345
  intro f hf
  refine ⟨⌈AuxNs5345.polyAlgHomComplexDef_3 (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [AuxNs5345.prod_mem_of_poly_finset_lem_2]
  refine separable_prod' (fun s hs t ht aux_sym_8036 => ?_)
    (fun s _ => AuxNs5345.of_poly_lem_165 hf _)
  refine AuxNs5345.of_poly_lem_119 hf.ne_zero ?_
  have h := hS s hs t ht aux_sym_8036
  have h' : ((⌈AuxNs5345.polyAlgHomComplexDef_3 (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end aux_sym_5167.AuxNs6011
