module
public import Proofs.MvPolynomial.MvpolyPolyIdeal41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs6308

theorem ring_hom_alg_hom_eq_of_poly_lem_3 (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem ne_zero_of_poly_lem_37 {G : ℚ[X][X]} (hG : polyAlgHomComplexDef_2 G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def auxDef_11935 (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem aux_injective_lem_75 (a b : ℤ) : Function.Injective (auxDef_11935 a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [auxDef_11935, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end AuxNs6308

open AuxNs6308 in
theorem aux_lem_26910 : AuxNs6308 := by
  intro V bound aux_sym_4470 aux_sym_4009 h_step_5367 aux_sym_7107 aux_sym_5064 aux_sym_4980 aux_sym_9145 h_step_321 r g h_step_47391
    hg G a b N hG aux_sym_8921 ⟨e, he, h_step_38034⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (polyDef_78 G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have h_step_20212 : polyAlgHomComplexDef_2 G₁ := h_step_5367 G a b hG
  have h_step_31724 : auxDef_11259 G₁ e := aux_sym_7107 G a b e h_step_38034
  have h_step_28501 : polyCoeffDef_27 G₁ r := aux_sym_4009 G a b r aux_sym_8921
  have h_step_36426 := hfin.image (auxDef_11935 a b)
  have hcard : (polyDef_78 G a b N).ncard = h_step_36426.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ h_step_36426, Set.ncard_image_of_injective _ (aux_injective_lem_75 a b)]
  rw [hcard]
  refine bound g 2 hg N hN {auxDef_14113 G₁} h_step_36426.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (aux_sym_4980 G₁ r h_step_28501).trans h_step_47391
  · exact aux_sym_9145 G₁ (ne_zero_of_poly_lem_37 h_step_20212)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, h_step_17262, hpb, h_step_805, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact h_step_17262
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact h_step_805
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have aux_sym_2202 : (fun i => ((auxDef_11935 a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [aux_sym_2202, aux_sym_5064 ℚ G₁, ring_hom_alg_hom_eq_of_poly_lem_3, hG₁, aux_sym_4470]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have aux_sym_2439 : MvPolynomial.aeval q (auxDef_14113 G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, aux_sym_5064 ℚ[X] G₁] at aux_sym_2439
      obtain ⟨h0, h1⟩ := h_step_321 G₁ e (q 0) (q 1) h_step_20212 h_step_31724 he aux_sym_2439
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end aux_sym_5167.AuxNs6785.AuxStruct209
