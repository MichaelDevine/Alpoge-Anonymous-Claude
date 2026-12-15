import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs690

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def polynomial_rings_mem_lem_2 (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def val_iff_lem_8 (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem submodule_iff_lem_212 (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = polynomial_rings_mem_lem_2 S v := by
  rw [polynomial_rings_mem_lem_2, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [submodule_iff_lem_212 S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem artin_galois_le_lem_1446 (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ val_iff_lem_8 b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem submodule_sum_le_lem_8 (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (polynomial_rings_mem_lem_2 S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, polynomial_rings_mem_lem_2, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    expDef_2 b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (core_arithmetic_eq_lem_15176 : polynomial_rings_mem_lem_2 S v = φ)
    (hq : val_iff_lem_8 b S v = coreArithmeticDef_68 (val_iff_lem_8 b S) (polynomial_rings_mem_lem_2 S) ⊤ φ) :
    expDef_2 b (S : Set Y) φ = coreArithmeticDef_68 (val_iff_lem_8 b S) (polynomial_rings_mem_lem_2 S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← core_arithmetic_eq_lem_15176, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [submodule_iff_lem_212 S v hs]; exact artin_galois_le_lem_1446 b S v _
  · refine le_csInf ⟨val_iff_lem_8 b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => artin_galois_le_lem_1446 b S v _, ?_⟩ ?_
    · rw [← core_arithmetic_eq_lem_15176, polynomial_rings_mem_lem_2, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, h_mem_hyp_2486, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, h_mem_hyp_2486 i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : polynomial_rings_mem_lem_2 S w = φ := by
        rw [hs, polynomial_rings_mem_lem_2, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : val_iff_lem_8 b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), polynomial_rings_mem_lem_2 S v = φ ∧ val_iff_lem_8 b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end ArtinGaloisNs690

theorem ArtinGaloisNs690 : IsArtinGaloisEqPred652 := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have log_height_finrank_log_le_lem_8 : ∀ j : S, PolynomialRingsNs10 (fun _ : ArtinGaloisDefsNs6 L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (matrix_linear_eq_zero_lem_1228 : ConvexMeasureNs18 (0 : ArtinGaloisDefsNs6 L t → ℝ)) using 1
      funext b
      simp [matrixLinearDef_900]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) log_height_finrank_log_le_lem_8).1
  have hd : ∀ b : ArtinGaloisDefsNs6 L t, prod_eq_lem_8 (fun (_ : S) _ => (1 : ℝ≥0)) b = ArtinGaloisNs690.val_iff_lem_8 b.1 S := by
    intro b
    funext z
    simp [prod_eq_lem_8, ArtinGaloisNs690.val_iff_lem_8]
  have hA' : MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => ArtinGaloisNs690.val_iff_lem_8 b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have h_eq_hyp_322 : ∀ b : ArtinGaloisDefsNs6 L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      expDef_2 b.1 (S : Set Y) φ = coreArithmeticDef_68 (ArtinGaloisNs690.val_iff_lem_8 b.1 S) (ArtinGaloisNs690.polynomial_rings_mem_lem_2 S) ⊤ φ ∧
      ∃ v : S → Ω, ArtinGaloisNs690.polynomial_rings_mem_lem_2 S v = φ ∧
        ArtinGaloisNs690.val_iff_lem_8 b.1 S v = coreArithmeticDef_68 (ArtinGaloisNs690.val_iff_lem_8 b.1 S) (ArtinGaloisNs690.polynomial_rings_mem_lem_2 S) ⊤ φ := by
    intro b φ hφ
    rw [← ArtinGaloisNs690.submodule_sum_le_lem_8] at hφ
    obtain ⟨v, -, core_arithmetic_eq_lem_15176, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).prop_fld_1910 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨ArtinGaloisNs690.eq b.1 S φ v core_arithmetic_eq_lem_15176 hq, v, core_arithmetic_eq_lem_15176, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).schemes_curves_prop_lem_1224 _ (ArtinGaloisNs690.polynomial_rings_mem_lem_2 S) ⊤ hA').1
    rw [ArtinGaloisNs690.submodule_sum_le_lem_8] at hQ
    exact hQ.congr fun b φ hφ => ((h_eq_hyp_322 b φ hφ).1).symm
  · obtain ⟨heq, v, core_arithmetic_eq_lem_15176, hq⟩ := h_eq_hyp_322 b φ hφ
    refine ⟨ArtinGaloisNs690.ext S v, fun s hs => ?_, by rw [ArtinGaloisNs690.sum_ext, core_arithmetic_eq_lem_15176]⟩
    rw [ArtinGaloisNs690.submodule_iff_lem_212 S v hs]
    exact (ArtinGaloisNs690.artin_galois_le_lem_1446 b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact ArtinGaloisNs690.le b.1 S c r hc

end Arithmetic2.Parshin.MatrixLinearNs1896
