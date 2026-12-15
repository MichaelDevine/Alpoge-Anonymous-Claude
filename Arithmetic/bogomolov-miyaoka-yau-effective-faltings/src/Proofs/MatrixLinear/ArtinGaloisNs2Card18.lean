import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

namespace MatrixLinearNs2880

open Module CoreArithmeticNs3662
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def cardDef_18 (d : Finset (MatrixLinearBaseNs Ω F ρ)) : Fin (sum_eq_lem_1098 d).card → Fin ρ → Ω := fun j => ((sum_eq_lem_1098 d).equivFin.symm j : Fin ρ → Ω)

theorem matrix_linear_mem_of_card_lem_4 (d : Finset (MatrixLinearBaseNs Ω F ρ)) (j : Fin (sum_eq_lem_1098 d).card) : cardDef_18 d j ∈ (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) :=
  ((sum_eq_lem_1098 d).equivFin.symm j).2

theorem matrix_linear_eq_lem_3652 (d : Finset (MatrixLinearBaseNs Ω F ρ)) : Set.range (cardDef_18 d) = (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact matrix_linear_mem_of_card_lem_4 d j
  · intro core_arithmetic_eq_lem_15176
    exact ⟨(sum_eq_lem_1098 d).equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp [cardDef_18]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def matrixMatrixDef_2 (d : Finset (MatrixLinearBaseNs Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem sum_zmod_eq_lem (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_eq_lem_2426 (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem val_exists_lem_2 (b : Valuation Ω ℝ≥0) {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem matrix_linear_prop_lem_1098 (b : Valuation Ω ℝ≥0) {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    AbelianHeightsNs22 b (matrixMatrixDef_2 (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := val_exists_lem_2 b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [sum_eq_lem_2426]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [sum_eq_lem_2426, matrixMatrixDef_2, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem matrix_linear_eq_lem_8202 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => matrixMatrixDef_2 (n := n) d b.1) ⊤ := by
  refine ⟨fun b => matrix_linear_prop_lem_1098 b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := mvpolyPolySumDef_62.level CoreArithmeticNs172.IsWittSubspaceLePred2 (d.image MatrixLinearBaseNs.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, sum_zmod_eq_lem a⟩
  · intro γ b b' hm a
    simp only [sum_zmod_eq_lem, matrixMatrixDef_2]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine matrix_linear_eq_lem_9138 (artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 (d.image MatrixLinearBaseNs.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, matrix_linear_eq_zero_lem_1390⟩ := val_exists_lem_2 b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 matrix_linear_eq_zero_lem_1390
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [sum_zmod_eq_lem, matrixMatrixDef_2, h1, one_mul]

theorem matrix_linear_le_lem_744 {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : coreArithmeticDef_68 ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end MatrixLinearNs2880

open CoreArithmeticNs3662 MatrixLinearNs2880 in
theorem matrix_linear_eq_lem_2404 : IsMatrixLinearEqPred1726 := by
  intro k
  unfold MatrixLinearNs2880 CoreArithmeticNs12.ArtinGaloisStruct86
  intro L Ω _ _ _ t hb F ρ d hc hs
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  set f := Fintype.linearCombination Ω (cardDef_18 d) with hf
  have hr : (⊤ : Submodule Ω (Fin (sum_eq_lem_1098 d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, matrix_linear_eq_lem_3652, hs]
  have hμ : MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => matrixMatrixDef_2 (n := (sum_eq_lem_1098 d).card) d b.1) ⊤ := matrix_linear_eq_lem_8202 mvpolyPolySumDef_62 hc
  have hq := ((k.val_fld_1726.degree L Ω t hb (Fin (sum_eq_lem_1098 d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).schemes_curves_prop_lem_1224 _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => coreArithmeticDef_68 (matrixMatrixDef_2 d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : coreArithmeticDef_68 (matrixMatrixDef_2 d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.val_fld_1726.norm Ω _ (Fin ρ → Ω) b.1).prop_fld_1910 (matrixMatrixDef_2 d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, matrixMatrixDef_2]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have core_arithmetic_eq_lem_15176 : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • cardDef_18 d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [core_arithmetic_eq_lem_15176]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (matrix_linear_mem_of_card_lem_4 d j))
  · intro h
    obtain ⟨i, hi, he, matrix_linear_eq_zero_lem_1390⟩ := val_exists_lem_2 b.1 hc
    have hm := h i hi
    rw [← matrix_linear_eq_lem_3652, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have matrix_eq_lem_2288 : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ matrix_linear_eq_zero_lem_1390, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_eq_zero_lem_1390
    rw [← matrix_eq_lem_2288]
    refine (matrix_linear_le_lem_744 _ f _).trans ?_
    rw [matrixMatrixDef_2, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end Arithmetic2.Parshin.ArtinGaloisNs2
