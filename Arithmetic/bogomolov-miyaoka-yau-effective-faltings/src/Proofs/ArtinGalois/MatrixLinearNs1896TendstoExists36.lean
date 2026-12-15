import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem tendsto_exists_lem_36 {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_8370 : PolynomialRingsNs1688 := by
  intro ⟨hC, hA⟩ h_step_hyp_42604 h_step_hyp_61088 h_step_hyp_25424 h_step_hyp_26900 h_eq_hyp_2486 h_step_hyp_11368 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.val_fld_5836
  obtain ⟨E, l, hL⟩ := h_step_hyp_26900 L Ω K t x ht hx B hB F y hy
  have hfin := h_eq_hyp_2486 L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := h_step_hyp_11368 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, h_exists_hyp_124⟩ := h_step_hyp_25424 Ω F
  set A := core_arithmetic_eq_lem_154 K ({1, u} : Finset F) with hA'
  have dA : PolynomialRingsNs30 L Ω F A := artin_galois_eq_lem_7160 (artin_galois_eq_lem_5944 u)
  have IsPolynomialRingsLePred180 : E A = val_iff_lem_160 Ω {1, u} := (hL.cl _ (artin_galois_eq_lem_5944 u)).1
  obtain ⟨c, ci, hc⟩ := tendsto_exists_lem_36 hfin
  choose Z h1 h2 h3 using hc
  have core_arithmetic_eq_lem_15176 : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.suppSumProdDef 1 (u - IsAbelianHeightsLePred24 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - IsAbelianHeightsLePred24 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - IsAbelianHeightsLePred24 Ω (c n') := by
        simp only [IsAbelianHeightsLePred24, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have coeff_ne_zero_of_val_lem : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => coeff_ne_zero_of_val_lem n n' h (P.abs_eq_zero_lem_240 hC.val_fld_270 ?_)
    have := P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (Or.inr (h2 n P p1).1.ge) (core_arithmetic_eq_lem_15176 n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (val_iff_lem_160 Ω ({1, u} : Finset F)).deg_ne_lem := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (h_exists_hyp_124 u hm).2
  have IsPolyCoeffNatDegLePred6 := hL.deg N hP.1
  have hg : 2 * (genus Ω F : ℤ) ≤ (E N).deg_ne_lem := by have := hP.2; rw [IsPolyCoeffNatDegLePred6] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).deg_ne_lem.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, v1, v2, -, matrix_linear_le_lem_1238⟩ := h_step_hyp_61088 Ω F (E N) ((Finset.range k).biUnion Z)
  have convexMeasureDef_132 := hL.size N hP.1
  refine ⟨submoduleDef_78 (prod_eq_lem_8 fun P : (Finset.range k).biUnion Z => l N P) ((matrixDef_200 Ω (E N)).map matrix_linear_ne_zero_of_mvpoly_poly_lem_16), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.polynomial_rings_eq_zero_lem_4 hP.1 dA j
  rw [IsPolynomialRingsLePred180] at e1
  have cont_eq_lem_108 := hP.1.add (dA.polynomial_rings_eq_zero_lem_4 j)
  have hd' : (E (N + (j : ℚ) • A)).deg_ne_lem = (E N).deg_ne_lem + j * (val_iff_lem_160 Ω ({1, u} : Finset F)).deg_ne_lem := by
    rw [e1, SchemesCurvesNs8.witt_subspace_le_lem_1044, artin_galois_ne_zero_lem_880]
  have hP' : MatrixLinearProductsNs L t y B (N + (j : ℚ) • A) := ⟨cont_eq_lem_108, by
    rw [hL.deg _ cont_eq_lem_108, hd']
    have : 0 ≤ j * (val_iff_lem_160 Ω ({1, u} : Finset F)).deg_ne_lem := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, core_arithmetic_le_lem_3474⟩ := d2 ν U hI
  have := hC.val_fld_3990 Ω F (E (N + (j : ℚ) • A))
  have combinatoricsGraphDef_120 : U = matrixDef_200 Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have combinatorics_graph_eq_lem_3330 : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.polynomial_rings_exists_lem_18 ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := core_arithmetic_le_lem_3474 b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := h_step_hyp_61088 Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have complexAnalyticDef_66 := complexAnalyticDef_128 (by rw [hcard, sc, hd']; omega)
  rw [← combinatoricsGraphDef_120] at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_66
  obtain ⟨g1, g2⟩ := h_step_hyp_42604 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => convexMeasureDef_132 P
  have linear_recurrence_eq_lem_486 := artin_galois_le_of_submodule_lem hA ht ev hI.1 (by rw [complexAnalyticDef_66]; exact g1) fun b v core_arithmetic_eq_lem_15176 =>
      (core_arithmetic_le_lem_3728 fun P : s.biUnion Z => convexMeasureDef_132 P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [abelianHeightsDef_260 v core_arithmetic_eq_lem_15176, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact combinatorics_graph_eq_lem_3330 n P hn b v core_arithmetic_eq_lem_15176
  rw [complexAnalyticDef_66, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at linear_recurrence_eq_lem_500
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - IsAbelianHeightsLePred24 Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have mvpolyPolyDef_862 : U ⊓ LinearMap.ker ev = matrixDef_200 Ω (E N - core_arithmetic_eq_lem_300 Ω p) := by
    rw [complexAnalyticDef_38, e1, hp, sum_prod_mem_lem_56 hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ matrixDef_200 Ω (E N - core_arithmetic_eq_lem_300 Ω p) ↔ p⁻¹ * φ ∈ matrixDef_200 Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (matrixDef_200 Ω (E N)).map matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := by
    rw [Submodule.map_comp, mvpolyPolyDef_862]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have linear_recurrence_eq_lem_320 := artin_galois_le_of_submodule_lem_6 hA ht (ν' := prod_eq_lem_8 fun P : (Finset.range k).biUnion Z => l N P)
    (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ∘ₗ LinearMap.mulLeft Ω p⁻¹) (submodule_deg_le_lem hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (submodule_deg_le_lem hA ht (h_step_hyp_42604 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => convexMeasureDef_132 P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at linear_recurrence_eq_lem_320; linarith
  · have m := (hq v).mp (mvpolyPolyDef_862 ▸ hv')
    refine (core_arithmetic_le_lem_3728 fun P : (Finset.range k).biUnion Z => convexMeasureDef_132 P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.suppSumProdDef 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.suppSumProdDef 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.matrix_linear_le_lem_176 hC.val_eq_lem_308 q.1 q'.1, by
          rw [P.1.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := core_arithmetic_eq_lem_15176 n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.artinGaloisDef_482 Ω F P.1 0 _ _ (P.1.sum_mem_lem_1812 zero_le_one q)
            (P.1.artin_galois_eq_lem_1500 hC.val_fld_270 (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := combinatorics_graph_eq_lem_3330 n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hpP.1
      (artin_galois_eq_lem_2166 hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ matrixDef_200 Ω (E N) ⊓ LinearMap.ker matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := ⟨(hq v).mp (mvpolyPolyDef_862 ▸ hv'), h0⟩
    rw [v2, hC.val_fld_1184 Ω F _ (by
      rw [matrix_linear_le_lem_1238, hcard, Finset.card_range]
      have : (E N).deg_ne_lem < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end Arithmetic2.Parshin.MatrixLinearNs1896
