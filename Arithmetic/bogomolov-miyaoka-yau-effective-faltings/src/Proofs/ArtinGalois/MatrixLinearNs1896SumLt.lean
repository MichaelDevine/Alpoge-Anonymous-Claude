import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.InterRangeAbsExists64
import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace Local2

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [MatrixLinearNs232 Ω F] {t : Ω}

def IsSumLtPred (b : Valuation Ω ℝ≥0) (P : Place Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.polynomial_rings_exists_lem_18 ^ P.nat_deg_exists_lem g))

variable (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} {P : Place Ω F}
include hC

theorem artin_galois_ne_zero_lem_360 {g : F} (hg : g ≠ 0) : IsSumLtPred b P g ≠ 0 := (map_ne_zero b).2 (artin_galois_ne_zero_lem_326 hC P hg).2.2

theorem artin_galois_ne_zero_lem_560 {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : IsSumLtPred b P (g * g') = IsSumLtPred b P g * IsSumLtPred b P g' := by
  unfold IsSumLtPred
  rw [hC.val_eq_lem_308 Ω F P g g' hg hg', zpow_add₀ (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), mul_div_mul_comm,
    P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr (artin_galois_ne_zero_lem_326 hC P hg).2.1.ge)
      (Or.inr (artin_galois_ne_zero_lem_326 hC P hg').2.1.ge), map_mul]

theorem core_arithmetic_eq_lem_13996 (hm : ArtinGaloisStruct332 L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : Place Ω F) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1) := by
  obtain ⟨i, hi, h⟩ := artin_galois_exists_lem_370 hs P
  simp only [core_arithmetic_eq_lem_236, artin_galois_ne_zero_lem_600 _ fun i => P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P)]
  exact artin_galois_ne_zero_lem_150 hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (artin_galois_ne_zero_lem_326 hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.suppSumProdDef 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.suppSumProdDef (P.nat_deg_exists_lem g) a ∧ b (P.val (a / P.polynomial_rings_exists_lem_18 ^ P.nat_deg_exists_lem g)) ≤ IsSumLtPred b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h1
    (Or.inr (artin_galois_ne_zero_lem_326 hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.nat_deg_exists_lem g = P.nat_deg_exists_lem g' ∧ IsSumLtPred b P g = IsSumLtPred b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := le hC hV hg h.ge
  have e : P.nat_deg_exists_lem g = P.nat_deg_exists_lem g' := le_antisymm ((P.matrix_linear_iff_lem_570 hg').1 mvpoly_poly_eq_lem_1986) ((P.matrix_linear_iff_lem_570 hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at polynomial_rings_eq_lem_4406)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : ArtinGaloisMemNs S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V ∧
    P.nat_deg_exists_lem g = -val_iff_lem_160 Ω S P ∧ IsSumLtPred b P g = core_arithmetic_eq_lem_236 (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := val_exists_lem_178 (K := K) hS V
  have h0 : g ≠ 0 := fun h => artin_galois_ne_zero_lem_692 (core_arithmetic_eq_lem_154 K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ val_le_lem_96 hS V s.2)
  have h2 : P.nat_deg_exists_lem g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := artin_galois_exists_lem_370 hS.matrix_linear_ne_zero_of_matrix_lem_2 P
    exact le_antisymm (h ▸ (P.matrix_linear_iff_lem_570 hi).1 (h1 i).1) (artin_galois_le_lem_2892 (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [val_iff_lem_160, artin_galois_ne_zero_lem_94 hC hS.matrix_linear_ne_zero_of_matrix_lem_2, neg_neg, h2], ?_⟩
  rw [core_arithmetic_eq_lem_236, ← h2, IsSumLtPred]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.polynomial_rings_exists_lem_18 ^ P.nat_deg_exists_lem g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end Local2

theorem core_arithmetic_eq_lem_6700 : IsCoreArithmeticEqPred126 := by
  intro ⟨hC, hA⟩ h_step_hyp_33654 _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := h_step_hyp_33654 L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : ArtinGaloisNs28 K, PolynomialRingsNs30 L Ω F N → ∃ S T : Finset F, ArtinGaloisMemNs S ∧ ArtinGaloisMemNs T ∧ CombinatoricsGraphNs772 L Ω N (core_arithmetic_eq_lem_154 K S - core_arithmetic_eq_lem_154 K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, PolynomialRingsNs30 L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = matrix_linear_le_lem_4 N (V P b) ∧
      P.nat_deg_exists_lem g = -(val_iff_lem_160 Ω (S N) - val_iff_lem_160 Ω (T N)) P ∧ Local2.IsSumLtPred b.1 P g =
        core_arithmetic_eq_lem_236 (fun s : S N => (s : F)) P b.1 / core_arithmetic_eq_lem_236 (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := Local2.top hC (v2 P b) (hS N h)
    obtain ⟨g', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := Local2.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 matrix_linear_eq_lem_4104, by rw [hN N h _ (v1 P b).over, artin_galois_eq_lem_2674, map_div₀, map_div₀, a1, mvpoly_poly_eq_lem_1986], ?_, ?_⟩
    · rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 a0 matrix_linear_eq_lem_4104, a2, polynomial_rings_eq_lem_4406, Finsupp.sub_apply]
      ring
    · rw [← a3, ← polynomial_rings_eq_lem_3516, eq_div_iff (Local2.artin_galois_ne_zero_lem_360 hC matrix_linear_eq_lem_4104), ← Local2.artin_galois_ne_zero_lem_560 hC (div_ne_zero a0 matrix_linear_eq_lem_4104) matrix_linear_eq_lem_4104, div_mul_cancel₀ _ matrix_linear_eq_lem_4104]
  refine ⟨fun N => val_iff_lem_160 Ω (S N) - val_iff_lem_160 Ω (T N),
    fun N P b => core_arithmetic_eq_lem_236 (fun s : S N => (s : F)) P b.1 / core_arithmetic_eq_lem_236 (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, matrix_linear_eq_lem_12938⟩ := ex N'' ((h.add h').congr e) P b
    have := Local2.eq hC (v2 P b) c0 (mul_ne_zero a0 matrix_linear_eq_lem_4104) (by
      rw [c1, e _ (v1 P b).over, core_arithmetic_le_lem_6606, map_mul, map_mul, a1, mvpoly_poly_eq_lem_1986])
    rw [hC.val_eq_lem_308 Ω F P _ _ a0 matrix_linear_eq_lem_4104, Local2.artin_galois_ne_zero_lem_560 hC a0 matrix_linear_eq_lem_4104, a2, a3, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, c2, matrix_linear_eq_lem_12938, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := Local2.top hC (v2 P b) hR
    obtain ⟨g', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ex _ (artin_galois_eq_lem_7160 hR) P b
    have := Local2.eq hC (v2 P b) matrix_linear_eq_lem_4104 a0 (mvpoly_poly_eq_lem_1986.trans a1.symm)
    rw [a2, a3, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.artin_galois_ne_zero_lem_326 hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (Local2.core_arithmetic_eq_lem_13996 hC hm (hS N h).matrix_linear_ne_zero_of_matrix_lem_2 P) (Local2.core_arithmetic_eq_lem_13996 hC hm (hT N h).matrix_linear_ne_zero_of_matrix_lem_2 P)
    refine (congrArg ConvexMeasureNs18 (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, artin_galois_le_lem_1172 (Inter.artin_galois_ne_zero_lem_70 hC (hS N h).matrix_linear_ne_zero_of_matrix_lem_2 P _)
      (inv_ne_zero (Inter.artin_galois_ne_zero_lem_70 hC (hT N h).matrix_linear_ne_zero_of_matrix_lem_2 P _)), log_le_lem_40, sub_eq_add_neg]
  · rw [sum_eq_lem_42, PolynomialRingsChainNs4.right hB (hN N h).matrix_linear_prop_of_mvpoly_poly_lem_16, map_sub, mul_sub, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, Int.cast_sub]
    exact congrArg₂ _ (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y hy _ _ (hS N h).matrix_linear_ne_zero_of_matrix_lem_2).fibre (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y hy _ _ (hT N h).matrix_linear_ne_zero_of_matrix_lem_2).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.val_fld_2362 Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := Local2.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end Arithmetic2.Parshin.MatrixLinearNs1896
