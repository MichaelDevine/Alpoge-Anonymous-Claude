module
public import Proofs.ArtinGalois.LogCotangentBoundsArtinGaloisLe
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm ArtinGaloisNs2802.PolynomialRingsNs1236

namespace CombinatoricsGraphNs528

variable {K τ : Type} [Field K]

def specialise (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem artin_galois_eq_of_mvpoly_poly_lem_82 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (specialise y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [specialise, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [specialise, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [specialise, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem combinatorics_graph_ne_zero_of_mvpoly_poly_lem_8 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : specialise y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [specialise, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def combinatoricsGraphDef_664 [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((IsMvpolyPolyCardLePred38 (Option τ) g).filter fun H => H ≠ 0 ∧ Bounded2 g H).biUnion fun H => (specialise y H).roots.toFinset

theorem combinatorics_graph_mem_lem_10 [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : AlgOfSize g y a) : a ∈ combinatoricsGraphDef_664 y g := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_analytic_hyp_18⟩ := ha
  unfold combinatoricsGraphDef_664
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨supp_mem_of_mvpoly_poly_lem_4 h_step_hyp_60686, h_ne_zero_hyp_280, h_step_hyp_60686⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (combinatorics_graph_ne_zero_of_mvpoly_poly_lem_8 hy h_ne_zero_hyp_280), Polynomial.IsRoot, artin_galois_eq_of_mvpoly_poly_lem_82]
  exact h_analytic_hyp_18

theorem combinatorics_graph_eq_lem_4472 [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ combinatoricsGraphDef_664 y g) : AlgOfSize g y a := by
  classical
  unfold combinatoricsGraphDef_664 at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, h_ne_zero_hyp_280, h_step_hyp_60686⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, artin_galois_eq_of_mvpoly_poly_lem_82] at ha
  exact ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ha.2⟩

theorem card_le_lem_256 [Fintype τ] (y : τ → K) (g : ℕ) :
    (combinatoricsGraphDef_664 y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold combinatoricsGraphDef_664
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (IsMvpolyPolyCardLePred38 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded2 g H), (specialise y H).roots.toFinset.card
      ≤ ∑ _H ∈ (IsMvpolyPolyCardLePred38 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded2 g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have h_step_hyp_60686 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans h_step_hyp_60686.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using card_le_lem_734 (σ := Option τ) (e := g)

end CombinatoricsGraphNs528

open CombinatoricsGraphNs528 ArtinGaloisBoundsNs2 in
theorem combinatorics_graph_eq_lem_1068 : CombinatoricsGraphNs528 := by
  classical
  intro G G' matrix_eq_zero_lem_168 hT E g ι _ w hw hgen
  have hG := matrix_eq_zero_lem_168.1
  have h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := combinatoricsGraphDef_664 E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (artin_galois_le_lem_3310 hG g 5)
  have h_measurable_hyp_90 : G g ≤ G^[5] g := by simpa using combinatorics_graph_le_lem_1586 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (card_le_lem_256 E.y g).trans ((abelian_heights_le_lem_54 hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have h_lt_hyp_1852 : ∀ x ∈ 𝒢, AlgOfSize (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact artin_galois_prop_lem_3028 (combinatorics_graph_eq_lem_4472 hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have matrix_linear_ne_zero_lem_686 := combinatorics_graph_eq_lem_4472 ha
      exact artin_galois_prop_lem_3028 (h_eq_hyp_9320.1 E g a a matrix_linear_ne_zero_lem_686 matrix_linear_ne_zero_lem_686).2.2.2.1 h_measurable_hyp_90
  have h_lt_hyp_1256 : E.ConvexMeasureNs1988 (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => artin_galois_prop_lem_3028 (hw.2.2 l) hgm⟩
  obtain ⟨h, h_step_hyp_32836, infPlaceFinPlaceDiscrDef, matrix_linear_exists_lem_288⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 h_lt_hyp_1256 hgen ⟨hcard, h_lt_hyp_1852⟩
  have val_fld_5570 : G (G^[5] g) ≤ G' g := by
    have := abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_32836 val_fld_5570, infPlaceFinPlaceDiscrDef, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, h_step_hyp_56860, hzw⟩ := matrix_linear_exists_lem_288 F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := combinatorics_graph_mem_lem_10 E.indep ha
  have h_le_hyp_12114 : a ∈ z.A := h_step_hyp_56860 a (Finset.mem_union_left _ haS)
  refine ⟨h_le_hyp_12114, fun h0 core_arithmetic_eq_lem_15176 => ?_⟩
  have h_step_hyp_3272 : a⁻¹ ∈ z.A := h_step_hyp_56860 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, h_le_hyp_12114⟩ * z.φ ⟨a⁻¹, h_step_hyp_3272⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, h_le_hyp_12114⟩ := by simp [Arithmetic2.V.CoreArithmeticNs62.val, h_le_hyp_12114]
  rw [hva] at core_arithmetic_eq_lem_15176
  rw [core_arithmetic_eq_lem_15176, zero_mul] at hφ
  exact zero_ne_one hφ

end Corollaries.LogCotangent
