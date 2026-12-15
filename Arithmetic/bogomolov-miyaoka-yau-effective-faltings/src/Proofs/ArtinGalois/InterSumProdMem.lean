import Proofs.ArtinGalois.InterMvpolyPolyExists

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2584

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} [MatrixLinearNs232 Ω F] {t : Ω}
  (k : ArtinGaloisNs206) (l : MatrixLinearStruct228) (ht : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M)
include k l ht X hM

theorem sum_prod_mem_lem_118 {J : Type} (A : Finset J) (G : J → S.CoreArithmeticNs3758 → F) (m : J → ℤ) (hG : ∀ j, AbsStruct16 M (G j)) :
    AbsStruct16 M (∏ j ∈ A, G j ^ m j) ∧ log_height_le_lem_26 M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • log_height_le_lem_26 M (G j) := by
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 one_ne_zero, x.artin_galois_eq_zero_lem_10 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (log_sum_prod_exists_lem _ (hG j)).1 (m j)
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := (log_sum_prod_exists_lem _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨witt_subspace_eq_lem_336, by rw [core_arithmetic_exists_lem_182, p2, ih.2]⟩

theorem artin_galois_eq_lem_2944 (hF : ConvexMeasureNs1988) (hG : IsArtinGaloisLePred178) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : CoreArithmeticNs150 Φ s)
    (hΦ : MatrixLinearNs364 M Φ) (x : Place Ω F) : lead b.1 x (IsArtinGaloisNeZeroPred2 M s (M.sp x)) = matrixLinearDef_900 (core_arithmetic_eq_lem_236 s x b.1) := by
  obtain ⟨g1, g2, -, -, artin_galois_eq_lem_1364⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.core_arithmetic_iff_lem_880 x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [artin_galois_eq_lem_1364, lead, h1]

end ArtinGaloisNs2584

theorem artin_galois_eq_lem_6606 : IsArtinGaloisEqPred504 := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F)
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  suffices h : ∀ b : ArtinGaloisDefsNs6 L t, 0 ≤ E ∧ _ from ⟨(h (k.artin_galois_eq_lem_5900 ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, artin_galois_eq_lem_10278, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := ArtinGaloisNs2584.sum_prod_mem_lem_118 k l ht X hM Finset.univ (fun j => IsArtinGaloisNeZeroPred2 M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, IsArtinGaloisNeZeroPred2 M (s' j) ^ m j) β = ∏ j, IsArtinGaloisNeZeroPred2 M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, IsArtinGaloisNeZeroPred2 M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : polynomial_rings_eq_lem_776 Ω s σ = core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M (IsArtinGaloisNeZeroPred2 M s) := by rw [g2, polynomial_rings_eq_lem_776]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ IsAbsMemPred10 M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := (core_arithmetic_le_lem_2942 _).1 hmem
  rw [core_arithmetic_le_lem_1704, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at polynomial_rings_not_lem_24
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.val_fld_2362 Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.matrix_linear_iff_lem_570 hφ] at this
    rw [hE, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold tensorLiouvilleDef_8 at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (matrixLinearDef_900 (b.1 (x.val (σ / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem σ))) - matrixLinearDef_900 (core_arithmetic_eq_lem_236 s x b.1))) =
      E.sum fun x j => j * matrixLinearDef_900 (b.1 (x.val (σ / IsArtinGaloisNeZeroPred2 M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← ArtinGaloisNs1706.card_eq_lem_2 k l ht X hM g1 hσ.1 (M.core_arithmetic_iff_lem_880 x)] at h0
    simp only
    rw [← artin_galois_eq_lem_4442 _ h0, (artin_galois_eq_lem_9582 hC b.1 x).core_arithmetic_eq_lem_300 hσ.1 (g1.ne _), ArtinGaloisNs2584.artin_galois_eq_lem_2944 k l ht X hM hF hG hs hΦ, lead]
  have e2 : (polynomial_rings_eq_lem_776 Ω s σ).sum (fun x j => (j : ℝ) * (matrixLinearDef_900 (b.1 (x.val (φ / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem φ))) -
      ∑ j, m j * matrixLinearDef_900 (core_arithmetic_eq_lem_236 (s' j) x b.1))) = (polynomial_rings_eq_lem_776 Ω s σ).sum fun x j => j * matrixLinearDef_900 (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← ArtinGaloisNs1706.card_eq_lem_2 k l ht X hM p1 hφ (M.core_arithmetic_iff_lem_880 x)] at h0
      have hA := artin_galois_eq_lem_9582 hC b.1 x
      simp only
      rw [← artin_galois_eq_lem_4442 _ h0, hA.core_arithmetic_eq_lem_300 hφ (p1.ne _), hG', hA.sum_prod_mem_of_mvpoly_poly_lem _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.matrix_linear_eq_lem_194 ((g' j).1.ne _) (m j)).trans
          (by rw [ArtinGaloisNs2584.artin_galois_eq_lem_2944 k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / artinGaloisDef_732 M (IsArtinGaloisNeZeroPred2 M s) i = r := fun i => by
    rw [hr i, ← (artin_galois_eq_lem_10278 i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have matrix_linear_eq_lem_9940 : IsAbsExistsPred84 s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [artinGaloisDef_1494, hr', Finset.sup_const Finset.univ_nonempty]
  have matrix_linear_eq_lem_662 : (∑ j, m j * (matrix_eq_of_mvpoly_poly_lem_14 Ω (s' j)).deg_ne_lem : ℤ) = ∑ i, artinGaloisDef_464 M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [SchemesCurvesNs8.deg_ne_lem]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, ih]
  have matrix_linear_eq_lem_8308 : matrixLinearDef_900 (b.1 (c b)) * (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem ≤ ∑ i, matrixLinearDef_900 (M.v i φ / artinGaloisDef_732 M G' i) * artinGaloisDef_464 M (IsArtinGaloisNeZeroPred2 M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (log_sum_prod_ne_zero_lem
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (core_arithmetic_le_lem_1400 i))) (le_trans ?_ polynomial_rings_not_lem_24)) (by exact_mod_cast (artin_galois_eq_lem_10278 i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / artinGaloisDef_732 M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, Int.cast_sum]
  linarith

end Arithmetic2.Parshin.Inter
