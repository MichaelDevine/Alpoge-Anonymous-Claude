import Proofs.ArtinGalois.Data2ArtinGalois50

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem polynomial_rings_eq_lem_2166 (k : ArtinGaloisNs206) (no : IsCoreArithmeticEqPred2592) (core_arithmetic_ne_zero_lem_632 : ArtinGaloisStruct60) (lc : IsCoreArithmeticMemPred10) (fb : IsCoreArithmeticEqZeroPred14) (ce : IsFinPlaceFinrankExistsPred2) (mvpolyPolyDef_720 : IsArtinGaloisIffPred100)
    (ta : Tangent2) (IsMvpolyPolyCardExistsPred10 : ArtinGaloisStruct388) (polynomial_rings_exists_lem_180 : CoreArithmeticNs56) : CoreArithmeticNs1034 := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ genus Ω F := hD.genus ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_632 Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := IsMvpolyPolyCardExistsPred10 L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.matrixLinearDef_800 ≤ integrable_integral_eq_of_tendsto_lem fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_808 J (IsIntegralExistsPred β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : mvpoly_poly_eq_lem_28 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * mvpoly_poly_eq_lem_28 D.X D.b (D.u a) η := by
        simp only [mvpoly_poly_eq_lem_28, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * artin_galois_exists_lem_16 (IsIntegralExistsPred β.1) D.abelian_heights_le_lem_14.b D.abelian_heights_le_lem_14.u S.r) (⨅ ν, D.abelian_heights_le_lem_14.artinGaloisDef_322 J (IsIntegralExistsPred β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.genus] at this
        rw [CombinatoricsGraphNs.artinGaloisDef_808, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.abelian_heights_le_lem_14.artinGaloisDef_322 J (IsIntegralExistsPred β.1) ν)
        have := hB.char
        have hu : IsIntegralExistsPred β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [core_arithmetic_eq_lem_17096, this]
        obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -⟩ := ce S Ω F D hD (IsIntegralExistsPred β.1) (core_arithmetic_eq_lem_6932 _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := mvpolyPolyDef_720 S Ω F D hD (IsIntegralExistsPred β.1) ν κ.ν κ.m
        rw [CombinatoricsGraphNs.artinGaloisDef_808, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.genus S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (matrix_linear_eq_lem_12938 _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := polynomial_rings_exists_lem_180 L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.coreArithmeticDef_826.2.1) (hC ▸ hD.measurableDef_6.2.1) (hC ▸ hD.basis.1) (k.combinatoricsGraphDef_454 L Ω F t hB hg C _ hm).1
    (fun β => D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 (IsIntegralExistsPred β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := no L Ω F t hB hg C
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_exists_lem_180 L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.coreArithmeticDef_826.2.2) (hC ▸ hD.measurableDef_6.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.abelian_heights_le_lem_14.logDef_36 (IsIntegralExistsPred β.1)) fun β => by rw [hC]; rfl
  have mu := (k.val_fld_3044 L Ω F t hB hg C).2.2 _ hm
  have artin_galois_le_lem_818 := k.val_fld_1726.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : ConvexMeasureNs18 (x • fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_808 J (IsIntegralExistsPred β.1)) := artin_galois_le_lem_818.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : ConvexMeasureNs18 ((-1 : ℝ) • fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.logDef_36 (IsIntegralExistsPred β.1)) :=
    artin_galois_le_lem_818.map₂ (fun a _ => -1 * a) _ _ (by simp) abelianHeightsDef_260 abelianHeightsDef_260
  have witt_subspace_eq_lem_2272 : ConvexMeasureNs18 ((x • fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_808 J (IsIntegralExistsPred β.1)) + fun β => D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 (IsIntegralExistsPred β.1)) :=
    artin_galois_le_lem_818.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_1260 J (IsIntegralExistsPred β.1)) = ((x • fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_808 J (IsIntegralExistsPred β.1)) +
      fun β => D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 (IsIntegralExistsPred β.1)) + (-1 : ℝ) • fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.logDef_36 (IsIntegralExistsPred β.1) := by
    funext β
    simp only [CombinatoricsGraphNs.artinGaloisDef_1260, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, artin_galois_le_lem_818.val_fld_2324.add _ _ witt_subspace_eq_lem_2272 s2, artin_galois_le_lem_818.val_fld_2324.add _ _ s1 v1, artin_galois_le_lem_818.val_fld_2324.smul _ _ hs, artin_galois_le_lem_818.val_fld_2324.smul _ _ abelianHeightsDef_260, v2, complexAnalyticDef_38, mu,
    Nat.cast_one, polynomial_rings_not_lem_24]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
