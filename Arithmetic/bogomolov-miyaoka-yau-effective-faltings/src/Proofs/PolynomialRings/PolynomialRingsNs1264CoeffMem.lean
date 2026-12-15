import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs2106ProdEq272

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1264
open PolynomialRingsNs50

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : CoreArithmeticNs2430 O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem coeff_mem_of_val_lem (cells : ConvexMeasureNs20) (matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106) (hg : 0 < g) (hD : D.CoreArithmeticModelNs)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoreArithmeticEchelonNs2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, val_fld_2938, hG⟩ := matrix_linear_dvd_of_ideal_prime_lem L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have val_fld_4704 : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have val_fld_5022 : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [val_fld_4704, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have h_step_hyp_26672 : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := val_fld_5022 c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, val_fld_4704]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have h_mem_hyp_2236 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, h_mem_hyp_2236⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, h_mem_hyp_2236⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := h_step_hyp_26672 ⟨c, h_mem_hyp_2236⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (val_fld_2938 h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set h_step_hyp_62838 : A := ⟨y₀.map O.subtype, mvpoly_poly_coeff_eq_lem_106 y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * h_step_hyp_62838 := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, val_fld_4704, HahnSeries.C_mul_eq_smul]
    have abs_sum_le_lem_246 : V.valuation (ι h_step_hyp_62838) = 1 := by
      have core_arithmetic_prop_lem_2620 : ι h_step_hyp_62838 ∈ V := (hG h_step_hyp_62838).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG h_step_hyp_62838).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr core_arithmetic_prop_lem_2620) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (val_fld_2938 h).mpr hlt)
    rw [hsplit, map_mul, map_mul, abs_sum_le_lem_246, mul_one]
    by_contra hlt
    push Not at hlt
    have h_mem_hyp_1278 : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := h_step_hyp_26672 ⟨a, h_mem_hyp_1278⟩
    have hz : red h = 0 := (val_fld_2938 h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, h_mem_hyp_1278⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, h_mem_hyp_1278⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have h_step_hyp_40776 : (⟨a, h_mem_hyp_1278⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, h_step_hyp_40776, by rw [mul_comm]; exact h_step_hyp_40776⟩, rfl⟩
  let h_step_hyp_48240 : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have h_mem_hyp_1628 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((h_step_hyp_48240 j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [h_step_hyp_48240]
    split_ifs
    rfl
  have IsSumExistsPred28 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (h_step_hyp_48240 j)) := fun j hj =>
    hM (h_step_hyp_48240 j) (-(j : ℤ)) (by rw [h_mem_hyp_1628 j hj]; exact (hY j hj).2.1)
  have zmodDef_48 : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (h_step_hyp_48240 (j + 1))) ^ j = V.valuation (ι (h_step_hyp_48240 j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨h_ne_hyp_46, h_step_hyp_15650⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_ne_hyp_46, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, h_step_hyp_47216⟩ := hF j ⟨h_ne_hyp_46, h_step_hyp_15650⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have h_ne_zero_hyp_1368 : MvPolynomial.aeval ![h_step_hyp_48240 j, h_step_hyp_48240 (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![h_step_hyp_48240 j, h_step_hyp_48240 (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have h_eq_hyp_9734 : (fun i => ((![h_step_hyp_48240 j, h_step_hyp_48240 (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact h_mem_hyp_1628 j hj0
        · exact h_mem_hyp_1628 (j + 1) hj1
      rw [h_eq_hyp_9734]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (h_step_hyp_48240 j), ι (h_step_hyp_48240 (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![h_step_hyp_48240 j, h_step_hyp_48240 (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, h_ne_zero_hyp_1368, map_zero] at e
      have h_sum_eq_hyp_30 : (⇑ι ∘ ![h_step_hyp_48240 j, h_step_hyp_48240 (j + 1)]) = ![ι (h_step_hyp_48240 j), ι (h_step_hyp_48240 (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [h_sum_eq_hyp_30] at e
      exact e.symm
    refine PolynomialRingsNs2106.polynomial_rings_eq_of_mvpoly_poly_lem_112 V.valuation (by omega) (by omega) (ι (h_step_hyp_48240 j)) (ι (h_step_hyp_48240 (j + 1)))
      (IsSumExistsPred28 j hj0) (IsSumExistsPred28 (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (h_step_hyp_47216 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  have matrix_linear_le_lem_796 : ∀ t ≤ 2 * g + 1, V.valuation (ι (h_step_hyp_48240 (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (h_step_hyp_48240 (2 * g))).1.mpr ?_)) (IsSumExistsPred28 _ hj)
      intro n; rw [h_mem_hyp_1628 _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := zmodDef_48 (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (h_step_hyp_48240 (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨h_ne_hyp_46, h_step_hyp_15650⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have core_arithmetic_eq_lem_15176 := matrix_linear_le_lem_796 (j - 2 * g) (by omega)
  rw [← e] at core_arithmetic_eq_lem_15176
  have core_arithmetic_prop_lem_2620 : ι (h_step_hyp_48240 j) ∈ V := (V.valuation_le_one_iff _).mp core_arithmetic_eq_lem_15176.le
  have := (hG (h_step_hyp_48240 j)).1.mp core_arithmetic_prop_lem_2620 n
  rwa [h_mem_hyp_1628 j ⟨h_ne_hyp_46, h_step_hyp_15650⟩] at this

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1264
