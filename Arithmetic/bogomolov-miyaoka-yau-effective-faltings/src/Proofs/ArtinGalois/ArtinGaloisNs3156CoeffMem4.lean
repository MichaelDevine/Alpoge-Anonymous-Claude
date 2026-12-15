import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs2106ProdEq272
import Proofs.PolynomialRings.PolynomialRingsNs1264CoeffMem
import Proofs.ArtinGalois.ArtinGaloisNs1230MvpolyPolyExists
import Proofs.CoreArithmetic.CoreArithmeticNs2838PolyNatDeg
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs322CoreArithmeticIff
import Proofs.ArtinGalois.ArtinGaloisNs510ArtinGaloisMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs1496ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1952MatrixLinearEq

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.ArtinGaloisNs3156
open PolynomialRingsNs50

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : CoreArithmeticNs2430 O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

set_option maxHeartbeats 800000 in
theorem coeff_mem_of_val_lem_4 (cells : ConvexMeasureNs20) (val_fld_3586 : PolyDerivCoeffStruct) (matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.CoreArithmeticModelNs)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoreArithmeticEchelonNs2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ n, (Y (2 * g)).coeff n ∈ O := by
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
  by_contra hnot
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h_mem_hyp_1948 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hLK : ∀ c : L, algebraMap L (FractionRing A) c = ι (algebraMap L A c) := fun c =>
    IsScalarTower.algebraMap_apply L A (FractionRing A) c
  have h_val_lt_hyp_38 : 1 < V.valuation (ι (h_step_hyp_48240 (2 * g))) := by
    by_contra hle
    push Not at hle
    refine hnot fun n => ?_
    have := (hG _).1.mp ((V.valuation_le_one_iff _).mp hle) n
    rwa [h_mem_hyp_1628 _ h2g] at this
  have h_finrank_hyp_56 : V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ^ (2 * g) = V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) :=
    zmodDef_48 (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨G, h_le_hyp_6126, h_sum_hyp_188⟩ : ∃ G : MvPolynomial (Fin 2) L, (∀ m ∈ G.support,
      m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
        V.valuation (algebraMap L (FractionRing A) (G.coeff m)) < 1) ∧
      ι (h_step_hyp_48240 (2 * g + 1)) ^ (2 * g) - ι (h_step_hyp_48240 (2 * g)) ^ (2 * g + 1) +
        MvPolynomial.eval ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) = 0 := by
    obtain ⟨⟨hrel, hwt⟩, -, h_step_hyp_47216⟩ := hF (2 * g) ⟨le_rfl, by omega⟩
    refine ⟨F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1), fun m hm => ?_, ?_⟩
    · have hw := hwt m hm
      have h1 : m ≠ Finsupp.single 1 (2 * g) := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (2 * g + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : (F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1)).coeff m =
          (F (2 * g)).coeff m := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), sub_zero, add_zero]
      rw [hc, hLK]
      exact hK1 _ (h_step_hyp_47216 m h1 h2)
    · have h_ne_zero_hyp_1368 : MvPolynomial.aeval ![h_step_hyp_48240 (2 * g), h_step_hyp_48240 (2 * g + 1)] (F (2 * g)) = 0 := by
        apply Subtype.ext
        have e := MvPolynomial.comp_aeval_apply ![h_step_hyp_48240 (2 * g), h_step_hyp_48240 (2 * g + 1)] A.val (F (2 * g))
        rw [Subalgebra.coe_val] at e
        rw [e, ZeroMemClass.coe_zero]
        have h_eq_hyp_9734 : (fun i => ((![h_step_hyp_48240 (2 * g), h_step_hyp_48240 (2 * g + 1)] i : A) : L⸨X⸩)) = ![Y (2 * g), Y (2 * g + 1)] := by
          funext i
          fin_cases i
          · exact h_mem_hyp_1628 _ h2g
          · exact h_mem_hyp_1628 _ h_mem_hyp_1948
        rw [h_eq_hyp_9734]
        exact hrel
      have hK0 : MvPolynomial.eval₂ (algebraMap L (FractionRing A)) ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))]
          (F (2 * g)) = 0 := by
        have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![h_step_hyp_48240 (2 * g), h_step_hyp_48240 (2 * g + 1)] (F (2 * g))
        rw [← MvPolynomial.aeval_def, h_ne_zero_hyp_1368, map_zero] at e
        have h_sum_eq_hyp_30 : (⇑ι ∘ ![h_step_hyp_48240 (2 * g), h_step_hyp_48240 (2 * g + 1)]) = ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))] := by
          funext i
          fin_cases i <;> rfl
        rw [h_sum_eq_hyp_30, ← IsScalarTower.algebraMap_eq] at e
        exact e.symm
      rw [MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  obtain ⟨w, hw0, hwv, hwz⟩ : ∃ w : L, w ≠ 0 ∧
      V.valuation (algebraMap L (FractionRing A) w) = V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ∧
      V.valuation (ι (h_step_hyp_48240 (2 * g + 1)) / algebraMap L (FractionRing A) w - 1) < 1 := by
    have coeff_ne_zero_of_val_lem : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), h_step_hyp_48240 j ≠ 0 := fun j hj h => by
      have e := (hY j hj).2.1
      rw [← h_mem_hyp_1628 j hj, h] at e
      simp at e
    have hv1 : ∀ u : V, red u ≠ 0 → V.valuation (u : FractionRing A) = 1 := fun u hu =>
      le_antisymm ((V.valuation_le_one_iff _).mpr u.2) (not_lt.mp fun hlt => hu ((val_fld_2938 u).mpr hlt))
    have hsplit : ∀ (s : A) (a : L) (W : O⸨X⸩) (hW : W ∈ D.ring), (s : L⸨X⸩) = a • W.map O.subtype →
        s = algebraMap L A a * ⟨_, mvpoly_poly_coeff_eq_lem_106 W hW⟩ := fun s a W hW h => Subtype.ext (by
      change (s : L⸨X⸩) = algebraMap L L⸨X⸩ a * W.map O.subtype
      rw [h, val_fld_4704, HahnSeries.C_mul_eq_smul])
    obtain ⟨a, Y₀, h_mem_hyp_3916, h_step_hyp_42956, hya⟩ := (hG _).2.2 (coeff_ne_zero_of_val_lem _ h2g)
    obtain ⟨b, Z₀, h_le_hyp_14048, h_step_hyp_25022, hzb⟩ := (hG _).2.2 (coeff_ne_zero_of_val_lem _ h_mem_hyp_1948)
    obtain ⟨artinGaloisDef_864, hyh, hyr⟩ := (hG ⟨_, mvpoly_poly_coeff_eq_lem_106 _ h_mem_hyp_3916⟩).2.1 Y₀ h_mem_hyp_3916 rfl
    obtain ⟨artinGaloisDef_98, h_step_hyp_22656, hzr⟩ := (hG ⟨_, mvpoly_poly_coeff_eq_lem_106 _ h_le_hyp_14048⟩).2.1 Z₀ h_le_hyp_14048 rfl
    have h_val_hyp_140 : V.valuation (artinGaloisDef_864 : FractionRing A) = 1 := hv1 artinGaloisDef_864 (by rw [hyr]; exact h_step_hyp_42956)
    have h_val_hyp_148 : V.valuation (artinGaloisDef_98 : FractionRing A) = 1 := hv1 artinGaloisDef_98 (by rw [hzr]; exact h_step_hyp_25022)
    have core_arithmetic_eq_lem_9086 : ι (h_step_hyp_48240 (2 * g)) = algebraMap L (FractionRing A) a * artinGaloisDef_864 := by
      rw [hsplit _ a Y₀ h_mem_hyp_3916 hya, map_mul, hLK, hyh]
    have hzs : ι (h_step_hyp_48240 (2 * g + 1)) = algebraMap L (FractionRing A) b * artinGaloisDef_98 := by
      rw [hsplit _ b Z₀ h_le_hyp_14048 hzb, map_mul, hLK, h_step_hyp_22656]
    have hva : V.valuation (ι (h_step_hyp_48240 (2 * g))) = V.valuation (algebraMap L (FractionRing A) a) := by
      rw [core_arithmetic_eq_lem_9086, map_mul, h_val_hyp_140, mul_one]
    have hvb : V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) = V.valuation (algebraMap L (FractionRing A) b) := by
      rw [hzs, map_mul, h_val_hyp_148, mul_one]
    have h_val_lt_hyp_12 : 1 < V.valuation (algebraMap L (FractionRing A) a) := hva ▸ h_val_lt_hyp_38
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h_val_lt_hyp_12
    have h_lt_hyp_1372 : V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h_val_lt_hyp_38))
    have hE : V.valuation (MvPolynomial.eval ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A)))) < V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) := by
      rw [MvPolynomial.eval_eq']
      refine Valuation.map_sum_lt _ h_lt_hyp_1372 fun m hm => ?_
      have hm' : m ∈ G.support := MvPolynomial.support_map_subset _ G hm
      obtain ⟨hw, hc⟩ := h_le_hyp_6126 m hm'
      rw [Fin.prod_univ_two, MvPolynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
      have hle : V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ m 0 * V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ^ m 1 ≤
          V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by omega : 2 * g ≠ 0)).mp ?_
        calc (V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ m 0 * V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ^ m 1) ^ (2 * g)
            = V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (m 0 * (2 * g)) *
                (V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ^ (2 * g)) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1)]
          _ = V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
              rw [h_finrank_hyp_56, ← pow_mul, ← pow_add, mul_comm (2 * g + 1)]
          _ ≤ V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g * (2 * g + 1)) := pow_le_pow_right' h_val_lt_hyp_38.le hw.le
          _ = (V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1)) ^ (2 * g) := by
              rw [← pow_mul, Nat.mul_comm (2 * g + 1) (2 * g)]
      calc V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            (V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ m 0 * V.valuation (ι (h_step_hyp_48240 (2 * g + 1))) ^ m 1)
          ≤ V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) := by gcongr
        _ < 1 * V.valuation (ι (h_step_hyp_48240 (2 * g))) ^ (2 * g + 1) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_lt_hyp_1372)
        _ = _ := one_mul _
    set α := algebraMap L (FractionRing A) a with hα
    set β := algebraMap L (FractionRing A) b with hβ
    have hα0 : α ≠ 0 := by rw [hα]; exact (map_ne_zero _).mpr ha0
    set c : L := b ^ (2 * g) / a ^ (2 * g + 1) with h_step_hyp_53444
    have hγ : algebraMap L (FractionRing A) c = β ^ (2 * g) / α ^ (2 * g + 1) := by
      rw [h_step_hyp_53444, map_div₀, map_pow, map_pow]
    have h_step_hyp_61188 : V.valuation (algebraMap L (FractionRing A) c) = 1 := by
      rw [hγ, map_div₀, map_pow, map_pow, ← hvb, ← hva, h_finrank_hyp_56, div_self h_lt_hyp_1372]
    have h_mem_hyp_2236 : c ∈ O := hK2 c (by rw [← hLK]; exact (V.valuation_le_one_iff _).mp h_step_hyp_61188.le)
    obtain ⟨h_step_hyp_26718, h_step_hyp_9850, h_step_hyp_40360⟩ := h_step_hyp_26672 ⟨c, h_mem_hyp_2236⟩
    have hres : residue O ⟨c, h_mem_hyp_2236⟩ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_step_hyp_40360
      have := (val_fld_2938 h_step_hyp_26718).mp h_step_hyp_40360
      rw [h_step_hyp_9850, ← hLK, h_step_hyp_61188] at this
      exact lt_irrefl _ this
    set ε := MvPolynomial.eval ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A))) / α ^ (2 * g + 1) with h_step_hyp_16728
    have h_val_lt_hyp_4 : V.valuation ε < 1 := by
      rw [h_step_hyp_16728, map_div₀, map_pow, ← hva]
      exact (div_lt_one₀ (zero_lt_iff.mpr h_lt_hyp_1372)).mpr hE
    have h_mem_hyp_426 : ε ∈ V := (V.valuation_le_one_iff _).mp h_val_lt_hyp_4.le
    have h_step_hyp_32274 : (h_step_hyp_26718 : FractionRing A) * (artinGaloisDef_98 : FractionRing A) ^ (2 * g) - (artinGaloisDef_864 : FractionRing A) ^ (2 * g + 1) + ε = 0 := by
      rw [h_step_hyp_9850, ← hLK, hγ, h_step_hyp_16728]
      have h : (β * artinGaloisDef_98) ^ (2 * g) - (α * artinGaloisDef_864) ^ (2 * g + 1) + MvPolynomial.eval ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))]
          (G.map (algebraMap L (FractionRing A))) = 0 := by
        rw [hα, hβ, ← core_arithmetic_eq_lem_9086, ← hzs]; exact h_sum_hyp_188
      have e : β ^ (2 * g) / α ^ (2 * g + 1) * (artinGaloisDef_98 : FractionRing A) ^ (2 * g) - (artinGaloisDef_864 : FractionRing A) ^ (2 * g + 1) +
          MvPolynomial.eval ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) /
            α ^ (2 * g + 1) = ((β * artinGaloisDef_98) ^ (2 * g) - (α * artinGaloisDef_864) ^ (2 * g + 1) + MvPolynomial.eval
              ![ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))] (G.map (algebraMap L (FractionRing A)))) / α ^ (2 * g + 1) := by
        field_simp
        ring
      rw [e, h, zero_div]
    obtain ⟨h_step_hyp_30330, h_step_hyp_5182⟩ : ∃ e : V, (e : FractionRing A) = ε := ⟨⟨ε, h_mem_hyp_426⟩, rfl⟩
    have h_step_hyp_17146 : h_step_hyp_26718 * artinGaloisDef_98 ^ (2 * g) - artinGaloisDef_864 ^ (2 * g + 1) + h_step_hyp_30330 = 0 := by
      apply Subtype.ext
      rw [← h_step_hyp_5182] at h_step_hyp_32274
      exact h_step_hyp_32274
    have h_step_hyp_43322 : red h_step_hyp_30330 = 0 := (val_fld_2938 _).mpr (by rw [h_step_hyp_5182]; exact h_val_lt_hyp_4)
    have heqR := congrArg red h_step_hyp_17146
    rw [red.map_add, red.map_sub, red.map_mul, red.map_pow, red.map_pow, h_step_hyp_43322, h_step_hyp_40360, hyr, hzr, add_zero,
      red.map_zero, sub_eq_zero] at heqR
    have h_eq_hyp_8186 : (D.map (residue O)).CoreArithmeticModelNs :=
      ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).1
    have hB : ∀ x ∈ (D.map (residue O)).ring, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0 := by
      intro x hx hx0
      rw [((cells.core_arithmetic_eq_lem_24118.val_fld_5560 _ g _ h_eq_hyp_8186).1 x).mp hx]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [hx0 _ (by omega), zero_smul]
    have h_step_hyp_9060 : ∀ W ∈ D.ring, W.map (residue O) ∈ (D.map (residue O)).ring := fun W hW =>
      ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W hW
    have h_step_hyp_14434 : -((2 * g : ℕ) : ℤ) < (Y₀.map (residue O)).order := by
      by_contra hle
      push Not at hle
      apply (HahnSeries.coeff_order_eq_zero.not.mpr h_step_hyp_42956)
      have h_step_hyp_40776 : ∀ n : ℤ, a * (Y₀.coeff n : L) = (Y (2 * g)).coeff n := fun n => by
        have := congrArg (fun s : L⸨X⸩ => s.coeff n) hya
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul] at this
        rw [← h_mem_hyp_1628 _ h2g]; exact this.symm
      set n := (Y₀.map (residue O)).order
      rw [HahnSeries.map_coeff]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := (hY _ h2g).2.2 n (by exact_mod_cast hlt)
        rw [← h_step_hyp_40776 n, mul_eq_zero] at h0
        have : Y₀.coeff n = 0 := Subtype.ext (h0.resolve_left ha0)
        rw [this, map_zero]
      · have h1 := (hY _ h2g).2.1
        rw [← heq] at h1
        rw [← h_step_hyp_40776] at h1
        have h_step_hyp_32994 : (Y₀.coeff n : L) = a⁻¹ := by
          field_simp
          rw [mul_comm]; exact h1
        obtain ⟨hn, h_eq_hyp_2362, hnr⟩ := h_step_hyp_26672 (Y₀.coeff n)
        have h_lt_hyp_516 : V.valuation (hn : FractionRing A) < 1 := by
          rw [h_eq_hyp_2362, ← hLK, h_step_hyp_32994, map_inv₀, map_inv₀]
          exact inv_lt_one_of_one_lt₀ h_val_lt_hyp_12
        have := (val_fld_2938 hn).mpr h_lt_hyp_516
        rw [hnr] at this
        have := congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) this
        simpa using this
    obtain ⟨t, matrix_linear_exists_lem_1318, h_eq_hyp_2662⟩ := CoreArithmeticNs1496.core_arithmetic_ne_zero_of_coeff_lem_2 hg _ hB _ _ (h_step_hyp_9060 Y₀ h_mem_hyp_3916) (h_step_hyp_9060 Z₀ h_le_hyp_14048)
      h_step_hyp_42956 h_step_hyp_25022 h_step_hyp_14434 _ hres heqR.symm
    obtain ⟨t', ht'⟩ := IsLocalRing.residue_surjective t
    obtain ⟨h_step_hyp_55562, h_step_hyp_39522, h_step_hyp_45300⟩ := h_step_hyp_26672 t'
    have hτ1 : V.valuation (h_step_hyp_55562 : FractionRing A) = 1 := hv1 h_step_hyp_55562 (by
      rw [h_step_hyp_45300, ht']; exact fun h => matrix_linear_exists_lem_1318 (by simpa using congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) h))
    have h_le_hyp_8702 : (h_step_hyp_55562 : FractionRing A) ≠ 0 := fun h => by rw [h, map_zero] at hτ1; exact zero_ne_one hτ1
    have h_ne_zero_hyp_1696 : β ≠ 0 := fun h => by
      have := lt_of_lt_of_le zero_lt_one (IsSumExistsPred28 _ h_mem_hyp_1948)
      rw [hvb, h, map_zero] at this
      exact lt_irrefl _ this
    refine ⟨b * t', ?_, ?_, ?_⟩
    · have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => h_ne_zero_hyp_1696 (by rw [hβ, h, map_zero])
      have h_ne_zero_hyp_1562 : (t' : L) ≠ 0 := fun h => h_le_hyp_8702 (by rw [h_step_hyp_39522, ← hLK, h, map_zero])
      exact mul_ne_zero polynomial_rings_eq_lem_496 h_ne_zero_hyp_1562
    · rw [map_mul, map_mul, ← hβ, ← hvb, hLK t', ← h_step_hyp_39522, hτ1, mul_one]
    · have h_step_hyp_41710 : ι (h_step_hyp_48240 (2 * g + 1)) / algebraMap L (FractionRing A) (b * t') - 1 =
          ((artinGaloisDef_98 : FractionRing A) - h_step_hyp_55562) / h_step_hyp_55562 := by
        rw [hzs, map_mul, hLK t', ← h_step_hyp_39522, ← hβ]
        field_simp
      rw [h_step_hyp_41710, map_div₀, hτ1, div_one]
      have hd : red (artinGaloisDef_98 - h_step_hyp_55562) = 0 := by
        rw [red.map_sub, hzr, h_step_hyp_45300, h_eq_hyp_2662, ht', sub_self]
      have := (val_fld_2938 _).mp hd
      exact this
  have h_val_hyp_278 : V.valuation ((2 * g : ℕ) : FractionRing A) = 1 := by
    have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    have hu : IsUnit ((2 * g : ℕ) : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
    obtain ⟨u, hu'⟩ := hu
    have h_submodule_mem_hyp_26 : ∀ c : O, algebraMap L (FractionRing A) c ∈ V := fun c =>
      hLK c ▸ (hG _).1.mpr fun n => by
        change (algebraMap L L⸨X⸩ c).coeff n ∈ O
        rw [val_fld_4704, HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact c.2
        · exact O.zero_mem
    have e1 : ((2 * g : ℕ) : FractionRing A) = algebraMap L (FractionRing A) ((u : O) : L) := by
      rw [hu', SubringClass.coe_natCast, map_natCast]
    have h1 := (V.valuation_le_one_iff _).mpr (h_submodule_mem_hyp_26 u)
    have h2 := (V.valuation_le_one_iff _).mpr (h_submodule_mem_hyp_26 (u⁻¹ : Oˣ))
    have mvpoly_poly_tot_deg_le_lem_206 : V.valuation (algebraMap L (FractionRing A) ((u : O) : L)) *
        V.valuation (algebraMap L (FractionRing A) (((u⁻¹ : Oˣ) : O) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((u : O) : L) * (((u⁻¹ : Oˣ) : O) : L) = 1 := by
        rw [← MulMemClass.coe_mul]; simp
      simp [this]
    rw [e1]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [mvpoly_poly_tot_deg_le_lem_206] at this
      exact lt_irrefl _ this)
  have htop : IntermediateField.adjoin L {ι (h_step_hyp_48240 (2 * g)), ι (h_step_hyp_48240 (2 * g + 1))} = ⊤ :=
    ArtinGaloisNs1952.artin_galois_eq_lem_5068 cells hg (D.map O.subtype)
      ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ O.subtype).1 (h_step_hyp_48240 (2 * g)) (h_step_hyp_48240 (2 * g + 1))
      (by rw [h_mem_hyp_1628 _ h2g]; exact (hY _ h2g).2) (by rw [h_mem_hyp_1628 _ h_mem_hyp_1948]; exact (hY _ h_mem_hyp_1948).2)
  have h_eq_hyp_3334 := ArtinGaloisNs510.artin_galois_prop_of_mvpoly_poly_lem_246 val_fld_3586 V hg _ _ w hw0 G h_le_hyp_6126 h_sum_hyp_188
    (IsSumExistsPred28 _ h2g) (by rw [hwv, h_finrank_hyp_56]) hwz h_val_hyp_278 htop
  obtain ⟨z₀, hyz, h_mem_hyp_2268, h_step_hyp_34020⟩ : ∃ z₀ : V, ι (h_step_hyp_48240 (2 * g)) ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} ∧
      red z₀ ∈ (D.map (residue O)).ring ∧ (red z₀).order < 0 := by
    set c₀ := (Y (2 * g)).coeff 0
    set x : A := h_step_hyp_48240 (2 * g) - algebraMap L A c₀ with h_step_hyp_6264
    have hxval : (x : L⸨X⸩) = Y (2 * g) - HahnSeries.C c₀ := by
      rw [h_step_hyp_6264, Subalgebra.coe_sub, h_mem_hyp_1628 _ h2g]
      rw [← val_fld_4704]; rfl
    have hx0 : x ≠ 0 := by
      intro hx
      have e := congrArg (fun s : A => (s : L⸨X⸩).coeff (-((2 * g : ℕ) : ℤ))) hx
      simp only [hxval, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single] at e
      rw [(hY _ h2g).2.1, if_neg (by omega)] at e
      simp at e
    obtain ⟨a₁, W₀, h_step_hyp_49882, hWr, hxa⟩ := (hG x).2.2 hx0
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, mvpoly_poly_coeff_eq_lem_106 _ h_step_hyp_49882⟩).2.1 W₀ h_step_hyp_49882 rfl
    refine ⟨h, ?_, ?_, ?_⟩
    · have hsplit : h_step_hyp_48240 (2 * g) = algebraMap L A a₁ * ⟨_, mvpoly_poly_coeff_eq_lem_106 _ h_step_hyp_49882⟩ + algebraMap L A c₀ := by
        rw [← sub_eq_iff_eq_add, ← h_step_hyp_6264]
        apply Subtype.ext
        change (x : L⸨X⸩) = algebraMap L L⸨X⸩ a₁ * W₀.map O.subtype
        rw [hxa, val_fld_4704, HahnSeries.C_mul_eq_smul]
      rw [hsplit, map_add, map_mul, ← hLK, ← hLK, ← hh]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self L _)) (IntermediateField.algebraMap_mem _ _)
    · rw [hr]
      exact ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_step_hyp_49882
    · rw [hr]
      have h_eq_hyp_8186 : (D.map (residue O)).CoreArithmeticModelNs :=
        ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).1
      have h_step_hyp_34204 : W₀.map (residue O) ∈ (D.map (residue O)).ring :=
        ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_step_hyp_49882
      have matrix_linear_eq_lem_5150 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 _ g _ h_eq_hyp_8186).1 _).mp h_step_hyp_34204
      have hc0 : (W₀.map (residue O)).coeff 0 = 0 := by
        have e : (x : L⸨X⸩).coeff 0 = 0 := by
          rw [hxval, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact sub_self _
        rw [hxa] at e
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          exact hx0 (Subtype.ext (by rw [hxa, zero_smul]; rfl))
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul, mul_eq_zero, ha₁, false_or] at e
        simp only [HahnSeries.map_coeff]
        have : W₀.coeff 0 = 0 := Subtype.ext e
        rw [this, map_zero]
      by_contra h_step_hyp_22914
      push Not at h_step_hyp_22914
      apply hWr
      rw [matrix_linear_eq_lem_5150]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, neg_zero, hc0, zero_smul]
      · have : (W₀.map (residue O)).coeff (-(l : ℤ)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) h_step_hyp_22914)
        rw [this, zero_smul]
  have hO : ∀ c : L, algebraMap L (FractionRing A) c ∈ V ↔ c ∈ O := by
    intro c
    rw [hLK]
    refine ⟨hK2 c, fun hc => (hG _).1.mpr fun n => ?_⟩
    change (algebraMap L L⸨X⸩ c).coeff n ∈ O
    rw [val_fld_4704, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs
    · exact hc
    · exact O.zero_mem
  have hρ : ∀ c : O, ∃ h : V, (h : FractionRing A) = algebraMap L (FractionRing A) c ∧
      red h = HahnSeries.C (residue O c) := by
    intro c
    obtain ⟨h, hh, hr⟩ := h_step_hyp_26672 c
    exact ⟨h, by rw [hh, hLK], hr⟩
  have h_eq_hyp_4880 := ArtinGaloisNs1230.mvpoly_poly_exists_lem_32 O V red (residue O) val_fld_2938 hO hρ z₀ h_step_hyp_34020
  have h_step_hyp_20038 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∃ P Q : Polynomial (ResidueField O), Q ≠ 0 ∧
      (D.map (residue O)).f j * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
    intro j _
    have hmem : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, mvpoly_poly_coeff_eq_lem_106 _ hmem⟩).2.1 (D.f j) hmem rfl
    obtain ⟨q, hq, hqv⟩ := h_eq_hyp_3334 h h.2
    have hqV : q ∈ V := by
      have hd : (h : FractionRing A) - q ∈ V := (V.valuation_le_one_iff _).mp hqv.le
      have := V.sub_mem h.2 hd
      rwa [sub_sub_cancel] at this
    have hq' : q ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} :=
      (IntermediateField.adjoin_simple_le_iff.mpr hyz) hq
    obtain ⟨P, Q, hQ, hPQ⟩ := h_eq_hyp_4880 q hq' hqV
    refine ⟨P, Q, hQ, ?_⟩
    have hdiff : red (h - ⟨q, hqV⟩) = 0 := by
      rw [val_fld_2938]
      exact hqv
    have e := red.map_sub h ⟨q, hqV⟩
    rw [hdiff] at e
    have h_step_hyp_24192 : red h = red ⟨q, hqV⟩ := sub_eq_zero.mp e.symm
    rw [← hPQ, ← h_step_hyp_24192, hr]
    rfl
  obtain ⟨PolynomialRingsNs244, CoreArithmeticNs1878, h_step_hyp_9322, h1⟩ := h_step_hyp_20038 (2 * g) h2g
  obtain ⟨BinaryPolynomial, IsValProdExistsPred, h_le_hyp_5894, h2⟩ := h_step_hyp_20038 (2 * g + 1) h_mem_hyp_1948
  have h_eq_hyp_8186 : (D.map (residue O)).CoreArithmeticModelNs :=
    ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)).1
  have h_step_hyp_18768 := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 _ g _ h_eq_hyp_8186).2.1
  have hm1 := CombinatoricsGraphNs322.core_arithmetic_iff_lem_610.mp (h_step_hyp_18768 (2 * g) le_rfl)
  have matrix_linear_eq_zero_lem_508 := CombinatoricsGraphNs322.core_arithmetic_iff_lem_610.mp (h_step_hyp_18768 (2 * g + 1) (by omega))
  have h_step_hyp_30238 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5536 (ResidueField O) g (D.map (residue O)).ring).2
    (D.map (residue O)) h_eq_hyp_8186 rfl).2.1
  exact CoreArithmeticNs2838.core_arithmetic_not_of_poly_ncard_lem hg _ h_step_hyp_30238 (red z₀) h_mem_hyp_2268 h_step_hyp_34020 _ _ hm1.1 matrix_linear_eq_zero_lem_508.1 hm1.2.1 matrix_linear_eq_zero_lem_508.2.1
    ⟨PolynomialRingsNs244, CoreArithmeticNs1878, h_step_hyp_9322, h1⟩ ⟨BinaryPolynomial, IsValProdExistsPred, h_le_hyp_5894, h2⟩

theorem coeff_mem_of_val_lem_8 (cells : ConvexMeasureNs20) (val_fld_3586 : PolyDerivCoeffStruct) (matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.CoreArithmeticModelNs)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoreArithmeticEchelonNs2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O :=
  PolynomialRingsNs1264.coeff_mem_of_val_lem O D Y F cells matrix_linear_dvd_of_ideal_prime_lem hg hD hY hF
    (coeff_mem_of_val_lem_4 O D Y F cells val_fld_3586 matrix_linear_dvd_of_ideal_prime_lem hg hs hD hY hF)

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.ArtinGaloisNs3156
