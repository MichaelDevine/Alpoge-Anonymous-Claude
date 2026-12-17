import Proofs.General.AuxLemmas747
import Proofs.Valuation.ValuationMvpolyCoeffEq

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.MvpolyLaurentNs8
open AuxNs204

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : AuxStruct209 O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem coeff_mem_of_finsupp_lem (cells : AuxNs66) (aux_sym_3533 : AuxNs417) (hg : 0 < g) (hD : D.AuxNs91)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ AuxNs2916 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      auxDef_10224 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, aux_sym_4939, hG⟩ := aux_sym_3533 L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have aux_sym_5060 : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.aux_sym_10313.aux_sym_9134 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have aux_sym_7773 : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have aux_sym_8237 : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [aux_sym_7773, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have h_step_23599 : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := aux_sym_8237 c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, aux_sym_7773]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have h_step_29086 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, h_step_29086⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, h_step_29086⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := h_step_23599 ⟨c, h_step_29086⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (aux_sym_4939 h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set h_step_55628 : A := ⟨y₀.map O.subtype, aux_sym_5060 y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * h_step_55628 := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, aux_sym_7773, HahnSeries.C_mul_eq_smul]
    have aux_sym_10642 : V.valuation (ι h_step_55628) = 1 := by
      have aux_sym_7472 : ι h_step_55628 ∈ V := (hG h_step_55628).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG h_step_55628).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr aux_sym_7472) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (aux_sym_4939 h).mpr hlt)
    rw [hsplit, map_mul, map_mul, aux_sym_10642, mul_one]
    by_contra hlt
    push Not at hlt
    have h_step_15612 : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := h_step_23599 ⟨a, h_step_15612⟩
    have hz : red h = 0 := (aux_sym_4939 h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, h_step_15612⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, h_step_15612⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have h_step_36023 : (⟨a, h_step_15612⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, h_step_36023, by rw [mul_comm]; exact h_step_36023⟩, rfl⟩
  let h_step_42673 : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have h_step_20285 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((h_step_42673 j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [h_step_42673]
    split_ifs
    rfl
  have aux_sym_1561 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (h_step_42673 j)) := fun j hj =>
    hM (h_step_42673 j) (-(j : ℤ)) (by rw [h_step_20285 j hj]; exact (hY j hj).2.1)
  have aux_sym_1515 : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (h_step_42673 (j + 1))) ^ j = V.valuation (ι (h_step_42673 j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨h_step_6138, h_step_13812⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_step_6138, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, h_step_41736⟩ := hF j ⟨h_step_6138, h_step_13812⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have h_step_37854 : MvPolynomial.aeval ![h_step_42673 j, h_step_42673 (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![h_step_42673 j, h_step_42673 (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have h_step_55675 : (fun i => ((![h_step_42673 j, h_step_42673 (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact h_step_20285 j hj0
        · exact h_step_20285 (j + 1) hj1
      rw [h_step_55675]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (h_step_42673 j), ι (h_step_42673 (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![h_step_42673 j, h_step_42673 (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, h_step_37854, map_zero] at e
      have h_step_40568 : (⇑ι ∘ ![h_step_42673 j, h_step_42673 (j + 1)]) = ![ι (h_step_42673 j), ι (h_step_42673 (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [h_step_40568] at e
      exact e.symm
    refine ValuationMvpolyNs6.eq_of_valuation_mvpoly_lem V.valuation (by omega) (by omega) (ι (h_step_42673 j)) (ι (h_step_42673 (j + 1)))
      (aux_sym_1561 j hj0) (aux_sym_1561 (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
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
      exact hK1 _ (h_step_41736 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  have aux_sym_3753 : ∀ t ≤ 2 * g + 1, V.valuation (ι (h_step_42673 (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (h_step_42673 (2 * g))).1.mpr ?_)) (aux_sym_1561 _ hj)
      intro n; rw [h_step_20285 _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := aux_sym_1515 (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (h_step_42673 (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨h_step_6138, h_step_13812⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have aux_sym_6589 := aux_sym_3753 (j - 2 * g) (by omega)
  rw [← e] at aux_sym_6589
  have aux_sym_7472 : ι (h_step_42673 j) ∈ V := (V.valuation_le_one_iff _).mp aux_sym_6589.le
  have := (hG (h_step_42673 j)).1.mp aux_sym_7472 n
  rwa [h_step_20285 j ⟨h_step_6138, h_step_13812⟩] at this

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.MvpolyLaurentNs8
