module
public import Proofs.MatrixLinear.CurvesSumLe506
import Proofs.CombinatoricsGraph.CurvesMvpolyPolySupp

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Finset

private lemma artin_galois_le_lem_2894 {a d g e mvpolyPolyNormDef_2 Uc : ℕ} (hΦ : mvpolyPolyNormDef_2 ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    mvpolyPolyNormDef_2 + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have matrix_linear_eq_lem_5150 : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : mvpolyPolyNormDef_2 + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open MatrixLinearNs1678 in
public theorem artin_galois_eq_lem_1136 : IsArtinGaloisEqPred1986 := by
  unfold IsArtinGaloisEqPred1986 IsArtinGaloisEqPred1392 IsArtinGaloisEqPred344
  intro hInv h_step_hyp_4118 h_step_hyp_42724 InfPlacePrimeCardStruct h_step_hyp_14894 h_step_hyp_54214 h_step_hyp_33080 hPow h_step_hyp_58528 h_step_hyp_12044 h_step_hyp_15350 h_step_hyp_58162 h_step_hyp_6656
  intro hPG h_step_hyp_8522 h_step_hyp_30772 h_ne_zero_hyp_1314 h_step_hyp_336 h_mem_hyp_3310 h_mem_hyp_3848 h_le_hyp_5934 h_step_hyp_45194 val_fld_656 G G' h_step_hyp_58680 h_step_hyp_11990 h_step_hyp_9298 h_step_hyp_62800 hFH h_step_hyp_59074 h_step_hyp_41886
  unfold CardStruct24
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j h_step_hyp_45532 hH hq h_step_hyp_54248 hIdx hM
  classical
  have h_step_hyp_49154 : Sized2 𝓑 P₀ y g H := polynomial_rings_prop_lem_1226 h_step_hyp_45532 hH
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  obtain ⟨hlt, -, -, -, -, -⟩ := h_step_hyp_30772 G h_step_hyp_55074
  obtain ⟨MatrixLinearNs1132⟩ := h_ne_zero_hyp_1314 F K h_step_hyp_45532.polynomial_rings_mem_of_has_deriv_deriv_lem 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)
  obtain ⟨sum_eq_lem_1310, h_mem_hyp_3560⟩ := h_step_hyp_336 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty) MatrixLinearNs1132 (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with h_eq_hyp_3386
  set D₁ : ℕ := G (g + D₀) with h_le_hyp_11480
  have h_lt_hyp_2262 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have h_step_hyp_24468 : SchemesCurvesNs554 ⊥ (D₁.factorial ^ 2) (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁) :=
    h_step_hyp_33080 h_mem_hyp_3310 G h_step_hyp_62800 F K 𝓑 P₀ y g D₀ H q MatrixLinearNs1132 sum_eq_lem_1310 h_step_hyp_49154 hq h_step_hyp_54248 h_mem_hyp_3560 h_lt_hyp_2262
  obtain ⟨Γ, h_step_hyp_38304, h_step_hyp_15892, h_step_hyp_51680⟩ := h_step_hyp_59074 F K 𝓑 P₀ y g H q MatrixLinearNs1132 sum_eq_lem_1310 h_step_hyp_49154 hq h_step_hyp_54248 h_mem_hyp_3560
  obtain ⟨e₀, he₀, D, h_step_hyp_35474, h_step_hyp_49742, hφ⟩ :=
    h_step_hyp_42724 InfPlacePrimeCardStruct h_mem_hyp_3310 G h_step_hyp_62800 F K 𝓑 P₀ y g D₀ H q MatrixLinearNs1132 sum_eq_lem_1310 h_step_hyp_49154 hq h_step_hyp_54248 h_mem_hyp_3560 hIdx h_lt_hyp_2262
  set IsDiffOnDiffNormMemPred : MvPolynomial 𝓑.WittSubspaceNs16 F := absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e₀ D) with h_eq_hyp_2402
  set φ : K := MvPolynomial.aeval 𝓑.s IsDiffOnDiffNormMemPred with h_step_hyp_7710
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have h_lt_hyp_780 : 1 ≤ D := h_lt_hyp_2262.trans h_step_hyp_35474
  have h_nat_deg_hyp : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial h_lt_hyp_780 h_step_hyp_49742) 2)
  have h_step_hyp_46282 : IsDiffOnDiffNormMemPred.IsHomogeneous (D ^ 2) := matrix_linear_prop_of_mvpoly_poly_lem_514 sum_eq_lem_1310 ((h_mem_hyp_3310 F K 𝓑 Empty MatrixLinearNs1132).2 e₀ D).1
  have h_mem_hyp_4176 : IsDiffOnDiffNormMemPred ^ p ∈ mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁ := by
    unfold mvpolyPolyDef_1290
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨h_step_hyp_35474, h_step_hyp_49742⟩⟩, rfl⟩
  obtain ⟨h_card_abs_mem_hyp, h_step_hyp_45596, h_step_hyp_18614, h_mem_hyp_42⟩ :=
    h_step_hyp_6656 InfPlacePrimeCardStruct h_mem_hyp_3310 G G' h_step_hyp_58680 h_step_hyp_11990 F K 𝓑 P₀ y g H q MatrixLinearNs1132 sum_eq_lem_1310 h_step_hyp_49154 hq h_step_hyp_54248 h_mem_hyp_3560
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with h_step_hyp_62804
  set idealNormIdealDiscrDef_2 : ℕ := G g'' with h_log_ne_zero_hyp
  set N : ℕ := 2 ^ idealNormIdealDiscrDef_2 * L.factorial ^ idealNormIdealDiscrDef_2 with hN
  have h_step_hyp_22222 : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := h_step_hyp_45532.card_le
  obtain ⟨constantZero, WittSubspaceNs1172, SchemesCurvesNs650, CoreArithmeticNs626, ArtinGaloisNs1758, MatrixLinearNs1630⟩ := sum_le_lem_506 h_step_hyp_30772 h_step_hyp_58680 g k (Fintype.card 𝓑.WittSubspaceNs16) h_step_hyp_22222
  have h_step_hyp_37144 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := CoreArithmeticNs626
  have h_ne_zero_hyp_280 : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (log_height_le_lem_16 _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have h_card_le_hyp_122 : (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold mvpolyPolyDef_1290
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁).card + Fintype.card 𝓑.WittSubspaceNs16 ≤ g'' := by
    rw [h_step_hyp_62804]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [h_step_hyp_62804]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.WittSubspaceNs16 ≤ g'' := by rw [h_step_hyp_62804]; omega
  have h_eq_hyp_6420 : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set h_step_hyp_46114 : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun polynomial_rings_iff_lem_218 => 𝓑.D^[polynomial_rings_iff_lem_218.2] polynomial_rings_iff_lem_218.1 with h_step_hyp_48216
  set cs : Finset F := Finset.univ.image (fun b => value_2 (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image (fun e : ℕ => (e : F)) with hcs
  set SchemesCurvesNs872 : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have h_mem_hyp_1514 : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set LinearRecurrenceNs138 : Finset K := IsDiffOnDiffNormMemPred.support.image fun β => algebraMap F K (IsDiffOnDiffNormMemPred.coeff β) with hCs
  set h_step_hyp_50842 : Finset K := h_step_hyp_46114 ∪ SchemesCurvesNs872 ∪ Finset.univ.image 𝓑.s ∪ LinearRecurrenceNs138 with h_coeff_mem_hyp_10
  set Φ : Fin h_step_hyp_50842.card → K := fun f => (h_step_hyp_50842.equivFin.symm f : K) with hΦ
  have h_step_hyp_23034 : ∀ f, f ∈ h_step_hyp_50842 → ∃ f', Φ f' = f := fun f hf => ⟨h_step_hyp_50842.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have h_mem_hyp_814 : ∀ f', Φ f' ∈ h_step_hyp_50842 := fun f' => (h_step_hyp_50842.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with h_step_hyp_32114
  set PolynomialRingsNs994 : Finset P.L := (Finset.univ ×ˢ h_step_hyp_46114.filter (· ≠ 0)).image fun polynomial_rings_iff_lem_78 => P.x (.inr polynomial_rings_iff_lem_78.1) polynomial_rings_iff_lem_78.2
  set PolynomialRingsNs2000 : Finset P.L := (Finset.univ ×ˢ SchemesCurvesNs872).image fun polynomial_rings_iff_lem_78 => P.x (.inr polynomial_rings_iff_lem_78.1) polynomial_rings_iff_lem_78.2
  set PolynomialRingsNs1746 : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun absDef_184 => absDef_184.1 ≠ absDef_184.2).image
    fun absDef_184 => P.x (.inr absDef_184.1) 𝓑.t - P.x (.inr absDef_184.2) 𝓑.t
  set h_step_hyp_48322 : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with h_det_ne_zero_hyp_64
  set 𝒰 : Finset P.L := PolynomialRingsNs994 ∪ PolynomialRingsNs2000 ∪ PolynomialRingsNs1746 ∪ {h_step_hyp_48322, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun polynomial_rings_iff_lem_218 => 𝓑.D^[polynomial_rings_iff_lem_218.2 + 1] polynomial_rings_iff_lem_218.1 ≠ 0).image
      (fun polynomial_rings_iff_lem_218 => P.x (.inr i) (𝓑.D^[polynomial_rings_iff_lem_218.2] polynomial_rings_iff_lem_218.1)) ∪ SchemesCurvesNs872.image (P.x (.inr i)) with h_step_hyp_60028
  refine ⟨h_step_hyp_50842.card, Φ, Γ, 𝒰, h_card_abs_mem_hyp, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, h_step_hyp_45596, h_step_hyp_18614, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have h_step_hyp_36096 : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := WittSubspaceNs1172
    have h_card_le_hyp_164 : h_step_hyp_46114.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul h_step_hyp_38304 (by rw [hL])
    have h_card_le_hyp_276 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => value_2 (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using h_step_hyp_22222)
      have h2 : ((Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using h_step_hyp_22222)
      omega
    have h_card_le_hyp_202 : SchemesCurvesNs872.card ≤ 2 * g + 1 := Finset.card_image_le.trans h_card_le_hyp_276
    have mvpoly_poly_supp_mem_lem_114 : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using h_step_hyp_22222)
    have h_eq_hyp_788 : LinearRecurrenceNs138.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((card_supp_le_of_mvpoly_poly_lem_48 h_step_hyp_46282).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left h_step_hyp_49742 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) h_step_hyp_22222)
    have h_cont_hyp_42 : h_step_hyp_50842.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [h_coeff_mem_hyp_10]
      have := Finset.card_union_le (h_step_hyp_46114 ∪ SchemesCurvesNs872 ∪ Finset.univ.image 𝓑.s) LinearRecurrenceNs138
      have := Finset.card_union_le (h_step_hyp_46114 ∪ SchemesCurvesNs872) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le h_step_hyp_46114 SchemesCurvesNs872
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : PolynomialRingsNs994.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans h_card_le_hyp_164)
      have e2 : PolynomialRingsNs2000.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM h_card_le_hyp_202
      have matrix_linear_eq_lem_9940 : PolynomialRingsNs1746.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have matrix_linear_eq_lem_662 : ({h_step_hyp_48322, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have matrix_linear_eq_lem_8308 : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (PolynomialRingsNs994 ∪ PolynomialRingsNs2000 ∪ PolynomialRingsNs1746 ∪ {h_step_hyp_48322, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (PolynomialRingsNs994 ∪ PolynomialRingsNs2000 ∪ PolynomialRingsNs1746) {h_step_hyp_48322, 1}
      have := Finset.card_union_le (PolynomialRingsNs994 ∪ PolynomialRingsNs2000) PolynomialRingsNs1746
      have := Finset.card_union_le PolynomialRingsNs994 PolynomialRingsNs2000
      omega
    exact (artin_galois_le_lem_2894 h_cont_hyp_42 hUc).trans h_step_hyp_36096
  ·
    intro f'
    have hf := h_mem_hyp_814 f'
    generalize Φ f' = f at hf ⊢
    have h_le_hyp_9594 : 2 * g + 1 ≤ G' (g + k) := by omega
    have h_le_hyp_11490 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have h_step_hyp_7358 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => witt_subspace_le_lem_422 ha h_ne_zero_hyp_280 h_le_hyp_11490
    simp only [h_coeff_mem_hyp_10, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have h_le_hyp_13138 : g ≤ G g := (hlt g).le
      have val_fld_2938 : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have IsPolyCoeffNatDegLePred6 : DegreeLe P₀ (G g) := ⟨h_step_hyp_45532.degree.1.trans h_le_hyp_13138, fun i => (h_step_hyp_45532.degree.2 i).trans h_le_hyp_13138⟩
      have h_eq_hyp_7622 : height_2 P₀ ≤ G g * (1 + H) := witt_subspace_le_lem_422 (h_step_hyp_45532.height_le.trans hH) h_ne_zero_hyp_280 val_fld_2938
      have hR := h_step_hyp_4118 hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) h_step_hyp_45532.model 𝓑.prop_fld_716 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
        (h_step_hyp_15892 f₀ hf₀) m
      simp only at hR
      set R : ℕ := artinGaloisDef_1062^[4] (G g + 1) with h_eq_hyp_7114
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have val_fld_2436 : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := SchemesCurvesNs650
      have log_height_finrank_log_le_lem_8 : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := val_fld_2436
      exact artin_galois_prop_lem_2054 hR log_height_finrank_log_le_lem_8 (log_le_lem_1308 h_ne_zero_hyp_280 hm' val_fld_2436)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have h_le_hyp_11060 : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at matrix_linear_eq_zero_lem_1192
          refine le_sup_of_le_right ((log_le_lem_758 e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine artin_galois_prop_lem_2054 (matrix_linear_prop_lem_2206 𝓑.t y c h_le_hyp_11060) (by omega) ?_
      refine sup_le (h_step_hyp_7358 le_rfl) ?_
      exact log_le_lem_1540 (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) h_ne_zero_hyp_280
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := matrix_linear_prop_lem_1186 h_ne_zero_hyp_280 (h_step_hyp_49154.basis a.1).2 (a.2 : ℕ)
      have matrix_linear_eq_lem_2406 : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := h_step_hyp_45532.card_le_lem_162 a.1; omega
      exact artin_galois_prop_lem_2054 h1 (by omega) (h_step_hyp_7358 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q MatrixLinearNs1132 sum_eq_lem_1310 h_step_hyp_49154 hq h_step_hyp_54248 h_mem_hyp_3560 e₀ he₀ D β
      refine artin_galois_prop_lem_2054 (artin_galois_eventually_lem_128 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have h_le_hyp_5934 : G (g + D) ≤ G' (g + k) := (h_step_hyp_55074.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_5934) (by linarith)
  · exact h_step_hyp_38304.trans MatrixLinearNs1630
  · intro f hf
    refine ⟨h_step_hyp_23034 f ?_, artin_galois_prop_lem_2054 (h_step_hyp_15892 f hf) MatrixLinearNs1630 ?_⟩
    · simp only [h_coeff_mem_hyp_10, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast MatrixLinearNs1630) (by linarith)
  ·
    have h_step_hyp_44342 : CombinatoricsGraphNs518 := combinatorics_graph_eq_lem_840
    have h_le_hyp_11490 : 1 ≤ G' (g + k) := by omega
    have h_step_hyp_16240 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := ArtinGaloisNs1758
    set W : M × Fin h_step_hyp_50842.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with h_eq_hyp_5796
    have hW : ∀ i f (hf : f ∈ h_step_hyp_50842), W (i, h_step_hyp_50842.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [h_eq_hyp_5796, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have h_step_hyp_20834 : ∀ i f (hf : f ∈ h_step_hyp_50842), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        QuotOfSize (G' (g + k)) W (P.x (.inr i) f) := fun i f hf core_arithmetic_eq_zero_lem_46 => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 core_arithmetic_eq_zero_lem_46, ?_⟩
      have h := mvpoly_poly_prop_lem_262 W (MvPolynomial.X (i, h_step_hyp_50842.equivFin ⟨f, hf⟩))
        ((h_step_hyp_44342 _ Empty 1 0 0 0).2.2.1 (i, h_step_hyp_50842.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact core_arithmetic_le_lem_5596 h h_le_hyp_11490
    have matrix_linear_exists_lem_1318 : 𝓑.t - algebraMap F K 0 ∈ h_step_hyp_50842 := by
      simp only [h_coeff_mem_hyp_10, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, h_mem_hyp_1514, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, core_arithmetic_eq_zero_lem_46⟩ := Finset.mem_filter.1 hf
      exact h_step_hyp_20834 i f (by simp only [h_coeff_mem_hyp_10, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) core_arithmetic_eq_zero_lem_46
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine h_step_hyp_20834 i f (by simp only [h_coeff_mem_hyp_10, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, artin_galois_eq_lem_4524, rfl⟩ := Finset.mem_image.1 hu
      have h_ne_hyp_40 : i ≠ l := (Finset.mem_filter.1 artin_galois_eq_lem_4524).2
      refine ⟨matrix_linear_ne_zero_lem_862 h_le_hyp_5934 𝓑 P (fun h => h_ne_hyp_40 (Sum.inr_injective h)), ?_⟩
      have hb := (h_step_hyp_44342 (M × Fin h_step_hyp_50842.card) Empty 1 1 (MvPolynomial.X (i, h_step_hyp_50842.equivFin ⟨_, matrix_linear_exists_lem_1318⟩))
        (-MvPolynomial.X (l, h_step_hyp_50842.equivFin ⟨_, matrix_linear_exists_lem_1318⟩))).2.2.2.2.2.1 ((h_step_hyp_44342 _ Empty 1 0 0 0).2.2.1 _)
        ((h_step_hyp_44342 _ Empty 1 1 (MvPolynomial.X (l, h_step_hyp_50842.equivFin ⟨_, matrix_linear_exists_lem_1318⟩)) 0).2.2.2.2.1
          ((h_step_hyp_44342 _ Empty 1 0 0 0).2.2.1 _))
      have h := core_arithmetic_le_lem_5596 (mvpoly_poly_prop_lem_262 W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨matrix_det_ne_zero_lem_20 h_le_hyp_5934 h_mem_hyp_3848 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ h_step_hyp_50842 := fun b => by simp [h_coeff_mem_hyp_10]
      have hb := (h_step_hyp_44342 (M × Fin h_step_hyp_50842.card) 𝓑.WittSubspaceNs16 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, h_step_hyp_50842.equivFin ⟨_, hs b⟩))
        (fun b c => (h_step_hyp_44342 _ Empty 1 0 0 0).2.2.1 _)
      have h := core_arithmetic_le_lem_5596 (g' := G' (g + k)) (mvpoly_poly_prop_lem_262 W _ hb) (by
        have : Fintype.card 𝓑.WittSubspaceNs16 * (1 + Fintype.card 𝓑.WittSubspaceNs16) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul h_step_hyp_22222 (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, h_step_hyp_50842.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (h_step_hyp_44342 (M × Fin h_step_hyp_50842.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := core_arithmetic_le_lem_5596 (g' := G' (g + k)) (mvpoly_poly_prop_lem_262 W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ h_step_hyp_50842 := fun b => by simp [h_coeff_mem_hyp_10]
      have abs_eq_lem_1044 : ∀ β ∈ IsDiffOnDiffNormMemPred.support, algebraMap F K (IsDiffOnDiffNormMemPred.coeff β) ∈ h_step_hyp_50842 := fun β hβ => by
        simp only [h_coeff_mem_hyp_10, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let core_arithmetic_eq_lem_12256 : (𝓑.WittSubspaceNs16 →₀ ℕ) → M × Fin h_step_hyp_50842.card := fun β =>
        if h : β ∈ IsDiffOnDiffNormMemPred.support then (i, h_step_hyp_50842.equivFin ⟨_, abs_eq_lem_1044 β h⟩) else (i, h_step_hyp_50842.equivFin ⟨_, hs a₀⟩)
      have h := mvpoly_poly_card_prop_lem h_step_hyp_44342 (P.x (.inr i)) 𝓑.s IsDiffOnDiffNormMemPred h_step_hyp_46282 W (fun a => (i, h_step_hyp_50842.equivFin ⟨_, hs a⟩)) core_arithmetic_eq_lem_12256
        (fun a => hW i _ _) (fun β hβ => by simp only [core_arithmetic_eq_lem_12256, dif_pos hβ]; exact hW i _ _) p
      refine core_arithmetic_le_lem_5596 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have val_fld_5152 : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left h_step_hyp_49742 2
      have deriv_coeff_nat_deg_le_lem_6 : (D ^ 2 + 1) ^ Fintype.card 𝓑.WittSubspaceNs16 ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) h_step_hyp_22222)
      have hcd : Fintype.card 𝓑.WittSubspaceNs16 * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul h_step_hyp_22222 val_fld_5152
      calc p * (1 + Fintype.card 𝓑.WittSubspaceNs16 * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.WittSubspaceNs16)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [h_step_hyp_60028, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have core_arithmetic_prop_lem_2620 : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ h_step_hyp_46114.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, core_arithmetic_prop_lem_2620, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, matrix_linear_mem_lem_1230 P _ _⟩
      simp only [P.prop_fld_2364, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have polynomial_rings_le_lem_644 : P.x (.inr i) f ∈ 𝒰 := by
        have core_arithmetic_prop_lem_2620 : (i, f) ∈ (Finset.univ ×ˢ SchemesCurvesNs872) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, core_arithmetic_prop_lem_2620, rfl⟩))))
      refine ⟨polynomial_rings_le_lem_644, ?_, matrix_linear_mem_lem_1230 P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.prop_fld_2364, ↓reduceIte, map_sub, 𝓑.prop_fld_716, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact constantZero
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have h_mem_hyp_2834 : ∀ i, ∀ f ∈ h_step_hyp_50842, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := h_step_hyp_23034 f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      h_mem_hyp_2834 i _ (by simp [h_coeff_mem_hyp_10])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have h_step_hyp_8582 : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → value_2 (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU h_step_hyp_48322 (by simp [h𝒰])
      rw [h_det_ne_zero_hyp_64, (det_mem_of_matrix_lem_30 z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have h_mem_hyp_1066 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (value_2 (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_2 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          value_2 (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (value_2 (x i) (𝓑.D^[m + 1] f) / value_2 (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ h_step_hyp_59442 hμ i f hf
      have h_nat_deg_hyp_6 : ∀ m ≤ L, 𝓑.D^[m] f ∈ h_step_hyp_50842 := fun m hm => by
        simp only [h_coeff_mem_hyp_10, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨h_mem_hyp_2834 i f (by simpa using h_nat_deg_hyp_6 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := h_mem_hyp_2834 i _ (h_nat_deg_hyp_6 m hm.le)
      have val_fld_4958 : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have core_arithmetic_prop_lem_2620 : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ h_step_hyp_46114.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, core_arithmetic_prop_lem_2620, rfl⟩))))
      have coeff_ne_zero_of_val_lem : value_2 (x i) (𝓑.D^[m] f) ≠ 0 := h_step_hyp_8582 i _ hmem val_fld_4958
      refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : value_2 (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((InfPlacePrimeCardStruct F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [h_step_hyp_60028, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := h_step_hyp_59442 i _ hu
        rwa [matrix_linear_eq_lem_13816 hz i hmem (hstab i _ hmem) coeff_ne_zero_of_val_lem, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have matrix_linear_le_lem_796 : ∀ i, value_2 (x i) 1 = 1 := fun i => by
      have h1 := ((InfPlacePrimeCardStruct F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → value_2 (x i) 𝓑.t ≠ c ∧ w (value_2 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_step_hyp_59442 i c hc
      have h_mem_hyp_4026 : 𝓑.t - algebraMap F K c ∈ SchemesCurvesNs872 := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := h_mem_hyp_2834 i _ (by
        simp only [h_coeff_mem_hyp_10, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h_mem_hyp_4026)))
      have h_step_hyp_32202 : value_2 (x i) (𝓑.t - algebraMap F K c) = value_2 (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (InfPlacePrimeCardStruct F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have abs_eq_lem_1044 : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, abs_eq_lem_1044⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have polynomial_rings_le_lem_644 : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have core_arithmetic_prop_lem_2620 : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ SchemesCurvesNs872) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, h_mem_hyp_4026⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, core_arithmetic_prop_lem_2620, rfl⟩))))
      have coeff_ne_zero_of_val_lem := h_step_hyp_8582 i _ hmem polynomial_rings_le_lem_644
      have hne' := coeff_ne_zero_of_val_lem
      rw [h_step_hyp_32202] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [h_step_hyp_60028, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, h_mem_hyp_4026, rfl⟩)
      have hb := h_step_hyp_59442 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.prop_fld_716, Derivation.map_algebraMap, sub_zero]
      rw [matrix_linear_eq_lem_13816 hz i hmem (hstab i _ hmem) coeff_ne_zero_of_val_lem, h_step_hyp_32202, hD1, matrix_linear_le_lem_796, one_div] at hb
      exact hb
    have h_step_hyp_20826 : ∀ b, value_2 (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have h_card_le_hyp_400 : ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have h_step_hyp_49288 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = value_2 (x l) 𝓑.t) ∨ (∃ j, c = value_2 (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, c = (e : ℕ)) → value_2 (x i) 𝓑.t ≠ c ∧ w (value_2 (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ h_step_hyp_59442 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have core_arithmetic_prop_lem_1342 : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ core_arithmetic_prop_lem_1342
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = value_2 (x i) 𝓑.t - value_2 (x l) 𝓑.t := by
          rw [artin_galois_mem_lem_14 z h1.1 h2.1, h1.2, h2.2]
        have h_lt_hyp_20 : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have core_arithmetic_prop_lem_2620 : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun absDef_184 => absDef_184.1 ≠ absDef_184.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, core_arithmetic_prop_lem_2620, rfl⟩)))
        have coeff_ne_zero_of_val_lem := hU _ h_lt_hyp_20
        rw [hsub] at coeff_ne_zero_of_val_lem
        refine ⟨sub_ne_zero.1 coeff_ne_zero_of_val_lem, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ h_step_hyp_59442 i _ (h_step_hyp_20826 b)
      · exact hTs w μ h_step_hyp_59442 i _ (h_card_le_hyp_400 e he)
    obtain ⟨c, m, e, h_card_ne_zero_hyp, hb⟩ := artin_galois_prop_of_mono_lem hPG h_step_hyp_12044 h_step_hyp_58528 InfPlacePrimeCardStruct hPow h_step_hyp_45194 val_fld_656 h_mem_hyp_3310 h_step_hyp_15350 G h_step_hyp_55074.1 h_step_hyp_41886 𝓑 y H
      q MatrixLinearNs1132 sum_eq_lem_1310 Γ g k k' D₀ D₁ g'' idealNormIdealDiscrDef_2 h_step_hyp_51680 le_rfl h_lt_hyp_2262 h_eq_hyp_6420 h_step_hyp_24468 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx diff_det_eq_of_matrix_lem_6
    have h_le_hyp_10070 : 1 ≤ idealNormIdealDiscrDef_2 := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have h_step_hyp_54414 : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, h_card_ne_zero_hyp, fun w μ hw hμ => ⟨fun ν hν _ hΛ h_step_hyp_59442 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 abelianHeightsDef_556 => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, h_le_hyp_10488, h_step_hyp_16452, h_coeff_hyp_60, h_le_hyp_7372⟩ := h_step_hyp_12044 F w L idealNormIdealDiscrDef_2 hw
      have h_step_hyp_16280 : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.WittSubspaceNs16); simp; omega
      obtain ⟨S, hS, h_step_hyp_45172⟩ := artin_galois_prop_of_mono_lem_2 hPG h_step_hyp_58528 InfPlacePrimeCardStruct hPow h_step_hyp_45194 val_fld_656 h_mem_hyp_3310 G h_step_hyp_55074.1 𝓑 q MatrixLinearNs1132 sum_eq_lem_1310 Γ g k' D₀ D₁
        h_step_hyp_51680 le_rfl h_lt_hyp_2262 Unit (fun _ => x i) h_step_hyp_16280 (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν h_le_hyp_10488 h_step_hyp_16452 h_coeff_hyp_60 (fun _ => h_mem_hyp_1066 w μ ν hΛ h_step_hyp_59442 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ h_step_hyp_59442 i _ (h_step_hyp_20826 b)
          · exact hTs w μ h_step_hyp_59442 i _ (h_card_le_hyp_400 e' matrix_linear_eq_zero_lem_1192))
      have h_eq_hyp_7708 := mvpoly_poly_le_lem_270 w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) h_step_hyp_46282
        (fun a => value_2 (x i) (𝓑.s a)) (h_step_hyp_45172 _ h_mem_hyp_4176)
      have h_eq_hyp_9068 : ∀ a, z.val (suppCoeffDef P (.inr i) a) = value_2 (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have zmodDef_48 : z.val (hh i) = MvPolynomial.aeval (fun a => value_2 (x i) (𝓑.s a)) IsDiffOnDiffNormMemPred ^ p := by
        simp only [h_step_hyp_32114]
        rw [mvpoly_poly_eq_lem_896 InfPlacePrimeCardStruct hz i (hsx i) IsDiffOnDiffNormMemPred p]
        simp_rw [h_eq_hyp_9068]
      rw [zmodDef_48, map_pow]
      rw [map_pow, h_nat_deg_hyp] at h_eq_hyp_7708
      have h_eq_hyp_5564 : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ idealNormIdealDiscrDef_2 :=
        pow_le_pow_right₀ h_le_hyp_10488 (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have h_step_hyp_37794 : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have h_le_hyp_846 : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := h_eq_hyp_7708
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact h_eq_hyp_5564.trans (by simpa [hN] using h_le_hyp_7372)
    · exact (hb w μ hw hμ).1 ν hν (h_mem_hyp_1066 w μ ν hΛ h_step_hyp_59442 hμ) (h_step_hyp_49288 w μ h_step_hyp_59442 hd) a i
    ·
      have val_fld_5668 : w (L.factorial : F) = 1 := artin_galois_eq_lem_8564 w hna h_step_hyp_54414 hN1
      have hc1 : ∀ β, w (IsDiffOnDiffNormMemPred.coeff β) ≤ 1 := fun β =>
        h_mem_hyp_42 w L hna hS1 val_fld_5668 e₀ he₀ D β (by rw [hL]; omega)
      have := matrix_linear_prop_of_mvpoly_poly_lem_60 InfPlacePrimeCardStruct hz i (hsx i) w hna h_step_hyp_46282 hc1 (hμ i).le (abelianHeightsDef_556 i) p
      rwa [h_nat_deg_hyp] at this
    · have val_fld_5668 : w (L.factorial : F) = 1 := artin_galois_eq_lem_8564 w hna h_step_hyp_54414 hN1
      exact (hb w μ hw hμ).2 hna (fun e' matrix_linear_eq_zero_lem_1192 D' β hD' => h_mem_hyp_42 w L hna hS1 val_fld_5668 e' matrix_linear_eq_zero_lem_1192 D' β (by rw [hL]; omega))
        abelianHeightsDef_556

end Corollaries.Curves
