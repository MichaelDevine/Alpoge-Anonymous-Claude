module
public import Proofs.PolynomialRings.PolynomialRingsNs474PolynomialRings440
public import Proofs.PolynomialRings.PolynomialRingsNs474PolynomialRingsEq
public import Proofs.PolynomialRings.PolynomialRingsNs474MvpolyPolyEq
public import Proofs.ArtinGalois.PolynomialRingsNs474PolyCoeffNe
public import Proofs.PolynomialRings.PolynomialRingsNs474PolynomialRingsPoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs474

theorem artin_galois_prop_of_poly_lem_8 {Φ : Polynomial ℤ} (h : IsPolyPolyExistsPred Φ) {c : ℕ} (hc : c ≠ 0) :
    IsPolyPolyExistsPred (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem artin_galois_prop_of_poly_lem_6 {Φ : Polynomial ℤ} {e e' c : ℕ} (h : CoeffStruct26 e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    CoeffStruct26 e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end PolynomialRingsNs474

theorem artin_galois_eq_lem_9410 : PolynomialRingsNs474 := by
  intro h_eq_hyp_8782 h_finrank_le_hyp_46 h_step_hyp_29370 G G' matrix_eq_zero_lem_168 hT h_step_hyp_46990 hTS h_eq_hyp_3202 h_step_hyp_48220 h_ne_zero_hyp_832 h_step_hyp_32752 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F h_finite_hyp_28
      h_le_hyp_9360
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : Lift G G' := matrix_eq_zero_lem_168.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.PolynomialRingsNs1340 g θ := hA.1
  obtain ⟨V₁, hV₁, h_eq_hyp_470⟩ := h_eq_hyp_3202 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.combinatorics_graph_le_lem_2338
  obtain ⟨coreArithmeticDef_730, e, he, h_ne_zero_hyp_652⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, h_step_hyp_50040, hfe, hf⟩ := h_step_hyp_32752 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.val_fld_3694 coreArithmeticDef_730 e he h_ne_zero_hyp_652
  set IsAbelianHeightsLePred110 := G g + G g with h_step_hyp_10464
  obtain ⟨p, O, hp, hgp, h_dvd_hyp_36, h_step_hyp_45388, h_step_hyp_39134, hPl⟩ := h_step_hyp_48220 IsAbelianHeightsLePred110 S.k S.E (V₁ ∪ V₂) (hV₁.convex_measure_prop_of_measurable_lem hV₂)
  have h_step_hyp_58940 : S.ArtinGaloisNs3078 O := h_eq_hyp_470 O fun t ht => h_step_hyp_39134 t (Finset.mem_union_left _ ht)
  have h_mem_hyp_4134 : ∀ t ∈ V₂, t ∈ O := fun t ht => h_step_hyp_39134 t (Finset.mem_union_right _ ht)
  set g₃ := G IsAbelianHeightsLePred110 ^ 2 with h_step_hyp_47824
  have h_le_hyp_1968 : g ≤ g₃ := by
    have h1 := hG.core_arithmetic_le_lem_36 g
    have h2 := hG.core_arithmetic_le_lem_36 IsAbelianHeightsLePred110
    have h3 : G IsAbelianHeightsLePred110 ≤ G IsAbelianHeightsLePred110 ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have h_le_hyp_4738 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left h_dvd_hyp_36 2
  obtain ⟨V₃, hV₃, h_step_hyp_39504⟩ := hTS S g₃ θ (hA.mono h_le_hyp_1968)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with h_step_hyp_56340
  set h_step_hyp_49058 := g + IsAbelianHeightsLePred110 + G g₃ with h_step_hyp_27070
  have hV : PolynomialRingsNs2214 h_step_hyp_49058 V := (Ψ.constants.1.convex_measure_prop_of_measurable_lem (hV₁.convex_measure_prop_of_measurable_lem hV₂)).convex_measure_prop_of_measurable_lem hV₃
  obtain ⟨h_step_hyp_54334, h_tot_deg_le_hyp_70⟩ := PolynomialRingsNs474.finrank_card_le_of_poly_nat_deg_lem (k := S.k) hV
  have := h_finite_hyp_28
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨h_step_hyp_37174, h_step_hyp_27648⟩ := PolynomialRingsNs474.finrank_le_lem_2 F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, h_step_hyp_1432, q, norm_le_lem_540, hqp, h_step_hyp_7440⟩, h_card_hyp_132⟩ := hPl F₁ h_step_hyp_37174
  set d := finrank ℚ S.k * finrank S.k F₁ with h_step_hyp_16406
  obtain ⟨Φ₀, h_step_hyp_60636, h_step_hyp_58626, h_step_hyp_60184⟩ := h_step_hyp_46990 S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O h_step_hyp_58940 q σ norm_le_lem_540
    (hqp.trans (Nat.le_add_left _ _)) h_step_hyp_7440
  have h_le_hyp_11136 : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have h_mem_hyp_2876 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have h_mem_hyp_1528 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    h_mem_hyp_2876 τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.CoreArithmeticNs62 S.E, p ^ 2 • u = 0 → S.arithmeticAction τ u = u := by
    intro τ hτ u hu
    refine ArtinGaloisNs996.artin_galois_eq_lem_2082 S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (h_step_hyp_39504 (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) h_le_hyp_4738 hu hy hc l))))
  set A : Set (S.G.CoreArithmeticNs62 S.E) := {z | ∃ w, z.ConvexMeasureNs74 w ∧ General (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (m • z) = m • z} with h_step_hyp_60346
  have h_mem_hyp_3930 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.arithmeticAction τ z ∈ A := by
    rintro τ hτ h_step_hyp_39522 z ⟨w, hw, hgen, m, hm, h_norm_le_hyp_160⟩
    obtain ⟨h1, h2⟩ := PolynomialRingsNs474.polynomial_rings_eq_lem_5140 S Ψ.sized (fun x =>
        (Ψ.artin_galois_prop_of_submodule_lem_10 τ h_step_hyp_39522 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, h_norm_le_hyp_160 τ hτ]
    exact h_norm_le_hyp_160 τ' hτ'
  have h_mem_hyp_3426 : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.arithmeticAction τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, h_norm_le_hyp_160⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, h_norm_le_hyp_160 τ hτ, sub_self]⟩
  have h_step_hyp_24042 : G^[6] (G g₃) ≤ G' g := by
    have h1 : IsAbelianHeightsLePred110 ≤ G^[2] g := hG.log_le_lem_14 (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.abelian_heights_le_lem_2 (hG.artin_galois_le_of_nat_deg_lem (i := 3) (hG.abelian_heights_le_lem_2 h1)
      ((hG.core_arithmetic_le_lem_2840 g).trans' (by norm_num) |>.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)))
    exact hL.le (hG.core_arithmetic_le_lem_6198 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.CoreArithmeticNs62 S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', h_step_hyp_46490, -⟩ u hpu hxu
    have h_eq_hyp_6496 := PolynomialRingsNs474.polynomial_rings_mem_lem_308 S Ψ.sized hw' h_step_hyp_46490
    have hloc : x + u ∈ S.abelianHeightsDef_224 P := by
      have h := (S.artin_galois_iff_lem_514 P _).1 (Ψ.le (neg_mem hxu)) x' h_eq_hyp_6496
      convert h using 1
      abel
    obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, -, h_ne_zero_hyp_1932⟩ := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 u).polynomial_rings_eq_lem_40
    have hc := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 u).smul (inv_ne_zero h_ne_zero_hyp_1932)
    have hcb : ((u.1.rep matrix_det_ne_zero_of_lin_indep_lem_4)⁻¹ • u.1.rep) matrix_det_ne_zero_of_lin_indep_lem_4 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_hyp_1932]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans h_le_hyp_4738
    have h_mem_hyp_452 := h_step_hyp_39504 p u _ matrix_det_ne_zero_of_lin_indep_lem_4 hp.ne_zero hpg hpu hc hcb
    have hstab := PolynomialRingsNs474.polynomial_rings_prop_lem_514 S hG hT h_ne_zero_hyp_832 hS
      (h_le_hyp_1968.trans (hG.core_arithmetic_le_lem_36 g₃).le) Ψ.sized hw (hgen.mono h_step_hyp_24042) hc (fun l => hV₃.2 _ (h_mem_hyp_452 l)) hloc
    obtain ⟨core_arithmetic_le_lem_1142, h_step_hyp_19762, h_step_hyp_42026⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.core_arithmetic_le_lem_36 g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt core_arithmetic_le_lem_1142 (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (h_step_hyp_42026 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ IsNormLePred4 O 1 τ} with h_step_hyp_26416
  have core_arithmetic_prop_lem_2620 : ∀ τ ∈ I, ∀ z ∈ A, S.arithmeticAction τ z - z ∈ Ψ.H := by
    rintro τ ⟨h_step_hyp_37546, h_step_hyp_63080⟩
    exact PolynomialRingsNs474.polynomial_rings_prop_of_prime_val_lem S h_eq_hyp_8782 h_finrank_le_hyp_46 h_step_hyp_29370 hΛ h_step_hyp_58940 hp h_step_hyp_45388
        Ψ.schemes_curves_exists_lem_46 h_step_hyp_63080
      (fun b => (Ψ.artin_galois_prop_of_submodule_lem_10 τ (h_mem_hyp_1528 τ h_step_hyp_37546) b).2) (hp2 τ h_step_hyp_37546) (h_mem_hyp_3930 τ (h_le_hyp_11136 h_step_hyp_37546) (h_mem_hyp_1528 τ h_step_hyp_37546))
      (h_mem_hyp_3426 τ (h_le_hyp_11136 h_step_hyp_37546)) hsep
  have h_closed_hyp_32 : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          IsNormLePred4 O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ h_step_hyp_63080 => ha τ ⟨hτ, h_step_hyp_63080⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have h_lt_hyp_1852 : IsArtinGaloisPropPred74 O p I := by
    unfold IsArtinGaloisPropPred74
    rw [h_closed_hyp_32]
    exact Set.finite_of_encard_le_coe h_card_hyp_132
  have h_le_hyp_2772 : h_lt_hyp_1852.toFinset.card ≤ d + 1 :=
    PolynomialRingsNs474.card_le_of_ncard_lem h_lt_hyp_1852 (by rw [h_closed_hyp_32]; exact h_card_hyp_132)
  have h_mem_hyp_2528 : ∀ l, e l ∈ O := fun l => h_mem_hyp_4134 _ (h_step_hyp_50040 l).1
  let C : PolynomialRingsNs2204.ComplexAnalyticNs64 S O :=
    { o := coreArithmeticDef_730, e, mvpolyPolyCardDef_18 := he, val_fld_4182 := h_ne_zero_hyp_652, integral := h_mem_hyp_2528, add :=
        (h_finrank_le_hyp_46 S O h_step_hyp_58940).1 coreArithmeticDef_730 e he h_ne_zero_hyp_652 h_mem_hyp_2528 }
  let R : PolynomialRingsNs2204.ArtinGaloisNs70 S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => h_mem_hyp_4134 _ ((h_step_hyp_50040 l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.core_arithmetic_le_lem_36 g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    ArtinGaloisNs996.val_eq_lem_284 O hp h_step_hyp_45388 (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have h_mem_hyp_3652 : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => h_mem_hyp_2876 τ hτ _ (h_mem_hyp_3652 _ ((h_step_hyp_50040 l).2 m)), fun l => h_mem_hyp_2876 τ hτ _ (h_mem_hyp_3652 _
        (h_step_hyp_50040 l).1)⟩
  have h_finrank_le_hyp_80 : finrank S.k F₁ ≤ g * h_step_hyp_49058 ^ h_step_hyp_49058 := h_step_hyp_27648.trans (Nat.mul_le_mul h_le_hyp_9360 h_tot_deg_le_hyp_70)
  have h_le_hyp_7622 : d ≤ g * (g * h_step_hyp_49058 ^ h_step_hyp_49058) :=
    Nat.mul_le_mul (PolynomialRingsNs474.finrank_le_lem_150 hS) h_finrank_le_hyp_80
  have mvpoly_poly_eq_lem_1986 : IsAbelianHeightsLePred110 ≤ G^[2] g := hG.log_le_lem_14 (i := 1) le_rfl le_rfl
  have polynomial_rings_eq_lem_4406 : G IsAbelianHeightsLePred110 ≤ G^[3] g := hG.abelian_heights_le_lem_2 mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 : g₃ ≤ G^[4] g := hG.artin_galois_le_of_nat_deg_lem (i := 3) polynomial_rings_eq_lem_4406
    ((hG.core_arithmetic_le_lem_2840 g).trans' (by norm_num) |>.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
  have polynomial_rings_exists_lem_690 : G g₃ ≤ G^[5] g := hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_3516
  have core_arithmetic_le_lem_4402 : g + IsAbelianHeightsLePred110 ≤ G^[5] g := hG.up (hG.log_le_lem_14 (i := 2) (hG.core_arithmetic_le_lem_262 2 g) mvpoly_poly_eq_lem_1986) (by norm_num)
  have val_fld_2500 : h_step_hyp_49058 ≤ G^[6] g := hG.log_le_lem_14 core_arithmetic_le_lem_4402 polynomial_rings_exists_lem_690
  have val_fld_2352 : h_step_hyp_49058 ^ h_step_hyp_49058 ≤ G^[7] g := hG.artin_galois_le_of_nat_deg_lem val_fld_2500 val_fld_2500
  have h_eq_hyp_6982 : g * h_step_hyp_49058 ^ h_step_hyp_49058 ≤ G^[8] g := hG.tensor_liouville_le_lem_8 (hG.up (hG.core_arithmetic_le_lem_262 7 g) le_rfl) val_fld_2352
  have coreArithmeticDef_306 : d ≤ G^[9] g := h_le_hyp_7622.trans (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 8 g) h_eq_hyp_6982)
  have h_eq_hyp_9614 : p ^ d ≤ G^[10] g := hG.artin_galois_le_of_nat_deg_lem (hG.up (h_dvd_hyp_36.trans polynomial_rings_eq_lem_4406) (by norm_num)) coreArithmeticDef_306
  have coreArithmeticDef_976 : G (g + p ^ d) ≤ G^[12] g := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 10 g) h_eq_hyp_9614)
  have matrix_linear_eq_zero_lem_1566 : p ^ h_lt_hyp_1852.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.artin_galois_le_lem_3310 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos h_le_hyp_2772).trans
      (hG.artin_galois_le_of_nat_deg_lem (i := 10) (hG.up (h_dvd_hyp_36.trans polynomial_rings_eq_lem_4406) (by norm_num)) (hG.log_le_lem_14 coreArithmeticDef_306 h1))
  have matrixDef_610 : n * p ^ h_lt_hyp_1852.toFinset.card ≤ G^[12] g :=
    hG.tensor_liouville_le_lem_8 (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up matrix_linear_eq_zero_lem_1566 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ h_lt_hyp_1852.toFinset.card) • Φ₀, hV.mono (hL.le val_fld_2500 (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), h_le_hyp_11136 h_step_hyp_1432, h_mem_hyp_2876 σ h_step_hyp_1432, ?_,
        ?_, ?_⟩
  · exact PolynomialRingsNs474.artin_galois_prop_of_poly_lem_8 h_step_hyp_60636 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact PolynomialRingsNs474.artin_galois_prop_of_poly_lem_6 h_step_hyp_58626 (hL.le coreArithmeticDef_976 (by norm_num)) (hL.le
      (hG.tensor_liouville_le_lem_8 matrixDef_610 coreArithmeticDef_976) (by norm_num))
  · intro x w m hxw hgen hm hfix τ h_mem_hyp_1220 h_step_hyp_39522
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have h_mem_hyp_3520 : ∀ t ∈ Ψ.V, τ t = t := fun t ht => h_step_hyp_39522 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact PolynomialRingsNs474.polynomial_rings_prop_of_poly_prime_lem S h_eq_hyp_8782 h_finrank_le_hyp_46 h_step_hyp_58940 hp h_step_hyp_45388 R rfl hunit I hI h_lt_hyp_1852 σ Φ₀
        h_step_hyp_60184
      (h_mem_hyp_3930 σ (h_le_hyp_11136 h_step_hyp_1432) (h_mem_hyp_1528 σ h_step_hyp_1432)) core_arithmetic_prop_lem_2620 hx (h_mem_hyp_3930 τ h_mem_hyp_1220 h_mem_hyp_3520 x hx) (h_mem_hyp_3426 τ h_mem_hyp_1220 x hx)

end Corollaries.LogCotangent
