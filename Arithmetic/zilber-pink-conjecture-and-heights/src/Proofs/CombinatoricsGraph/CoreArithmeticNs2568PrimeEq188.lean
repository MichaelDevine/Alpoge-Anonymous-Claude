import Proofs.MatrixLinear.CoreArithmeticNs2568CardNeZero
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)
section h_step_hyp_35242
variable {Γ : Type} [Group Γ]
end h_step_hyp_35242
section h_step_hyp_38876
open Matrix
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
end h_step_hyp_38876
section h_step_hyp_61532
open Matrix
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
end h_step_hyp_61532
section h_step_hyp_9662
open Matrix
theorem prime_eq_lem_188 [PureShimuraBounds.T.Sc] (h_step_hyp_28488 : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) (c : ℕ) : PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun IsLogSumLePred8 : ℕ => ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : PolynomialRingsNs2040 n l) (d : ArtinGaloisNs1516 L l c a β B δ w t), B → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * a + IsLogSumLePred8 * β)) t := by
  obtain ⟨IsLogSumLePred8, hG⟩ := h_step_hyp_28488 c
  refine ⟨IsLogSumLePred8, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have norm_le_lem_26 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_step_hyp_30096 := hG n L ℚ_[l] (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : MatrixLinearNs2588 L 2 d.x := d.ty.1.sum_prop_of_coeff_lem.2.1
  have hxc : MatrixLinearNs2588 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.x := d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  choose π _ h_dvd_hyp_116 hπ using fun i : ℤ => h_step_hyp_30096 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ IsLogSumLePred8 := by positivity
  have h_step_hyp_14068 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + IsLogSumLePred8 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ IsLogSumLePred8 := by
    rw [← pow_mul, ← pow_add, mul_comm β IsLogSumLePred8]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matrix_linear_prop_of_prime_norm_lem L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_dvd_hyp_116 h_step_hyp_14068 hB0,
    matrix_linear_prop_of_prime_norm_lem L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_dvd_hyp_116 h_step_hyp_14068 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ val_fld_1682 (by push_cast; nlinarith)
  · intro i y hy
    exact matrix_linear_eq_lem_4734 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ val_fld_1682 (by push_cast; nlinarith)
end h_step_hyp_9662
section h_step_hyp_9410
open Matrix
end h_step_hyp_9410
section h_step_hyp_20002
variable {Γ : Type} [Group Γ]
end h_step_hyp_20002
section h_step_hyp_6702
variable {Γ : Type} [Group Γ]
end h_step_hyp_6702
section h_step_hyp_54302
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end h_step_hyp_54302
section h_step_hyp_59618
open Matrix
theorem combinatorics_graph_prop_lem_1634 [PureShimuraBounds.T.Sc] (h_step_hyp_58260 : PureShimura.CoreArithmeticNs2568.T.IsMatrixExistsPred16) (h_step_hyp_32242 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred396) (h_step_hyp_39048 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisMemPred62) (val_fld_3884 : PureShimura.CoreArithmeticNs2568.T.MatrixLinearStruct122) (h_step_hyp_3114 : MatrixLinearStruct132) (h_step_hyp_50714 : IsArtinGaloisEqPred1374)
    (h_step_hyp_17664 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (h_step_hyp_28488 : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred354 := by
  intro c
  obtain ⟨MatrixLinearNs1104, hD⟩ := h_step_hyp_58260 c
  obtain ⟨IsMatrixLinearEqPred1664, hT⟩ := h_step_hyp_32242 c
  obtain ⟨CombinatoricsGraphNs366, hM⟩ := h_step_hyp_39048 c
  obtain ⟨IsTendstoNeZeroPred2, hS⟩ := val_fld_3884 c
  obtain ⟨polynomialRingsDef_178, hE⟩ := h_step_hyp_17664 c
  obtain ⟨IsLogSumLePred8, hG⟩ := prime_eq_lem_188 h_step_hyp_28488 c
  refine ⟨max (max MatrixLinearNs1104 IsMatrixLinearEqPred1664) (max (max CombinatoricsGraphNs366 IsTendstoNeZeroPred2) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_step_hyp_23234⟩, ⟨h_step_hyp_39844, hCS⟩, val_fld_5610⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_step_hyp_42912, hT'⟩ := hT C h_step_hyp_23234
  obtain ⟨h_step_hyp_59890, hM'⟩ := hM C h_step_hyp_39844
  obtain ⟨h_step_hyp_63324, hS'⟩ := hS C hCS
  refine ⟨IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have combinatorics_graph_ne_zero_lem_98 : l.Prime := Fact.out
  have h_lt_hyp_852 : 0 < l := combinatorics_graph_ne_zero_lem_98.pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast combinatorics_graph_ne_zero_lem_98.one_lt.le
  have hβ := matrix_linear_lt_of_prime_lem L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_step_hyp_43562 := PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1} with h_step_hyp_53222
  set PolynomialRingsNs988 := G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} with h_step_hyp_31690
  have h_le_hyp_6272 : t ∈ PolynomialRingsNs988 := d.tt.1
  have h_le_hyp_7066 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_le_hyp_6272).1
  obtain ⟨h_mem_hyp_3334, s, h_ne_zero_hyp_1822, hst⟩ := hT' n L l a β B δ w t d hB
  have val_fld_1674 := (hE n L ℚ_[l] (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have val_prod_le_lem_4 := hG n L l a β B δ w t d hB
  have h_le_hyp_6208 : h_step_hyp_43562 ≤ PolynomialRingsNs988 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(matrix_linear_mem_of_prime_lem_10 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_le_hyp_13518 : h_step_hyp_43562 ≤ PolynomialRingsNs1298 L l := inf_le_left
  have h_mem_hyp_392 : ∀ g ∈ PolynomialRingsNs1298 L l, g ∈ PolynomialRingsNs988 → g ∈ h_step_hyp_43562 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_eq_hyp_2414 := matrix_linear_le_lem_1432 d C val_fld_5610
  have h_le_hyp_4680 : d.P C ≤ PolynomialRingsNs1298 L l := h_eq_hyp_2414.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_4680 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ sum_iff_lem {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact matrix_linear_mem_lem_1218 (by simp) h5
  have h_step_hyp_58562 : ∀ x y z : PolynomialRingsNs2040 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ PolynomialRingsNs988, h_step_hyp_43562.relIndex (h_step_hyp_43562.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := matrix_linear_eq_lem_3978 z
    obtain ⟨s', _, hs'⟩ := card_exists_lem_124 h_step_hyp_50714 L (2 * N) β hβ
    refine (card_ne_zero_lem_46 h_step_hyp_43562 (PolynomialRingsNs1298 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_step_hyp_642, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hk)
      have h_step_hyp_24340 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_step_hyp_58562 _ _ _ h_step_hyp_24340 h_step_hyp_642 ((G L ℚ_[l]).inv_mem h_step_hyp_24340)) (matrix_linear_prop_lem_2350 hN core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850)
    · intro g hg g' hg' h3
      have hle := matrix_linear_le_lem_1592 PolynomialRingsNs988 h_step_hyp_43562 h_le_hyp_6208 hz
      exact h_mem_hyp_392 _ h3 (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem (hle hg)) (hle hg'))
  have h_eq_hyp_322 := matrix_linear_mem_lem_256 d hB C val_fld_5610
  obtain ⟨sY, _, hsY⟩ := card_exists_lem_124 h_step_hyp_50714 L (2 * (2 * a + IsLogSumLePred8 * β)) β hβ
  have h_sum_mem_hyp_58 : {y : PolynomialRingsNs2040 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') = y}.Finite := by
    refine (card_ncard_le_lem_2 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ PolynomialRingsNs1298 L l then
      ((h.choose * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') else ((1 : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_step_hyp_642, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_4680 hk)
    have hb : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * (2 * a + IsLogSumLePred8 * β))) (t⁻¹ * k * t) := by
      have := matrix_linear_prop_lem_2350 (matrix_linear_eq_lem_4338 val_prod_le_lem_4) core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) h_step_hyp_642 h_le_hyp_7066) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ PolynomialRingsNs1298 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨core_arithmetic_exists_lem_758, h_le_hyp_10858⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_eq_hyp_322 _ ((d.P C).mul_mem ((d.P C).inv_mem core_arithmetic_exists_lem_758) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (PolynomialRingsNs1298 L l).mul_mem ((PolynomialRingsNs1298 L l).inv_mem h_le_hyp_10858) h3
  obtain ⟨s0, h_step_hyp_10644, hs0⟩ := h_step_hyp_50714 n L l 0 (C * β)
  let linear_recurrence_eq_lem_836 : PolynomialRingsNs2040 n l → PolynomialRingsNs2040 n l := fun a' =>
    if h : ∃ m ∈ h_step_hyp_43562, a'⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let witt_subspace_eq_lem_3180 := (s0.filter (fun a' => ∃ m ∈ h_step_hyp_43562, a'⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹)).image linear_recurrence_eq_lem_836
  have h_card_le_hyp_114 : witt_subspace_eq_lem_3180.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_step_hyp_10644
  have h_le_hyp_1842 : ∀ a' ∈ witt_subspace_eq_lem_3180, a' ∈ h_step_hyp_43562 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [linear_recurrence_eq_lem_836, dif_pos hb']
    exact hb'.choose_spec.1
  have h_exists_hyp_112 : ∀ m ∈ h_step_hyp_43562, ∃ a' ∈ witt_subspace_eq_lem_3180, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_le_hyp_11988, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hm)
    obtain ⟨b, hb, artin_galois_exists_lem_376⟩ := hs0 m h_le_hyp_11988 ⟨by simpa using core_arithmetic_le_lem_4728, by simpa using core_arithmetic_le_lem_2850⟩
    have hex : ∃ m ∈ h_step_hyp_43562, b⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, artin_galois_exists_lem_376⟩
    refine ⟨linear_recurrence_eq_lem_836 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [linear_recurrence_eq_lem_836, dif_pos hex]
    obtain ⟨hm0, h_step_hyp_16498⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_step_hyp_43562 := h_step_hyp_43562.mul_mem (h_step_hyp_43562.inv_mem hm0) hm
    have h_le_hyp_5810 : hex.choose⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).mul_mem ((IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).inv_mem h_step_hyp_16498) artin_galois_exists_lem_376
    exact matrix_linear_mem_lem_2112 d hB C _ (h_le_hyp_13518 hmem) (Subgroup.mem_inf.1 hmem).2 h_le_hyp_5810
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (PolynomialRingsNs2040 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l) →
        ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_step_hyp_50642, hs1⟩ := card_exists_lem_124 h_step_hyp_50714 L (h_step_hyp_59890 * β) β hβ
    let F : PolynomialRingsNs2040 n l → PolynomialRingsNs2040 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ PolynomialRingsNs1298 L l then
        ((h.choose * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') else ((1 : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_step_hyp_50642, ?_⟩
    rintro k hk ⟨g, hg, IsSumExistsPred28, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_eq_hyp_5224 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_eq_hyp_5224) hg h_eq_hyp_5224
    have h_step_hyp_45862 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : PolynomialRingsNs2040 n l) : CoreArithmeticNs1920 n ℚ_[l]), IsSumExistsPred28,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_eq_hyp_9622 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ PolynomialRingsNs1298 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have supp_coeff_le_of_mvpoly_poly_lem_80 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_step_hyp_45862 h_eq_hyp_9622
    have h_dvd_hyp_36 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) (hPG _ hq) h_le_hyp_7066
    obtain ⟨a', ha', h4⟩ := hs1 _ h_dvd_hyp_36 supp_coeff_le_of_mvpoly_poly_lem_80
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ PolynomialRingsNs1298 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨core_arithmetic_exists_lem_758, h_eq_hyp_5498⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_eq_hyp_322 _ ((d.P C).mul_mem ((d.P C).inv_mem core_arithmetic_exists_lem_758) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (PolynomialRingsNs1298 L l).mul_mem ((PolynomialRingsNs1298 L l).inv_mem h_eq_hyp_5498) h4
  have h_step_hyp_40428 : ∀ u, CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_step_hyp_63324 * β) * (PolynomialRingsNs1298 L l).relIndex (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ∧
      (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom).relIndex
        (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ≤ l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨artin_galois_exists_lem_102, schemes_curves_mem_lem_344⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨artin_galois_exists_lem_102, ?_⟩
    obtain ⟨s2, h_step_hyp_48404, det_eq_lem_132⟩ := card_exists_lem_124 h_step_hyp_50714 L (h_step_hyp_63324 * β) β hβ
    refine ((card_ne_zero_lem_46 (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) ((PolynomialRingsNs1298 L l).map (MulAut.conj t).toMonoidHom)
      (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_step_hyp_48404)
    · intro g hg
      have h_lt_hyp_1028 : g ∈ PolynomialRingsNs988 := (Subgroup.mem_inf.1 hg).1
      have h_le_hyp_13138 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_lt_hyp_1028).1
      obtain ⟨a', ha', h4⟩ := det_eq_lem_132 _ (h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) h_le_hyp_13138 h_le_hyp_7066) (schemes_curves_mem_lem_344 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_lt_hyp_224⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_lt_hyp_224
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_lt_hyp_224]; group
      have h_step_hyp_48446 : k ∈ PolynomialRingsNs988 := by
        rw [hk']
        exact PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem h_le_hyp_6272)
          (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_le_hyp_6272
      refine Subgroup.mem_map.2 ⟨k, h_mem_hyp_392 k hk h_step_hyp_48446, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_lt_hyp_224
  have mvpoly_poly_submodule_exists_lem_6 : ∀ k ∈ d.P C, ∃ g ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (IsSubmoduleAbsExistsPred80 L ℚ_[l]).mul_mem h_mem_hyp_3334
      (matrix_linear_mem_lem_1164 L val_fld_1674 k (matrix_linear_le_lem_1122 L (hPG k hk)) _ ((IsSubmoduleAbsExistsPred80 L ℚ_[l]).inv_mem h_mem_hyp_3334)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_eq_hyp_2414 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ PolynomialRingsNs1298 L l := by
    rintro k _ k' _ ⟨g, hg, IsSumExistsPred28, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [IsSumExistsPred28]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (PolynomialRingsNs1298 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') = ((k' * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, val_fld_6544, h_step_hyp_51620⟩ := matrix_linear_prop_lem_2154 d.K' (PolynomialRingsNs1298 L l) PolynomialRingsNs988 h_step_hyp_43562 (d.P C) (IsSubmoduleAbsExistsPred80 L ℚ_[l]) t
    (fun u => CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l)
    (l ^ a) (l ^ (h_step_hyp_63324 * β)) (l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2))
    (pow_pos h_lt_hyp_852 a) inf_le_left h_eq_hyp_2414 h_le_hyp_6272 h_le_hyp_13518 h_le_hyp_6208 h_mem_hyp_392
    (hD' n L l a β B δ w t d)
    (fun u hu => matrix_linear_mem_of_submodule_lem_76 L (polynomialRingsDef_1212 l) hu)
    (fun m hm g hg => matrix_linear_mem_lem_1164 L val_fld_1674 m (matrix_linear_le_lem_1122 L (matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hm)).1) g hg)
    h_step_hyp_40428
    (fun S' h_step_hyp_22878 h1 h2 => matrix_linear_ne_zero_lem_790 h_step_hyp_3114 PolynomialRingsNs988 h_step_hyp_43562 S' t s h_le_hyp_6272 h_ne_zero_hyp_1822 hst h_le_hyp_6208 h_step_hyp_22878 hcomm h1 h2)
    h_sum_mem_hyp_58.toFinset (fun y => h_sum_mem_hyp_58.mem_toFinset)
    witt_subspace_eq_lem_3180 h_card_le_hyp_114 h_le_hyp_1842 h_exists_hyp_112
    hrefl hsymm hsep hN1 mvpoly_poly_submodule_exists_lem_6
  have h_step_hyp_55322 : IsLogSumLePred8 ≤ IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_le_hyp_4680, matrix_linear_le_lem_1012 d _ (by omega), h_le_hyp_7066,
    matrix_eq_lem_1488 val_prod_le_lem_4 (pow_le_pow_right₀ val_fld_1682 (Nat.add_le_add_left (Nat.mul_le_mul h_step_hyp_55322 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(val_fld_6544 k hk).1, (val_fld_6544 k hk).2.1,
      fun k' hk' g hg IsSumExistsPred28 h3 => (val_fld_6544 k hk).2.2 k' hk' ⟨g, hg, IsSumExistsPred28, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 ≤ (2 * h_step_hyp_63324 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 = ((2 * h_step_hyp_63324 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_hyp_63324 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_hyp_63324 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 ≤ (2 * h_step_hyp_59890 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 = ((2 * h_step_hyp_59890 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_hyp_59890 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_hyp_59890 + 1) * c ^ 2 * β := by ring
  have matrix_linear_eq_lem_5150 : h_step_hyp_63324 * β + (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 ≤
      (IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β := by
    have e : (IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β =
        IsLogSumLePred8 * β + (h_step_hyp_63324 * β + (2 * h_step_hyp_63324 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_step_hyp_59890 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have deriv_coeff_nat_deg_le_lem_6 : l ^ (h_step_hyp_63324 * β) * l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) ≤
      l ^ ((IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_lt_hyp_852 matrix_linear_eq_lem_5150
  calc V.card * l ^ a ≤ l ^ (h_step_hyp_63324 * β) * l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) * S.card := h_step_hyp_51620
    _ ≤ _ := Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6
end h_step_hyp_59618
end PureShimura.CoreArithmeticNs2568
