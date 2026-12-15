import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V.EffectiveForm

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, witt_subspace_eq_zero_lem_174⟩ := hx
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, witt_subspace_eq_zero_lem_174⟩

private lemma combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma core_arithmetic_le_lem_3756 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have coreArithmeticDef_2274 : id ≤ G := combinatorics_graph_le_lem_1332 hG
  exact Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 2 ≤ 99 by norm_num) s

private lemma core_arithmetic_ne_zero_lem_798 {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma val_le_lem_116 {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : CoreArithmeticNs2252 n)

private lemma core_arithmetic_exists_lem_142 {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.matrix_linear_eq_lem_10600, 0 < Q.wt p) (coeff_ne_zero_of_val_lem : ∃ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p ≠ 0)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ p ∈ Q.matrix_linear_eq_lem_10600, ∃ a, AlgOfSize s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ AlgOfSize s X.τ m ∧ (∃ p ∈ Q.matrix_linear_eq_lem_10600, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p = 0 ∨ ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! IsMvpolyPolyCoeffNeZeroPred log_height_finrank_eq_zero_of_mvpoly_poly_lem using witt_subspace_prop_of_mvpoly_poly_lem_138
  set S := Q.matrix_linear_eq_lem_10600.filter fun p => z.2 p ≠ 0
  have h_nonempty_hyp_44 : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := coeff_ne_zero_of_val_lem
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (IsMvpolyPolyCoeffNeZeroPred p)) h_nonempty_hyp_44
  obtain ⟨h_step_hyp_34338, h_step_hyp_58430⟩ := Finset.mem_filter.1 hp₁
  refine ⟨IsMvpolyPolyCoeffNeZeroPred p₁, core_arithmetic_ne_zero_lem_798 (hw p₁ h_step_hyp_34338) (log_height_finrank_eq_zero_of_mvpoly_poly_lem p₁ h_step_hyp_34338).2 h_step_hyp_58430, (log_height_finrank_eq_zero_of_mvpoly_poly_lem p₁ h_step_hyp_34338).1,
    ⟨p₁, h_step_hyp_34338, (log_height_finrank_eq_zero_of_mvpoly_poly_lem p₁ h_step_hyp_34338).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨IsMvpolyPolyCoeffNeZeroPred p, (log_height_finrank_eq_zero_of_mvpoly_poly_lem p hp).1, (log_height_finrank_eq_zero_of_mvpoly_poly_lem p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem core_arithmetic_eq_lem_7598 : IsWittSubspaceEqPred1284 := by
  classical
  intro G G' h_step_hyp_58680 h_eq_hyp_746 s n Q X x Γ _ v hQ hR
  obtain ⟨_, h_step_hyp_59518, ⟨h_step_hyp_29500, -, hcard, -, -⟩, h_step_hyp_44314⟩ := hR
  have hw : ∀ p ∈ Q.matrix_linear_eq_lem_10600, 0 < Q.wt p := hQ.weights.2.2
  have h_step_hyp_18460 := hQ.point X.K x h_step_hyp_29500
  have hM : ∀ z ∈ Q.forms x, ∃ m : X.K, m ≠ 0 ∧ AlgOfSize s X.τ m ∧ (∃ p ∈ Q.matrix_linear_eq_lem_10600, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p = 0 ∨ ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.core_arithmetic_exists_lem_142 X v s z hw (h_step_hyp_18460.2.2.1 z hz) (h_step_hyp_44314 z hz).2
  choose! M h_eq_hyp_9530 h_step_hyp_11548 h_step_hyp_1886 h_ideal_hyp_4 using hM
  have hfin : (Q.forms x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have h_ne_zero_hyp_318 : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 h_step_hyp_18460.1⟩
  obtain ⟨z₀, h_step_hyp_14094, artin_galois_exists_of_submodule_matrix_lem⟩ := T.exists_min_image (fun z => v (M z)) h_ne_zero_hyp_318
  have hz₀ : z₀ ∈ Q.forms x := hfin.mem_toFinset.1 h_step_hyp_14094
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have h_mem_hyp_1790 : ∀ i, (T.equivFin.symm i).1 ∈ Q.forms x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := h_step_hyp_59518.1 }
  have h_step_hyp_40434 : G (G s) ≤ G' s := (core_arithmetic_le_lem_3756 h_step_hyp_58680.1 s).trans (h_step_hyp_58680.2 s)
  have hsG : s ≤ G' s := (combinatorics_graph_le_lem_1332 h_step_hyp_58680.1 s).trans ((combinatorics_graph_le_lem_1332 h_step_hyp_58680.1 (G s)).trans h_step_hyp_40434)
  refine ⟨M z₀, T.card, c, h_eq_hyp_9530 z₀ hz₀, h_step_hyp_11548 z₀ hz₀, ⟨hTcard, fun i => h_step_hyp_11548 _ (h_mem_hyp_1790 i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨h_eq_hyp_9530 _ (h_mem_hyp_1790 i), artin_galois_exists_of_submodule_matrix_lem _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, h_ideal_hyp_4 z₀ hz₀⟩
  ·
    have matrix_linear_le_lem_250 := h_eq_hyp_746.1 E
    have hinv : AlgOfSize (G s) X.τ (c i)⁻¹ := (matrix_linear_le_lem_250 s (c i) (c i) (h_step_hyp_11548 _ (h_mem_hyp_1790 i)) (h_step_hyp_11548 _ (h_mem_hyp_1790 i))).2.2.2.1
    have ha : AlgOfSize (G s) X.τ (M z₀) := artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 h_step_hyp_58680.1 s) (h_step_hyp_11548 z₀ hz₀)
    have hmul := (matrix_linear_le_lem_250 (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show AlgOfSize (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact artin_galois_prop_lem_3028 h_step_hyp_40434 hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := h_step_hyp_1886 z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have h_ne_zero_hyp_434 : O.valuation (M z) ≠ 0 := by simpa using h_eq_hyp_9530 z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_ne_zero_hyp_434)] at hq
    rw [← hpz]
    exact val_le_lem_116 O (hw p hp).le hq

end Arithmetic2.MilnorWood.Cone
