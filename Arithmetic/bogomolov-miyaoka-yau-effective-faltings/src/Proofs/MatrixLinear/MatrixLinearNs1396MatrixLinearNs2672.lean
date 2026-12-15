module
public import Proofs.CombinatoricsGraph.MatrixLinearNs1396SumLe568
public import Proofs.CoreArithmetic.MatrixLinearNs1396CoreArithmeticLePart2

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

def MatrixLinearNs2672 (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : WittSubspaceNs750 K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        ArtinGaloisNs2306 N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem MatrixLinearNs2672.computable_eq_lem_30 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : MatrixLinearNs2672 m d c) : MatrixLinearNs2672 (m + 1) d (G^[18] c) := by
  have hdc := hd
  have matrix_eq_lem_588 := hm
  have hc' := h
  have h_eq_hyp_34 : d ≤ G^[6] c := hG.core_arithmetic_le_lem_78 6 hdc
  have h_le_hyp_12986 : m ≤ G^[6] c := hG.core_arithmetic_le_lem_78 6 matrix_eq_lem_588
  have h_step_hyp_53056 : c ≤ G^[6] c := hG.core_arithmetic_le_lem_78 6 le_rfl
  unfold MatrixLinearNs2672 at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG h_mem_hyp_2074
  have hD := discr_le_lem_8 K
  set D : ℝ := ((discr K).natAbs : ℝ) with h_step_hyp_8568
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, core_arithmetic_eq_zero_lem_46, lam, val_fld_4140, h_val_hyp_300, artin_galois_exists_of_submodule_matrix_lem⟩ := 
    witt_subspace_eq_lem_2520 matrix_linear_eq_lem_3462 K E N M hFG h_mem_hyp_2074 hnt
  obtain ⟨I, I₁, h_step_hyp_14648, hI₁, hnorm, hint⟩ := ideal_eq_lem_76 matrix_linear_eq_lem_3462 K E M f hFG hfM core_arithmetic_eq_zero_lem_46
  obtain ⟨h_step_hyp_15496, h_step_hyp_48842⟩ := 
    witt_subspace_eq_lem_2954 inf_place_eq_lem_18 K E N M f lam I I₁ core_arithmetic_eq_zero_lem_46 val_fld_4140 h_step_hyp_14648 hnorm h_val_hyp_300 artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨N', polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := submodule_abs_exists_lem_2 K E N f
  have h_exp_le_hyp_114 : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton core_arithmetic_eq_zero_lem_46, hE] at h1
    omega
  have h_step_hyp_16470 : (submoduleSubmoduleDef_8 M f).FG := hFG.map _
  have h_eq_hyp_4730 :
      Submodule.span K (submoduleSubmoduleDef_8 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (submoduleSubmoduleDef_8 M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [submoduleSubmoduleDef_8]
    rw [hcoe, Submodule.span_image, h_mem_hyp_2074, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', h_step_hyp_60558, I', C', h_deg_eq_hyp, h_le_hyp_4982, h_le_hyp_274, h_step_hyp_22908⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) h_exp_le_hyp_114 N' (submoduleSubmoduleDef_8 M f) h_step_hyp_16470 h_eq_hyp_4730
  obtain ⟨h_step_hyp_26692, h_norm_lt_hyp_6, h_step_hyp_21976, hint', h_step_hyp_24986, h_step_hyp_804⟩ := h_deg_eq_hyp
  obtain ⟨κ, h_le_hyp_2576, h_le_hyp_3310, h_step_hyp_32752, h_le_hyp_7178⟩ := discr_finrank_le_lem hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at h_le_hyp_7178
  have hcard : Fintype.card ι = m := by
    rw [← h_exp_le_hyp_114, Module.finrank_eq_card_basis b']
  obtain ⟨b, polynomial_rings_eq_lem_496, h_step_hyp_51390, h_step_hyp_49306, h_step_hyp_60170⟩ := submodule_exists_lem_52 K E N M f κ N' b' h_step_hyp_32752 hfM core_arithmetic_eq_zero_lem_46 norm_le_lem_540 h_step_hyp_26692
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a, lam ≤ 8 * Q * C' * h_step_hyp_60558 a := by
    intro a
    have h_step_hyp_40234 : b (some a) ∈ M := h_step_hyp_49306 _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [h_step_hyp_51390 a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => norm_le_lem_540 w (b (some a))
    obtain ⟨w, hw⟩ := witt_subspace_eq_lem_1778 K E N M Q f lam h_le_hyp_7178 hfM h_val_hyp_300 artin_galois_exists_of_submodule_matrix_lem (b (some a)) h_step_hyp_40234 hsn t
    have ht := ht w
    rw [h_step_hyp_51390 a] at ht
    have mvpoly_poly_ideal_exists_lem_42 := (h_step_hyp_24986 a w).2
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have h_le_hyp_15100 : (0 : ℝ) ≤ C' := by linarith
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have h_le_hyp_1762 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_step_hyp_60558 a := by
    intro a w
    have h1 := h_step_hyp_60170 a w
    have h2 := (h_step_hyp_24986 a w).2
    have h3 := h_val_hyp_300 w
    have h4 := polynomial_rings_le_of_mvpoly_poly_lem_152 a
    have hla := h_norm_lt_hyp_6 a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * h_step_hyp_60558 a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * h_step_hyp_60558 a) + κ * (8 * Q * C' * h_step_hyp_60558 a) := by gcongr
      _ = C'' * h_step_hyp_60558 a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at h_step_hyp_15496 h_step_hyp_48842
  subst polynomial_rings_eq_lem_496
  have h_sum_hyp_218 := submodule_sum_eq_lem_8 K E N b N' b' h_step_hyp_60558 lam δ C' C'' polynomial_rings_eq_lem_774 h_step_hyp_51390 h_norm_lt_hyp_6 val_fld_4140 h_le_hyp_15100 (by linarith)
    h_step_hyp_804 h_step_hyp_48842 hlift
  have h_eq_hyp_138 := matrix_linear_eq_lem_13526 K E M b b' I₁ I' h_step_hyp_49306 h_step_hyp_51390 (fun a ha => hint a ((h_step_hyp_14648 a).2 ha)) hint'
  rw [hcard] at h_sum_hyp_218
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_step_hyp_33144
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_le_hyp_10128 : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have val_fld_5610 : 1 ≤ C := le_trans hδ1 h_le_hyp_10128
  have h_step_hyp_25762 : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have h_step_hyp_39392 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_step_hyp_25762 a]
  have h_step_hyp_58638 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_step_hyp_25762 a]
  have hN := N.tensor_liouville_le_lem_6
  have hcs := core_arithmetic_le_lem_5376 hG (i := 6) (h_eq_hyp_3782 := G^[6] c) h_eq_hyp_34 h_le_hyp_12986 le_rfl h_step_hyp_53056
    (Int.natAbs_pos.mpr (discr_ne_zero K)) h_le_hyp_2576 h_le_hyp_3310 h_le_hyp_4982 h_step_hyp_22908
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_step_hyp_60558, I₁ * I', C,
    ⟨h_step_hyp_49306, ?_, ?_, ?_, ?_, ?_⟩, val_fld_5610, ?_, ?_⟩
  · rintro (_ | a)
    · exact val_fld_4140
    · exact h_norm_lt_hyp_6 a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact h_eq_hyp_138
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := h_step_hyp_48842 w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right h_le_hyp_10128 (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := h_val_hyp_300 w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left val_fld_4140.le val_fld_5610
        linarith
    · refine ⟨?_, ?_⟩
      · change h_step_hyp_60558 a / C ≤ N.toFun w (b (some a))
        have h1 := (h_step_hyp_24986 a w).1
        have h2 := polynomial_rings_eq_lem_774 w (b (some a))
        rw [h_step_hyp_51390 a] at h2
        have h3 : h_step_hyp_60558 a / C ≤ h_step_hyp_60558 a / C' :=
          div_le_div_of_nonneg_left (h_norm_lt_hyp_6 a).le (by linarith) (h_step_hyp_39392 a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * h_step_hyp_60558 a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_step_hyp_58638 a) (h_norm_lt_hyp_6 a).le)
  · rintro (_ | a) w s
    · exact (h_sum_hyp_218 w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_step_hyp_60558 a
      have h1 := (h_sum_hyp_218 w s).2 a
      have h2 : C' * N.toFun w s / h_step_hyp_60558 a ≤ C * N.toFun w s / h_step_hyp_60558 a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_hyp_39392 a) (hN w s)) (h_norm_lt_hyp_6 a).le
      linarith
  · have h := hcs.2
    have h_le_hyp_10104 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have h_le_hyp_778 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul h_step_hyp_15496 h_le_hyp_274 h_le_hyp_778 (by positivity)) h
  · have h := hcs.1
    exact h

end Arithmetic2.CurveReduction.MatrixLinearNs1396
