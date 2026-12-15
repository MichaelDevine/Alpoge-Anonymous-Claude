import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Polynomial IntermediateField
open scoped NNReal

namespace ArtinGaloisNs870

variable {E : Type} [Field E]

theorem abs_le_lem_2038 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem nat_deg_le_lem_112 (hR : DerivNatDegStruct) (hI : AbelianHeightsNs284) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have val_fld_1682 : l ≤ 1 := abs_le_lem_2038 w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro h_le_hyp_7720 α hα IsPolyCoeffNatDegLePred6
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, IsPolyCoeffNatDegLePred6]
  have matrix_eq_lem_1888 : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots core_arithmetic_eq_zero_lem_46, IsRoot.def, hf, eval_map, ← aeval_def]
  have h_step_hyp_63444 : α ∈ f.roots := (witt_subspace_prop_of_mvpoly_poly_lem_138 α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := IsPolyCoeffNatDegLePred6 ▸ minpoly.natDegree_pos hα
  by_cases h_mem_hyp_3830 : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase h_step_hyp_63444
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem h_step_hyp_63444, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le val_fld_1682 (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact h_mem_hyp_3830 b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le val_fld_1682
    · intro j
      rw [hcons, ← matrix_eq_lem_1888, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at h_mem_hyp_3830
    obtain ⟨b₀, hb₀, h_step_hyp_2494⟩ := h_mem_hyp_3830
    obtain ⟨α', h_step_hyp_59678, artin_galois_exists_of_submodule_matrix_lem⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at h_step_hyp_59678
    have h_ne_hyp_270 : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 h_step_hyp_59678).1
    have h_mem_hyp_3132 : α' ∈ f.roots := Multiset.mem_of_mem_erase h_step_hyp_59678
    have h_step_hyp_37146 : w (α - α') < l * w α := (artin_galois_exists_of_submodule_matrix_lem b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt h_step_hyp_2494
    obtain ⟨a, ha, matrix_linear_ne_zero_lem_686⟩ := hR E w f N α α' core_arithmetic_eq_zero_lem_46 (hfd ▸ h_le_hyp_7720) ((mem_roots core_arithmetic_eq_zero_lem_46).1 h_step_hyp_63444)
      ((mem_roots core_arithmetic_eq_zero_lem_46).1 h_mem_hyp_3132) h_ne_hyp_270.symm
    have h_deriv_ne_zero_hyp_8 : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have h_step_hyp_60572 : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, h_deriv_ne_zero_hyp_8, hpa⟩
    have h_tot_deg_le_hyp_24 : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) h_deriv_ne_zero_hyp_8).trans
        ((natDegree_derivative_le p).trans (by rw [IsPolyCoeffNatDegLePred6]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional h_step_hyp_60572
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have h_integral_eq_hyp : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have h_nat_deg_le_hyp_40 : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank h_step_hyp_60572).le.trans h_tot_deg_le_hyp_24)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) h_integral_eq_hyp rfl)
      exact pow_le_pow_of_le_one zero_le val_fld_1682 (Nat.pow_le_pow_left h_nat_deg_le_hyp_40 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have h_le_hyp_1368 : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [matrix_eq_lem_1888]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have h_step_hyp_10110 : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases h_ne_zero_hyp_1696 : β = 0
      · simp [h_ne_zero_hyp_1696]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ h_ne_zero_hyp_1696 ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem h_step_hyp_63444, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have h_step_hyp_62696 : w (α - α') ≤ w (α - b) := artin_galois_exists_of_submodule_matrix_lem b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (matrix_linear_ne_zero_lem_686.trans h_step_hyp_62696) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le val_fld_1682) (matrix_linear_ne_zero_lem_686.trans h_step_hyp_62696)
      · intro j
        have mvpoly_poly_tot_deg_le_lem_206 : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [h_le_hyp_1368, hβ, ← Multiset.cons_erase h_step_hyp_63444, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [mvpoly_poly_tot_deg_le_lem_206, coeff_map]
        exact hK _
    have h_lt_hyp_2066 : w β < w α := lt_of_mul_lt_mul_left (matrix_linear_ne_zero_lem_686.trans_lt h_step_hyp_37146) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ h_lt_hyp_2066]
    have h_eq_hyp_8248 : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have h_step_hyp_12852 : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have matrix_linear_eq_lem_5150 : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le val_fld_1682 ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel core_arithmetic_eq_lem_3242] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [h_step_hyp_12852]
          exact mul_le_mul (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact h_step_hyp_10110) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) h_eq_hyp_8248
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le val_fld_1682)
      _ = w α := by rw [hwa]; exact max_eq_right h_lt_hyp_2066.le

end ArtinGaloisNs870

theorem artin_galois_le_lem_736 : IsArtinGaloisEqPred540 := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have val_fld_1682 : w (N.factorial : E) ≤ 1 := ArtinGaloisNs870.abs_le_lem_2038 w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le val_fld_1682 (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := ArtinGaloisNs870.nat_deg_le_lem_112 hR hI w D k γ N hk _ hN α hα rfl

end Arithmetic2.Parshin.Val
