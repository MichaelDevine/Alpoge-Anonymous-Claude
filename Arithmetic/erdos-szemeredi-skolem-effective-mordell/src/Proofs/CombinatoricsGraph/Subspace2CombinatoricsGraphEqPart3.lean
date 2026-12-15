module

public import Proofs.ArtinGalois.Subspace2FinrankStruct34
import Proofs.WittSubspace.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2LogHeightEq
import Proofs.AbelianHeights.Subspace2FinrankLt16

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma combinatorics_graph_eq_lem_5548 (a : K) (i : ℕ) : wittSubspaceDef_416 (a ^ i) = i * wittSubspaceDef_416 a := by
  have h := log_height_eq_lem_18 abelian_heights_eq_lem_248 K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma combinatorics_graph_le_lem_2526 {hβ hγ L r : ℕ} (b c : K) (hb : wittSubspaceDef_416 b ≤ hβ)
    (hc : wittSubspaceDef_416 c ≤ hγ) (hr : r ≤ L) :
    wittSubspaceDef_416 (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K c (b ^ r)).1
  rw [combinatorics_graph_eq_lem_5548] at hmul
  have polynomial_rings_eq_lem_496 : 0 ≤ wittSubspaceDef_416 b := (witt_subspace_eq_lem_1154 K).2.2.1 b
  have h_finrank_lt_hyp_32 : (r : ℝ) ≤ L := by exact_mod_cast hr
  have deriv_coeff_nat_deg_le_lem_6 : (r : ℝ) * wittSubspaceDef_416 b ≤ L * hβ :=
    calc (r : ℝ) * wittSubspaceDef_416 b ≤ L * wittSubspaceDef_416 b := mul_le_mul_of_nonneg_right h_finrank_lt_hyp_32 polynomial_rings_eq_lem_496
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma sum_le_lem_1024 {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (h_step_hyp_57952 : ∀ j, wittSubspaceDef_416 (β j) ≤ hβ) (h_step_hyp_54354 : ∀ j, wittSubspaceDef_416 (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    wittSubspaceDef_416 (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (witt_subspace_eq_lem_1154 K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have h_le_hyp_2206 : ∑ j ∈ G, wittSubspaceDef_416 (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => combinatorics_graph_le_lem_2526 (β j) (γ j) (h_step_hyp_57952 j) (h_step_hyp_54354 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_hyp_482 : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc wittSubspaceDef_416 (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem combinatorics_graph_eq_lem_264 : InjStruct70 := by
  intro K _ _ k L hβ hγ β γ hinj coeff_ne_zero_of_val_lem hL h_step_hyp_50694 h_step_hyp_57952 h_step_hyp_54354 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with h_mem_hyp_3096
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have h_submodule_mem_hyp_26 : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm deriv_coeff_nat_deg_le_lem_6 => ?_)
    · obtain ⟨j, hj⟩ := h_submodule_mem_hyp_26 (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (coeff_ne_zero_of_val_lem j)
    · obtain ⟨j, hj⟩ := h_submodule_mem_hyp_26 (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := h_submodule_mem_hyp_26 (W.equivFin.symm t)
      apply hst
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : (β j / β i) ^ L = 1 := by
        apply h_step_hyp_50694
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact deriv_coeff_nat_deg_le_lem_6
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem i))] at witt_subspace_prop_of_mvpoly_poly_lem_138
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := h_submodule_mem_hyp_26 (W.equivFin.symm s)
    simp only [← hj, combinatorics_graph_eq_lem_5548]
    exact mul_le_mul_of_nonneg_left (h_step_hyp_57952 j) (Nat.cast_nonneg L)
  · intro s
    have h := sum_le_lem_1024 β γ h_step_hyp_57952 h_step_hyp_54354 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have h_abs_hyp_36 : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [h_abs_hyp_36]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have h_step_hyp_26934 : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [h_mem_hyp_3096, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl h_step_hyp_26934,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end Arithmetic2.Roth.Subspace2
