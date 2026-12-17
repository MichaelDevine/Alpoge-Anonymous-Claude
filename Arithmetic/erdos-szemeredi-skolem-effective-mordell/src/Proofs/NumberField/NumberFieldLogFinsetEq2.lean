module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57
import Proofs.NumberField.NumberFieldPlaceFinrankLt7
import Proofs.NumberField.NumberFieldFinrankEq
import Proofs.General.AuxLemmas1002
import Proofs.NumberField.NumberFieldFinrankLogLt3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma aux_eq_lem_14535 (a : K) (i : ℕ) : numberFieldDef_78 (a ^ i) = i * numberFieldDef_78 a := by
  have h := aux_lem_11454 aux_lem_2895 K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma aux_le_lem_8760 {hβ hγ L r : ℕ} (b c : K) (hb : numberFieldDef_78 b ≤ hβ)
    (hc : numberFieldDef_78 c ≤ hγ) (hr : r ≤ L) :
    numberFieldDef_78 (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (aux_lem_31187 aux_lem_2895 K c (b ^ r)).1
  rw [aux_eq_lem_14535] at hmul
  have aux_sym_989 : 0 ≤ numberFieldDef_78 b := (aux_lem_11096 K).2.2.1 b
  have h_step_54832 : (r : ℝ) ≤ L := by exact_mod_cast hr
  have aux_sym_5406 : (r : ℝ) * numberFieldDef_78 b ≤ L * hβ :=
    calc (r : ℝ) * numberFieldDef_78 b ≤ L * numberFieldDef_78 b := mul_le_mul_of_nonneg_right h_step_54832 aux_sym_989
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma sum_le_of_finset_lem_76 {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (h_step_51269 : ∀ j, numberFieldDef_78 (β j) ≤ hβ) (h_step_48130 : ∀ j, numberFieldDef_78 (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    numberFieldDef_78 (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (aux_lem_11096 K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have h_step_8076 : ∑ j ∈ G, numberFieldDef_78 (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => aux_le_lem_8760 (β j) (γ j) (h_step_51269 j) (h_step_48130 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have aux_sym_5417 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_47768 : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc numberFieldDef_78 (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem aux_lem_1702 : numberFieldSumDef_19 := by
  intro K _ _ k L hβ hγ β γ hinj aux_sym_8036 hL h_step_44887 h_step_51269 h_step_48130 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with h_step_39981
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have h_step_14838 : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm aux_sym_5406 => ?_)
    · obtain ⟨j, hj⟩ := h_step_14838 (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (aux_sym_8036 j)
    · obtain ⟨j, hj⟩ := h_step_14838 (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := h_step_14838 (W.equivFin.symm t)
      apply hst
      have aux_sym_5102 : (β j / β i) ^ L = 1 := by
        apply h_step_44887
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact aux_sym_5406
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_8036 i))] at aux_sym_5102
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := h_step_14838 (W.equivFin.symm s)
    simp only [← hj, aux_eq_lem_14535]
    exact mul_le_mul_of_nonneg_left (h_step_51269 j) (Nat.cast_nonneg L)
  · intro s
    have h := sum_le_of_finset_lem_76 β γ h_step_51269 h_step_48130 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have h_step_12338 : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [h_step_12338]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have h_step_23817 : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [h_step_39981, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl h_step_23817,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end aux_sym_5167.AuxNs191.AuxNs380
