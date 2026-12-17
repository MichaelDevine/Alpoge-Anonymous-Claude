import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.Metric.ComplexDistFinset
import Proofs.Convex.ConvexComplexDerivLe
import Proofs.General.ExpLogCardLt
import Proofs.Calculus.ComplexDerivDistEq
import Proofs.Calculus.ComplexDerivDistEq3
import Proofs.Calculus.ComplexDerivDistLt
import Proofs.Metric.ComplexDistNorm
import Proofs.Metric.ComplexDistLogEqZero
import Proofs.Finset.LogFinsetCardLe2
import Proofs.Metric.ComplexDistNorm2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs1248

open Metric

set_option maxHeartbeats 400000 in
theorem complex_dist_ne_zero_lem (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_step_3633 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_step_3633 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_step_3633 (aux_sym_153 μ κ * ρ), aux_sym_2685 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_step_3633 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 c r η (ball h_step_3633 (aux_sym_153 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have h_step_41279 := aux_lem_27493 μ
  have hσ2 := aux_le_lem_9744 μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set aux_sym_1100 : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set aux_sym_2312 : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set aux_sym_7990 : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set aux_sym_9284 : ℝ := 100 / sig μ ^ 2 with h_step_17208
  have h_step_34165 : 1 ≤ aux_sym_1100 := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have h_step_16457 : 0 ≤ aux_sym_2312 := by positivity
  have h_step_45533 : 0 ≤ aux_sym_7990 := by positivity
  have h_step_39737 : 0 ≤ aux_sym_9284 := by positivity
  refine ⟨aux_sym_1100 * (1 + aux_sym_2312 + aux_sym_7990 * aux_sym_9284), ?_⟩
  intro ι _ J _ c h_step_3633 ρ r η hp hm hρ h_step_1308 hnz hr h_step_45546 hη h_step_52513
  have hθ : 0 < aux_sym_153 μ κ := aux_lt_lem_492 μ κ hκ
  have h_step_37396 : aux_sym_153 μ κ ≤ 1 / (16 * κ) := aux_sym_1081 μ κ hκ
  have h_step_11842 : aux_sym_153 μ κ ≤ 1 / 16 := h_step_37396.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := aux_sym_153 μ κ with h_step_34178
  have hX := log_le_lem_11 hη h_step_52513
  have hR := aux_le_lem_2087 hr h_step_45546
  set X := Real.log (1 / η) with h_step_47152
  set aux_sym_7689 := r⁻¹ ^ 2 with h_step_2433
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball h_step_3633 (3 * ρ), c a z α = 0
  have h_step_10528 : ∀ a α, P a α → ∀ ζ ∈ ball h_step_3633 (θ * ρ), aux_sym_2685 μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (h_step_1308 a α).resolve_left h
  have aux_sym_6647 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_step_3633 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have h_step_34046 : ball h_step_3633 (θ * ρ) ⊆ ball h_step_3633 (3 * ρ) := ball_subset_ball (by nlinarith)
  have h_step_50947 : ball h_step_3633 (θ * ρ / 2) ⊆ ball h_step_3633 (θ * ρ) := ball_subset_ball (by nlinarith)
  have h_step_1698 : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨aux_sym_3416, h_step_20441, h_step_34878, h_step_37199, h_step_46335⟩ := complex_dist_eq_zero_lem_2 c P μ κ ρ h_step_3633 hρ
    (fun a α h => h_step_10528 a α h h_step_3633 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have h_step_14004 : (aux_sym_3416.card : ℝ) ≤ aux_sym_1100 := by
    refine h_step_37199.trans ?_
    rw [hZc]
    nlinarith
  have aux_sym_8036 : aux_sym_3416.Nonempty := ⟨h_step_3633, h_step_20441⟩
  choose aux_sym_3679 h_step_47709 h_step_48653 using fun u : ℂ => aux_sym_3416.exists_min_image (fun z => ‖u - z‖) aux_sym_8036
  have h_step_12493 : ∀ u ∈ ball h_step_3633 (θ * ρ / 2), u ∉ aux_sym_3416 →
      0 < ‖u - aux_sym_3679 u‖ ∧ ‖u - aux_sym_3679 u‖ < θ * ρ / 2 := by
    intro u hu aux_sym_5944
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => aux_sym_5944 (h ▸ h_step_47709 u)), ?_⟩
    refine lt_of_le_of_lt (h_step_48653 u h_step_3633 h_step_20441) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have aux_sym_7802 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have aux_sym_9303 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have h_step_53245 : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let aux_sym_1749 : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖complexDef_182 (c a) (P a) l ζ‖
  let AuxStruct77 : ℂ → Prop := fun u => ∀ a, aux_sym_8606 (aux_sym_1749 (aux_sym_3679 u) a) Nf L (Real.log ‖u - aux_sym_3679 u‖)
  let Flat : Set ℂ := {u | u ∈ ball h_step_3633 (θ * ρ / 2) ∧ u ∉ aux_sym_3416 ∧ 4 * κ * ‖u - aux_sym_3679 u‖ ≤ η * ρ ∧ AuxStruct77 u}
  let Shell : Set ℂ :=
    {u | u ∈ ball h_step_3633 (θ * ρ / 2) ∧ u ∉ aux_sym_3416 ∧ ¬ (4 * κ * ‖u - aux_sym_3679 u‖ ≤ η * ρ ∧ AuxStruct77 u)}
  have hcov : ball h_step_3633 (θ * ρ / 2) ⊆ ((↑aux_sym_3416 : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases aux_sym_5944 : u ∈ aux_sym_3416
    · exact Or.inl (Or.inl aux_sym_5944)
    by_cases hF : 4 * κ * ‖u - aux_sym_3679 u‖ ≤ η * ρ ∧ AuxStruct77 u
    · exact Or.inl (Or.inr ⟨hu, aux_sym_5944, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, aux_sym_5944, hF⟩
  have aux_sym_6010 : AuxNs2555 c r η (↑aux_sym_3416 : Set ℂ) aux_sym_1100 := by
    refine of_complex_card_lem_2 c r η (K := aux_sym_3416) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact h_step_14004
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : aux_sym_8606 (aux_sym_1749 (aux_sym_3679 u) a) Nf L (Real.log ‖u - aux_sym_3679 u‖) then Classical.choose h else 0
  have aux_sym_10493 : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - aux_sym_3679 u) ^ (kf u a : ℕ) • complexDef_182 (c a) (P a) (kf u a) (aux_sym_3679 u)‖ ≤
        η * (‖complexDef_182 (c a) (P a) (kf u a) (aux_sym_3679 u)‖ * ‖u - aux_sym_3679 u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖complexDef_182 (c a) (P a) (kf u a) (aux_sym_3679 u)‖ := by
    rintro u ⟨hu, aux_sym_5944, h_step_51641, hG⟩ a
    obtain ⟨aux_sym_6653, h_step_36284⟩ := h_step_12493 u hu aux_sym_5944
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖complexDef_182 (c a) (P a) l (aux_sym_3679 u)‖ * ‖u - aux_sym_3679 u‖ ^ (l : ℕ) ≤
          ‖complexDef_182 (c a) (P a) (kf u a) (aux_sym_3679 u)‖ * ‖u - aux_sym_3679 u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [aux_sym_1749, Nf, exp_log_eq_lem_13 _ aux_sym_6653] at this
      exact this
    have h_step_42453 := h_step_34878 _ (h_step_47709 u)
    have h_step_37884 : ‖u - aux_sym_3679 u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨norm_le_of_complex_lem_65 (c a) (P a) μ κ ρ L η (aux_sym_3679 u) u (kf u a) hρ hη aux_sym_9303 hLμ aux_sym_6653 h_step_37884 h_step_51641 hκ
      (fun α hP => h_step_10528 a α hP (aux_sym_3679 u) h_step_42453)
      (fun α hP => aux_sym_6647 a α hP u (h_step_34046 (h_step_50947 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := h_step_1698 a
    obtain ⟨-, -, aux_sym_7933, h_step_17229, h_step_10306, -⟩ := h_step_10528 a α hP (aux_sym_3679 u) h_step_42453
    have aux_sym_4786 : 0 < ‖complexDef_182 (c a) (P a) aux_sym_7933 (aux_sym_3679 u)‖ := by
      refine norm_pos_iff.2 fun h => h_step_10306 ?_
      rw [← eq_of_complex_lem_527 (c a) (P a) aux_sym_7933 (aux_sym_3679 u) α hP, h]
      rfl
    by_cases hlk : (⟨aux_sym_7933, Nat.lt_succ_of_le h_step_17229⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact aux_sym_4786
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖complexDef_182 (c a) (P a) aux_sym_7933 (aux_sym_3679 u)‖ * ‖u - aux_sym_3679 u‖ ^ aux_sym_7933 := by positivity
      by_contra hT
      have : ‖complexDef_182 (c a) (P a) (kf u a) (aux_sym_3679 u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : AuxNs2555 c r η Flat (aux_sym_1100 * aux_sym_2312 * 1) := by
    refine of_complex_finset_lem_4 c r η Flat (fun u => (aux_sym_3679 u, kf u)) (aux_sym_3416 ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨h_step_47709 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul h_step_14004 _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply of_complex_lem_52
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (aux_sym_3679 u, kf u) = (ζ, k)} with he | ⟨u1, hu1, h_step_44642⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at h_step_44642
    let T : ∀ a, J a → ℂ := fun a => complexDef_182 (c a) (P a) (k a) ζ
    have h_step_41466 : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (aux_sym_10493 u1 hu1 a).2
      rw [h_step_44642.1, h_step_44642.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_step_41466 a),
        inv_mul_cancel₀ (h_step_41466 a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_step_41466 a),
        inv_mul_cancel₀ (h_step_41466 a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (aux_sym_10493 u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨aux_sym_6653, -⟩ := h_step_12493 u huF.1 huF.2.1
      rw [huf.1] at aux_sym_6653
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 aux_sym_6653)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h_step_41466 a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (h_step_41466 a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos aux_sym_6653 _) (h_step_41466 a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose aux_sym_5619 aux_sym_4296 using fun (ζ : ℂ) (a : ι) =>
    aux_lem_10508 (Fin (μ + 1)) (aux_sym_1749 ζ a) Nf L (fun i => norm_nonneg _) h_step_53245 (by linarith)
  obtain ⟨aux_sym_7350, hI0, h_step_9314⟩ := finset_card_le_lem_79 (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) h_step_11388
  choose h_step_40852 h_step_14577 h_step_3648 using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    finset_card_le_lem_79 (Real.log 2) (aux_sym_5619 ζ x.1 x.2 - Real.log L) (aux_sym_5619 ζ x.1 x.2 + Real.log L) h_step_11388
  let h_step_19368 : ℂ → Finset ℤ := fun ζ => aux_sym_7350 ∪ Finset.univ.biUnion (h_step_40852 ζ)
  have h_step_7143 : ∀ ζ, ((h_step_19368 ζ).card : ℝ) ≤ aux_sym_7990 * X := by
    intro ζ
    have hA := log_le_lem_843 θ κ ρ η hκ hθ h_step_37396 hρ hη hX
    have hB : ∀ x, ((h_step_40852 ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (h_step_14577 ζ x).trans (log_le_lem_166 μ η L _ hη aux_sym_9303 hL hX)
    have h := finset_card_le_lem_41 aux_sym_7350 (h_step_40852 ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have h_step_21241 : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h_step_256 := mul_le_mul_of_nonneg_right hcard h_step_21241
    show ((aux_sym_7350 ∪ Finset.univ.biUnion (h_step_40852 ζ)).card : ℝ) ≤ aux_sym_7990 * X
    rw [hBc]
    nlinarith
  let aux_sym_5059 : ℂ → ℂ × ℤ := fun u => (aux_sym_3679 u, ⌊Real.log ‖u - aux_sym_3679 u‖ / Real.log 2⌋)
  have cS : AuxNs2555 c r η Shell (aux_sym_1100 * (aux_sym_7990 * X) * (100 / sig μ ^ 2 * aux_sym_7689)) := by
    refine of_complex_finset_lem_4 c r η Shell aux_sym_5059 (aux_sym_3416.biUnion fun ζ => (h_step_19368 ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, aux_sym_5944, hnot⟩
      obtain ⟨aux_sym_6653, h_step_36284⟩ := h_step_12493 u hu aux_sym_5944
      refine Finset.mem_biUnion.2 ⟨aux_sym_3679 u, h_step_47709 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - aux_sym_3679 u‖ ≤ η * ρ
      · have hG : ¬ AuxStruct77 u := fun hG => hnot ⟨hA, hG⟩
        simp only [AuxStruct77, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := aux_sym_4296 (aux_sym_3679 u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          h_step_3648 (aux_sym_3679 u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have h_step_18868 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (h_step_9314 _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log aux_sym_6653 h_step_36284.le
    · have h1 : (aux_sym_3416.biUnion fun ζ => (h_step_19368 ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ aux_sym_3416, (h_step_19368 ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((aux_sym_3416.biUnion fun ζ => (h_step_19368 ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ aux_sym_3416, ((h_step_19368 ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => h_step_7143 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h_step_14004 (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine of_complex_dist_lem_11 c P μ κ ρ r η (Real.exp (ν * Real.log 2)) h_step_3633 ζ aux_sym_3416 aux_sym_3679 _ hρ hθ h_step_11842 hr
        h_step_45546 hη (Real.exp_pos _) h_step_10528 aux_sym_6647 h_step_1698 h_step_46335 h_step_48653 ?_
      rintro u ⟨⟨hu, aux_sym_5944, -⟩, huf⟩
      simp only [aux_sym_5059, Prod.mk.injEq] at huf
      obtain ⟨aux_sym_6653, h_step_36284⟩ := h_step_12493 u hu aux_sym_5944
      have h1 := Int.floor_le (Real.log ‖u - aux_sym_3679 u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - aux_sym_3679 u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 aux_sym_6653 h_step_36284
      rw [le_div_iff₀ h_step_11388] at h1
      rw [div_lt_iff₀ h_step_11388] at h2
      refine ⟨hu, huf.1, ?_, ?_, h_step_36284⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log aux_sym_6653
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log aux_sym_6653).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have aux_sym_3246 := of_complex_lem_377 c r η (of_complex_lem_377 c r η aux_sym_6010 cF) cS
  refine of_complex_lem_774 c r η aux_sym_3246 hcov ?_
  have h_step_20630 : 1 ≤ aux_sym_7689 * X := by nlinarith
  have e1 : aux_sym_1100 + aux_sym_1100 * aux_sym_2312 * 1 + aux_sym_1100 * (aux_sym_7990 * X) * (100 / sig μ ^ 2 * aux_sym_7689) =
      aux_sym_1100 * (1 + aux_sym_2312) + aux_sym_1100 * aux_sym_7990 * aux_sym_9284 * (aux_sym_7689 * X) := by
    rw [h_step_17208]
    ring
  rw [e1]
  have h1 : aux_sym_1100 * (1 + aux_sym_2312) ≤ aux_sym_1100 * (1 + aux_sym_2312) * (aux_sym_7689 * X) :=
    le_mul_of_one_le_right (by positivity) h_step_20630
  calc _ ≤ aux_sym_1100 * (1 + aux_sym_2312) * (aux_sym_7689 * X) + aux_sym_1100 * aux_sym_7990 * aux_sym_9284 * (aux_sym_7689 * X) := by linarith
    _ = aux_sym_1100 * (1 + aux_sym_2312 + aux_sym_7990 * aux_sym_9284) * aux_sym_7689 * X := by ring

end aux_sym_1422.A.AuxNs1248

namespace aux_sym_1422.A

open Metric aux_sym_1422.A.AuxNs1248

theorem aux_lem_9121 : aux_sym_1422.A.aux_sym_5345 := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact complex_dist_ne_zero_lem μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c h_step_3633 ρ r η hp hm hρ h_step_1308 hnz hr h_step_45546 hη h_step_52513
  have hX := log_le_lem_11 hη h_step_52513
  have hR := aux_le_lem_2087 hr h_step_45546
  by_cases hθ : 0 < aux_sym_153 μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases h_step_1308 a α with h | h
      · exact hc (h z hz)
      · exact hκ (h h_step_3633 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have aux_sym_446 : aux_sym_371 c r η (ball h_step_3633 (aux_sym_153 μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine of_complex_lem_774 c r η (of_complex_lem_52 c r η (Or.inl aux_sym_446)) le_rfl ?_
    nlinarith
  · have he : ball h_step_3633 (aux_sym_153 μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have h_step_23956 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine of_complex_lem_774 c r η (of_complex_lem_819 c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end aux_sym_1422.A
