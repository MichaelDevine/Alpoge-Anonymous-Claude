import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (aux_sym_1914)

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma le_of_ennreal_nnreal_lem_7 {Y : Type} {m : ℕ} (R : aux_sym_2191 Y m) (g g' : Y → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : K ≠ ⊤) (h : ∀ x ∈ R.Ω, g x ≤ K * g' x) : R.aux_sym_127 g ≤ K * R.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x x.2.1

private lemma exp_ennreal_le_lem_4 (k : ℕ) (hk : 0 < k) (m : ℕ) (s A t u v : ℝ) (aux_sym_6589 : v = t + m * u)
    (hs0 : 0 ≤ s) (hA : 0 < A) (hs : s ≤ A * Real.exp (k * t)) :
    ENNReal.ofReal (Real.exp (-v)) ≤
      ENNReal.ofReal (A ^ (k : ℝ)⁻¹) * (ENNReal.ofReal s ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp u ^ m)⁻¹) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hk')
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (Real.exp_pos u) m))).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hs', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have aux_sym_5417 : Real.log s ≤ Real.log A + k * t := by
      have := Real.log_le_log hs' hs
      rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have aux_sym_2075 := mul_le_mul_of_nonneg_right aux_sym_5417 (inv_nonneg.2 hk'.le)
    rw [add_mul, mul_comm (k : ℝ) t, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at aux_sym_2075
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hs', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, aux_sym_6589]
    exact Real.exp_le_exp.2 (by linarith)

private lemma lin_indep_complex_mem_of_submodule_lem_2 {Y : Type} [TopologicalSpace Y] {m : ℕ} (R : aux_sym_2191 Y m) (w : Y → ℝ)
    (hS : (Submodule.span ℂ (R.aux_decl_379 w) : Set (Y → ℂ)) = R.aux_decl_379 w)
    [Module.Finite ℂ (Submodule.span ℂ (R.aux_decl_379 w))] :
    ∃ W : Fin (dim (R.aux_decl_379 w)) → Y → ℂ, (∀ i, W i ∈ R.aux_decl_379 w) ∧ LinearIndependent ℂ W := by
  let b := Module.finBasis ℂ (Submodule.span ℂ (R.aux_decl_379 w))
  refine ⟨fun i => (b i : Y → ℂ), fun i => ?_, ?_⟩
  · have h := (b i).2
    rw [← SetLike.mem_coe, hS] at h
    exact h
  · exact b.linearIndependent.map' (Submodule.span ℂ (R.aux_decl_379 w)).subtype (Submodule.ker_subtype _)

private lemma aux_le_lem_9160 {Y : Type} [TopologicalSpace Y] {m r : ℕ} (R : aux_sym_2191 Y m) (w : Y → ℝ) (W : Fin r → Y → ℂ)
    (hW : ∀ i, W i ∈ R.aux_decl_379 w) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ R.Ω, aux_sym_273 W x ≤ A * Real.exp (w x) := by
  choose C hC using fun i => (hW i).2.2
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx => ?_⟩
  calc aux_sym_273 W x = ∑ i, ‖W i x‖ ^ 2 := rfl
    _ ≤ ∑ i, |C i| * Real.exp (w x) := Finset.sum_le_sum fun i _ =>
        (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ (∑ i, |C i| + 1) * Real.exp (w x) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma mem_of_complex_exp_lem_2 {n r k : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (U : aux_sym_2191 X (n + 1)) (π : X' → X) (W : Fin r → X → ℂ) (φ ψ : X → ℝ) (A : ℝ) (hk : 0 < k) (hA : 0 < A)
    (hφ : ∀ x, φ x = ψ x + (2 * n + 4) * U.α x)
    (hW : ∀ x ∈ U.Ω, aux_sym_273 W x ≤ A * Real.exp (k * (ψ x + U.α x))) (F : X' → ℂ)
    (hF : F ∈ (U.pull π).aux_decl_58 ((U.pull π).aux_decl_192 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1))) :
    F ∈ (U.pull π).aux_decl_76 (φ ∘ π) := by
  obtain ⟨h_step_1316, hF0, h_step_6425⟩ := hF
  refine ⟨h_step_1316, hF0, lt_of_le_of_lt (le_of_ennreal_nnreal_lem_7 _ _ _ (ENNReal.ofReal (A ^ (k : ℝ)⁻¹))
    ENNReal.ofReal_ne_top ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_6425)⟩
  intro x hx
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  show ENNReal.ofReal (Real.exp (-φ (π x))) ≤ _
  have h_step_47737 : 1 + aux_sym_1914 (U.p (π x)) = Real.exp (U.α (π x)) :=
    (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (aux_sym_6697 _))).symm
  have h := exp_ennreal_le_lem_4 k hk (2 * (n + 1) + 1) (aux_sym_273 W (π x)) A (ψ (π x) + U.α (π x)) (U.α (π x))
    (φ (π x)) (by rw [hφ]; push_cast; ring) (aux_sym_6697 _) hA (hW _ hx)
  rw [← h_step_47737] at h
  exact h

theorem aux_lem_31025 : AuxNs3336 := by
  intro l aux_sym_7572 diamond n d X X' _ _ U π φ hU hπ hφ
  have h_step_56059 : U.AuxNs627 U.α := Submodule.subset_span (l.aux_sym_11016 (n + 1) X U hU).2.2.2.2.2.2.1
  obtain ⟨ψ, h_step_18716, hψφ⟩ : ∃ ψ : X → ℝ, ψ = φ - (2 * n + 4 : ℝ) • U.α ∧
      ∀ x, φ x = ψ x + (2 * n + 4) * U.α x :=
    ⟨_, rfl, fun x => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  rw [← h_step_18716]
  have hψ : U.AuxNs627 ψ := h_step_18716 ▸ Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ h_step_56059)
  obtain ⟨aux_sym_3375, -, -, -, -, h_step_23337, -⟩ := l.cover (n + 1) X X' U π d hU hπ
  have : Module.Finite ℂ (Submodule.span ℂ ((U.pull π).aux_decl_76 (φ ∘ π))) :=
    ((l.fld_1041 (n + 1) X' (U.pull π) aux_sym_3375).2 _ (h_step_23337 φ hφ)).1
  have key : ∀ c, c < U.aux_sym_10069 ψ → (d : ℝ) * c ≤ (n + 1).factorial * dim ((U.pull π).aux_decl_76 (φ ∘ π)) := by
    intro c hc
    obtain ⟨k, h_step_48542, aux_sym_6640⟩ :=
      (((aux_sym_7572 n X U ψ c hU hψ).2 hc 1 one_pos).and_eventually (eventually_ge_atTop 1)).exists
    have hk : 0 < k := aux_sym_6640
    have aux_sym_3163 : U.AuxNs627 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ h_step_56059))
    have : Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) :=
      ((l.fld_1041 (n + 1) X U hU).2 _ aux_sym_3163).2.1
    obtain ⟨W, h_step_676, h_step_45479⟩ := lin_indep_complex_mem_of_submodule_lem_2 U ((k : ℝ) • (ψ + (1 : ℝ) • U.α))
      ((l.mass (n + 1) X U hU).2.2.1 _)
    have h_step_44534 : LinearIndependent ℂ fun i => U.Ω.indicator (W i) := by
      have h : (fun i => U.Ω.indicator (W i)) = W := by
        funext i x
        by_cases hx : x ∈ U.Ω
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, (h_step_676 i).2.1 x hx]
      rw [h]
      exact h_step_45479
    obtain ⟨s, F, hds, h_step_4494, h_step_35926⟩ :=
      diamond (n + 1) k _ d X X' U π W hU hπ hk (fun i => (h_step_676 i).1) h_step_44534
    obtain ⟨A, hA, h_step_32225⟩ := aux_le_lem_9160 U ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) W h_step_676
    have h_step_45355 : ∀ x ∈ U.Ω, aux_sym_273 W x ≤ A * Real.exp (k * (ψ x + U.α x)) := fun x hx => by
      have h := h_step_32225 x hx
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul] using h
    have h_step_14135 : ∀ j, F j ∈ (U.pull π).aux_decl_76 (φ ∘ π) := fun j =>
      mem_of_complex_exp_lem_2 U π W φ ψ A hk hA hψφ h_step_45355 (F j) (h_step_35926 j)
    have h_step_33768 : s ≤ dim ((U.pull π).aux_decl_76 (φ ∘ π)) := by
      have h1 := finrank_span_eq_card h_step_4494
      rw [Fintype.card_fin] at h1
      rw [← h1]
      exact Submodule.finrank_mono (Submodule.span_mono (range_subset_iff.2 h_step_14135))
    have h_step_17142 : (0 : ℝ) < (k : ℝ) ^ (n + 1) := by positivity
    have h1 : (d : ℝ) * dim (U.aux_decl_379 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) ≤ (k : ℝ) ^ (n + 1) * s := by
      exact_mod_cast hds
    have h2 : (s : ℝ) ≤ dim ((U.pull π).aux_decl_76 (φ ∘ π)) := by exact_mod_cast h_step_33768
    have h3 : c * (k : ℝ) ^ (n + 1) ≤
        (n + 1).factorial * (dim (U.aux_decl_379 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ) := by exact_mod_cast h_step_48542
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have aux_sym_706 : (0 : ℝ) ≤ (n + 1).factorial := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ h_step_17142
    calc (d : ℝ) * c * (k : ℝ) ^ (n + 1) = d * (c * (k : ℝ) ^ (n + 1)) := by ring
      _ ≤ d * ((n + 1).factorial * (dim (U.aux_decl_379 ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 aux_sym_6653
      _ = (n + 1).factorial * (d * dim (U.aux_decl_379 ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) := by ring
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * s) := mul_le_mul_of_nonneg_left h1 aux_sym_706
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * dim ((U.pull π).aux_decl_76 (φ ∘ π))) := by gcongr
      _ = (n + 1).factorial * dim ((U.pull π).aux_decl_76 (φ ∘ π)) * (k : ℝ) ^ (n + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hd : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h | h
    · rw [← h, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    · exact h
  have hq : ((n + 1).factorial * (dim ((U.pull π).aux_decl_76 (φ ∘ π)) : ℝ)) / d < U.aux_sym_10069 ψ :=
    (div_lt_iff₀ hd).2 (by linarith)
  obtain ⟨c, hc1, aux_sym_514⟩ := exists_between hq
  have h1 := (div_lt_iff₀ hd).1 hc1
  have h2 := key c aux_sym_514
  linarith

end aux_sym_5167.aux_sym_7962.aux_sym_116
