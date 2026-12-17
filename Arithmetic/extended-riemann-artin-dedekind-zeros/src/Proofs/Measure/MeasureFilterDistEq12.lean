module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureZmodPrimeEq25
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

section Helpers

variable {w : aux_sym_9833.AuxNs1686}

private lemma dist_eq_lem_14 (p : w.A.M.F) : aux_sym_2804 p = dist p 0 := by
  rw [← dist_eq_lem_127 (0 : w.A.M.F) p, aux_sym_3680, dist_comm]

private lemma finset_eq_zero_lem_5 : H (aux_sym_9859 (∅ : Finset aux_sym_247)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset aux_sym_247)) → Fin (AuxClass.size (n : aux_sym_247))),
      (aux_sym_297 fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = 1 := by
    intro c
    have : (fun ω => aux_sym_9859 (∅ : Finset aux_sym_247) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [aux_sym_297]
  simp [hs]

private lemma aux_lem_12466 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : w.A.M.F) := aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 Z

private lemma eq_zero_of_nnreal_lem_47 (θ : ℝ≥0) : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (0 : w.A.M.F)) = 0 := by
  have hB : (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)).Is (aux_sym_9859 (∅ : Finset aux_sym_247)) := by
    rw [aux_sym_1069.iff_of_finset_lem_31]
    ext a b
    unfold aux_sym_4249.aux_sym_3124
    exact Iff.rfl
  rw [aux_eq_lem_11924 hB (aux_lem_12466 _) θ]
  have hneg : aux_sym_2804 (finsetDef_215 w.A.toAuxStruct53 (∅ : Finset aux_sym_247)) = 0 := by
    have h2 := (eq_of_finset_lem_109 (W := w.A.toAuxStruct53) (∅ : Finset aux_sym_247)).2
    rw [finset_eq_zero_lem_5] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247)) = finsetDef_215 w.A.toAuxStruct53 ∅ := by
    simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]
  refine le_antisymm ?_ (aux_sym_6881 _)
  calc aux_sym_2804 (aux_decl_921 (aux_sym_9859 ∅) (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 ∅)))
      ≤ aux_sym_2804 (0 ⊞₂ θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) := Lift.aux_le_lem_8409 _ _
    _ ≤ aux_sym_2804 (0 : w.A.M.F) + aux_sym_2804 (θ • aux_sym_788.aux_sym_191 w.A.toAuxStruct53 (aux_sym_788.aux_decl_51 (∅ : Finset aux_sym_247))) :=
        aux_sym_4249.aux_sym_1256.AuxNs423.aux_le_lem_3726 _ _
    _ = 0 := by rw [aux_eq_zero_lem_2150, aux_eq_lem_14871, hB', hneg]; simp

private lemma le_of_nnreal_lem_192 (θ : ℝ≥0) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {u : w.A.M.F} (hu : aux_sym_34 Z u) :
    aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ u) ≤ aux_sym_2804 u := by
  have h1 := dist_le_of_nnreal_lem_42 (W := w.A.toAuxStruct53) (hu.aux_lem_32935 aux_sym_5944) ((aux_lem_12466 (w := w) Z).aux_lem_32935 aux_sym_5944) θ
  have h2 := dist_triangle (aux_sym_23 w.A.toAuxStruct53 θ u) (aux_sym_23 w.A.toAuxStruct53 θ 0) 0
  rw [dist_eq_lem_14, dist_eq_lem_14]
  rw [← dist_eq_lem_14 (aux_sym_23 w.A.toAuxStruct53 θ 0), eq_zero_of_nnreal_lem_47] at h2
  rw [← dist_eq_lem_14 u] at h1 ⊢
  linarith

private lemma aux_lem_1008 (R : ℝ) (hR : 0 ≤ R) : aux_sym_740 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [aux_sym_6440.aux_sym_8603, show -R ≤ 0 by linarith]
  · intro a ha
    simp [aux_sym_6440.aux_sym_8603, show ¬ a ≤ 0 by intro h; linarith]

private lemma aux_lem_11541 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma eq_zero_of_finset_lem_28 {σ : Type} (s : Finset σ) : aux_sym_4518 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_3680]

private lemma sum_le_lem_402 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  have h := dist_sum_le_of_finset_lem_2 s u (fun _ => (0 : w.A.M.F))
  rw [eq_zero_of_finset_lem_28] at h
  rw [dist_eq_lem_14]
  simpa [← dist_eq_lem_14] using h

private lemma le_of_nnreal_lem_141 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : AuxNs269 → AuxStruct302 w Γ)
    {F : ℝ} (hz : ∀ v (X : aux_sym_1797 → Γ), AuxNs2909 X → aux_sym_2804 ((z v).Y X) ≤ F) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((nnrealDef_221 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i)))
      (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => AuxNs207.aux_sym_256) (4 * F + 2 / ϖ) := by
    refine AuxNs207.aux_sym_7087.aux_sym_5632 aux_sym_11033 aux_lem_11541 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (aux_sym_4323 (aux_sym_1160 i) • (z (aux_sym_1160 i)).Y Y) 0 ≤ 4 * F
    rw [← dist_eq_lem_14, aux_eq_lem_14871]
    have hc : (aux_sym_4323 (aux_sym_1160 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [aux_sym_4323, aux_sym_1160] <;> norm_num
    have hF := hz (aux_sym_1160 i) Y hY
    have h0 := aux_sym_6881 ((z (aux_sym_1160 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (aux_sym_4323 (aux_sym_1160 i))]
  have h2 : AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Γ)) AuxNs207.aux_sym_256
      (2 * 0 + 22 / ϖ) := by
    refine AuxNs207.of_nnreal_lem_450 aux_sym_11033 aux_lem_11541 (by norm_num) hϖ AuxNs207.aux_sym_256 (fun Y hY => ?_)
    exact ⟨0, aux_lem_1008 _ (by positivity), by simp [AuxNs207.aux_sym_256]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show aux_sym_2804 ((3 : ℝ≥0) • (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R _).Y X) ≤ _
  rw [aux_eq_lem_14871, dist_eq_lem_14]
  have aux_sym_7858 := dist_triangle ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i))).Y X)
    ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun _ => (AuxNs207.aux_sym_256 : AuxStruct302 w Γ)).Y X) 0
  have : (AuxNs207.aux_sym_256 : AuxStruct302 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma aux_lem_7158 {Γ Δ : Type} {X : aux_sym_1797 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma log_card_le_lem_88 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((auxDef_66 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show aux_sym_2804 (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) ≤ _
  refine (sum_le_lem_402 _ _).trans ?_
  have hi : ∀ i, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := aux_lem_7158 hX.1 (fun x => auxDef_10052 v i (T x))
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 hl]
    apply Real.sqrt_le_sqrt
    rw [← AuxNs2909.H hX]
    exact aux_le_lem_9674 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma card_le_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 : ℝ} (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (h0 : 0 ≤ aux_sym_2776) :
    (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (2 * aux_sym_2776 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊aux_sym_2776⌋ with hM
  have hmem : ∀ x α, finsetDef_400 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (h_step_15686 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(finsetDef_400 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨finsetDef_400 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have aux_sym_7333 : 0 ≤ M := Int.floor_nonneg.mpr h0
  have h_step_7053 : (M : ℝ) ≤ aux_sym_2776 := Int.floor_le aux_sym_2776
  have hcard : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by simp [AuxStruct196]
  rw [hcard] at hc
  calc (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * aux_sym_2776 + 1) ^ (κ * (m + 1)) := by
        have h_step_47355 : (0 : ℝ) ≤ M := by exact_mod_cast aux_sym_7333
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

theorem log_nnreal_le_lem_38 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R) ∧ AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R) * aux_sym_7357.aux_decl_302 sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 aux_sym_5417 R hR1 h_step_2433
  by_cases hX : ∃ X : aux_sym_1797 → aux_sym_8954 𝓔 N, AuxNs2909 X
  · obtain ⟨X, h_step_45997⟩ := hX
    rw [AuxNs207.aux_eq_lem_14495 _ X h_step_45997]
    refine ⟨aux_sym_6881 _, ?_⟩
    have hT := sc.aux_sym_5686
    have hΘ := hS.aux_sym_1209
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.aux_sym_7415.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h_step_3055 : (40 : ℝ) ≤ ϖ := by
      rw [hS.exp_fld_16]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
      nlinarith
    have h_step_2318 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have h_step_9480 : 1 ≤ κ := by
      rw [hS.fld_690]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have h_step_12408 : 0 ≤ aux_sym_2776 :=
      le_trans (abs_nonneg _) (h_step_15686 (X (Classical.arbitrary aux_sym_1797)) (⟨0, h_step_9480⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
    have h_step_11388 : Real.log (2 * aux_sym_2776 + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt aux_sym_2776 1 with h1 | h1
      · have : Real.log (2 * aux_sym_2776 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * aux_sym_2776 + 1) ≤ Real.log 3 + Real.log aux_sym_2776 := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have h_step_43623 : (0 : ℝ) < Fintype.card (aux_sym_8954 𝓔 N) := by
      have : Nonempty (aux_sym_8954 𝓔 N) := ⟨X (Classical.arbitrary aux_sym_1797)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := card_le_of_finset_lem_6 𝓔 hinj h_step_15686 h_step_12408
      have h1 : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * aux_sym_2776 + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log h_step_43623 hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * aux_sym_2776 + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * aux_sym_2776 + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_step_11388 h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 Y → aux_sym_2804 ((auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (log_card_le_lem_88 v (finsetDef_400 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := le_of_nnreal_lem_141 h_step_2318 R (fun v => auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) hF X h_step_45997
    have h_step_26491 : aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ≤ aux_sym_2804 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).Y X) :=
      le_of_nnreal_lem_192 _ h_step_45997.1 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).fix X h_step_45997)
    have hb : aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have h_step_43846 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : aux_sym_2804 ((aux_sym_10576 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have h_step_7507 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have aux_sym_5406 := hS.fld_748
    have aux_sym_4786 : 0 < sc.T := by linarith
    have h_step_23845 : 0 ≤ Θ := by linarith
    have h_step_2030 : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) aux_sym_5406 (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have h_step_1806 : aux_sym_7357.aux_decl_302 sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold aux_sym_7357.aux_decl_302
      rw [Real.rpow_neg aux_sym_4786.le]
    have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
      unfold aux_sym_7357.aux_decl_302
      positivity
    calc aux_sym_2804 ((aux_sym_2578 (w := w) 𝓔 N ϖ R).Y X) * aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ 4 * aux_sym_7357.aux_decl_302 sc 6 :=
          mul_le_mul_of_nonneg_right hb h_step_45179
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * aux_sym_7357.aux_decl_302 sc 6 := mul_le_mul_of_nonneg_right h_step_2030 h_step_45179
      _ = 1 := by rw [h_step_1806, mul_inv_cancel₀ (by positivity)]
  · simp [AuxNs207.aux_sym_1607, hX]

end aux_sym_10207.Filter
