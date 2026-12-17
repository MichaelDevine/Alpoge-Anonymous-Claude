module
public import Proofs.NumberField.NumberFieldFinrankLinIndep2
public import Proofs.NumberField.NumberFieldPlaceLinIndepLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem place_lem_9 {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => placeISupDef v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => placeISupDef v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (le_of_place_lem_13 v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem le_of_place_lem_42 {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      placeISupDef_2 w (Fin.cons 1 l : Fin (m + 1) → F) ≤ placeISupDef_2 w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      placeISupDef v (Fin.cons 1 l : Fin (m + 1) → F) ≤ placeISupDef v (Fin.cons 1 α : Fin (k + 1) → F)) :
    aux_sym_9179 l ≤ aux_sym_9179 α := by
  have hR : auxDef_2074 (Fin.cons 1 l : Fin (m + 1) → F) ≤ auxDef_2074 (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold auxDef_2074
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (le_of_place_lem_15 w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (le_of_place_lem_15 w l)) (hI w) _)
    · exact finprod_le_finprod₀ (place_lem_9 l)
        (fun v => zero_le_one.trans (le_of_place_lem_13 v l))
        (place_lem_9 α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (le_of_place_lem_13 v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (le_of_place_lem_15 w α)) _
  unfold aux_sym_9179 aux_decl_372
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (aux_le_lem_1062 l)) hR) (Nat.cast_nonneg _)

theorem i_sup_le_lem_7 (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (auxDef_6441 α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have aux_sym_3753 : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using aux_sym_3753
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [auxDef_6441])
    · by_cases hj : j = i
      · subst hj
        simpa [auxDef_6441] using hm.trans aux_sym_3753
      · simpa [auxDef_6441, Pi.single_apply, hj] using h0.trans aux_sym_3753

theorem aux_le_lem_5678 {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem aux_le_lem_6609 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    aux_sym_9179 (auxDef_6441 α i.succ) ≤ aux_sym_9179 α := by
  refine le_of_place_lem_42 _ _ (fun w => ?_) (fun v => ?_)
  · exact i_sup_le_lem_7 (fun y => w y) (by simp) (aux_le_lem_5678 w) (by simp) α i
  · exact i_sup_le_lem_7 (fun y => v y) (by simp) (aux_le_lem_5678 v) (by simp) α i

theorem aux_le_lem_3870 {n : ℕ} (α : Fin n → F) : aux_sym_2782 (auxDef_6441 α) ≤ aux_sym_9179 α := by
  unfold aux_sym_2782
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : auxDef_6441 α 0 = Pi.single 0 1 := by simp [auxDef_6441]
    rw [h0, aux_lem_13828]
    exact aux_le_lem_3861 α
  · exact aux_le_lem_6609 α i

theorem aux_le_lem_8141 {n : ℕ} (α : Fin n → F) : aux_sym_7731 (auxDef_6441 α) ≤ logDef_125 α := by
  unfold aux_sym_7731 logDef_125
  linarith [aux_le_lem_3870 α]

theorem lin_indep_lem_73 {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => auxDef_6441 α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * auxDef_6441 α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [auxDef_6441, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [auxDef_6441, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem complex_sum_of_ring_hom_lem_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (auxDef_6441 α 0 j) * (ringHomDef_106 σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [auxDef_6441, ringHomDef_106]

theorem complex_sum_of_ring_hom_lem (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (auxDef_6441 α i.succ j) * (ringHomDef_106 σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (auxDef_6441 α i.succ j.succ) *
      (ringHomDef_106 σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [auxDef_6441, ringHomDef_106]
    · intro j _ hj
      simp [auxDef_6441, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [auxDef_6441, ringHomDef_106, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem complex_norm_eq_of_ring_hom_lem (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (auxDef_6441 α (id i) j) *
        (ringHomDef_106 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, auxDef_2491 (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [complex_sum_of_ring_hom_lem_2, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [complex_sum_of_ring_hom_lem, Complex.norm_real, Real.norm_eq_abs, auxDef_2491]

theorem aux_lem_18981 : numberFieldLinIndepRingHomDef := fun _ _ _ _ α σ q =>
  ⟨lin_indep_lem_73 α, aux_le_lem_8141 α, complex_norm_eq_of_ring_hom_lem σ α q⟩

end aux_sym_5167.AuxNs191.AuxNs380
