module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def zmodDef_296 (n' : ℕ) (ℓ : ℕ → towerBound → ℤ) (j : ℕ) : towerBound → (Fin (n' - j) → ℤ) := fun ω i => ℓ (j + i) ω

def zmodDef_8 (j m : ℕ) : (Fin j → ZMod m) × ZMod m ≃ (Fin (j + 1) → ZMod m) where
  toFun p := Fin.snoc (α := fun _ => ZMod m) p.1 p.2
  invFun g := (Fin.init g, g (Fin.last j))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv g := by simp [Fin.snoc_init_self]

theorem core_arithmetic_prop_lem_2322 {n' : ℕ} {ℓ : ℕ → towerBound → ℤ} {j : ℕ} (hj : j < n') :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (ℓ j) (zmodDef_296 n' ℓ (j + 1))) (zmodDef_296 n' ℓ j) := by
  intro ω ω' h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [zmodDef_296, Nat.add_zero] at h0
  refine Prod.ext h0 (funext fun i => ?_)
  have h3 := congrFun h ⟨(i : ℕ) + 1, by omega⟩
  simp only [zmodDef_296] at h3 ⊢
  rwa [show j + ((i : ℕ) + 1) = j + 1 + i by omega] at h3

theorem zmod_eq_lem_1072 {Q : ℕ} [NeZero Q] (Y : towerBound → ZMod Q) : IsConvexMeasureEqPred184 Y (core_arithmetic_iff_lem_206 Y) := by
  intro ω ω' h
  simp only [core_arithmetic_iff_lem_206, Nat.cast_inj] at h
  exact ZMod.val_injective Q h

theorem core_arithmetic_ne_of_zmod_lem_4 (n' m : ℕ) [NeZero m] (ℓ : ℕ → towerBound → ℤ) (ε : ℕ → ℝ)
    (hY : ∀ j < n', ∃ (Q : ℕ) (_ : NeZero Q) (Y : towerBound → ZMod Q), MatrixLinearNs1134 Y ∧ ℓ j = core_arithmetic_iff_lem_206 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n', Indep (ℓ j) (zmodDef_296 n' ℓ (j + 1))) :
    ∃ G : towerBound → (Fin n' → ZMod m), MatrixLinearNs1134 G ∧ ∀ j : Fin n', card_abs_prod_le_lem (fun ω => G ω j ≠ matrixLinearDef_666 m (ℓ j) ω) ≤ ε j := by
  have hloc : ∀ j ≤ n', Loc (zmodDef_296 n' ℓ j) := by
    intro j hj
    exact Loc.coreArithmeticDef_34 fun i => (hI (j + i) (by omega)).1
  suffices h : ∀ j ≤ n', ∃ G : towerBound → (Fin j → ZMod m), MatrixLinearNs1134 G ∧ Indep G (zmodDef_296 n' ℓ j) ∧
      ∀ i : Fin j, card_abs_prod_le_lem (fun ω => G ω i ≠ matrixLinearDef_666 m (ℓ i) ω) ≤ ε i by
    obtain ⟨G, hG, -, he⟩ := h n' le_rfl
    exact ⟨G, hG, he⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ i => i.elim0, ⟨ConvexMeasureNs72.measurable_abs_eq_lem_2 _, fun c => ?_⟩, ?_, fun i => i.elim0⟩
    · rw [show Fintype.card (Fin 0 → ZMod m) = 1 by simp]
      rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1278 fun ω => Subsingleton.elim _ _]
      norm_num
    · exact (ConvexMeasureNs72.convex_measure_eq_lem_6748 (hloc 0 (Nat.zero_le _))).symm.mono (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ _ h => h)
  | succ j ih =>
    intro hj
    obtain ⟨G, h_det_hyp_70, h_step_hyp_31806, h_step_hyp_26470⟩ := ih (by omega)
    obtain ⟨Q, hQ, Y, h_mem_hyp_1758, hℓ, hε⟩ := hY j (by omega)
    haveI := hQ
    have h1 : Indep G (mvpoly_poly_eq_lem_28 (ℓ j) (zmodDef_296 n' ℓ (j + 1))) :=
      h_step_hyp_31806.mono (fun _ _ h => h) (core_arithmetic_prop_lem_2322 (by omega))
    obtain ⟨h2, h3⟩ := Indep.convex_measure_eq_lem_18 h1 (hI j (by omega))
    have h_step_hyp_37156 : IsConvexMeasureEqPred184 Y (ℓ j) := by rw [hℓ]; exact zmod_eq_lem_1072 Y
    have h4 : Indep Y (mvpoly_poly_eq_lem_28 G (zmodDef_296 n' ℓ (j + 1))) := h3.mono h_step_hyp_37156 (fun _ _ h => h)
    obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_le_hyp_11748⟩ : ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E (mvpoly_poly_eq_lem_28 G (zmodDef_296 n' ℓ (j + 1))) ∧
        card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (ℓ j) ω) ≤ ε j := by
      by_cases h_le_hyp_11174 : m ≤ Q
      · obtain ⟨E, MatrixLinearNs972, hu, hi, hp⟩ := supp_abs_exists_lem h_le_hyp_11174 h_mem_hyp_1758 h4
        refine ⟨E, (convex_measure_iff_lem_102.mp hu).1, hi.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h), ?_⟩
        refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_) (le_trans hp hε)
        intro heq
        apply hω
        show E ω = ((ℓ j ω : ℤ) : ZMod m)
        rw [hℓ, heq]
        simp [core_arithmetic_iff_lem_206]
      · obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m) h4.2.1
        refine ⟨E, h_step_hyp_57612, h_lt_hyp_2190, le_trans (ConvexMeasureNs72.convex_measure_le_lem_142 _) ?_⟩
        have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
        have : (1 : ℝ) ≤ m / Q := by
          rw [le_div_iff₀ h_lt_hyp_742, one_mul]
          exact_mod_cast (le_of_lt (not_le.mp h_le_hyp_11174))
        linarith
    have hGE : Indep G E := (h_lt_hyp_2190.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)).symm
    refine ⟨fun ω => zmodDef_8 j m (G ω, E ω), ?_, ?_, ?_⟩
    · exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.mpr ⟨h_det_hyp_70, h_step_hyp_57612, hGE⟩) (zmodDef_8 j m)
    · have h5 : Indep G (zmodDef_296 n' ℓ (j + 1)) := h2.mono (fun ω ω' h => congrArg Prod.fst h) (fun _ _ h => h)
      obtain ⟨core_arithmetic_eq_lem_23628, -⟩ := Indep.convex_measure_eq_lem_18 h_lt_hyp_2190 h5
      refine core_arithmetic_eq_lem_23628.mono (fun ω ω' h => ?_) (fun _ _ h => h)
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [zmodDef_8, Fin.snoc_last] using h_le_hyp_11748
      · simpa [zmodDef_8, Fin.snoc_castSucc] using h_step_hyp_26470 i
end AnalyticZeroFree
