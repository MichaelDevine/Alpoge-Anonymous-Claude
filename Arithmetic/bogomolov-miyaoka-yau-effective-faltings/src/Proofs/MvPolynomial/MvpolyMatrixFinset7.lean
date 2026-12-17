import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs5486

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem aux_sym_10705 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  unfold aux_sym_9536 aux_sym_6190 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

theorem aux_sym_6756 {d : ℕ} (X : AuxNs6477 d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.AuxStruct302 s e) :
    X.AuxStruct302 s' e := by
  unfold AuxNs6477.AuxStruct302 at *
  exact ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

theorem aux_lem_12558 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : AuxNs193 s τ O) : AuxNs193 s' τ O := by
  unfold AuxNs193 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => aux_sym_10705 h (hs i), hu⟩

theorem aux_lem_20046 {d : ℕ} (X : AuxNs6477 d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.AuxNs6579 s b S) : X.AuxNs6579 s' b S := by
  unfold AuxNs6477.AuxNs6579 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, aux_lem_12558 h hO, aux_sym_10705 h hl, hbl, hS⟩

theorem aux_ne_zero_lem_1016 {d : ℕ} (X : AuxNs6477 d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem aux_sym_9024 {d : ℕ} (X : AuxNs6477 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem aux_eq_lem_16497 {d : ℕ} (X : AuxNs6477 d) {O : ValuationSubring X.K} (hO : X.aux_sym_8606 O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold AuxNs6477.aux_sym_8606 at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply aux_ne_zero_lem_1016 X i
    simp [AuxNs6477.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem aux_lem_28673 {d : ℕ} (X : AuxNs6477 d) (i : Fin X.n) : aux_sym_9536 2 X.τ (X.τ i) := by
  unfold aux_sym_9536 aux_sym_6190
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (aux_lem_31905 (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (aux_lem_31905 (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (aux_lem_31905 (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem aux_lem_13687 {d s : ℕ} (X : AuxNs6477 d) (hy : X.AuxStruct302 s X.y) : X.AuxStruct302 s X.τ := by
  unfold AuxNs6477.AuxStruct302 at *
  exact ⟨(aux_sym_9024 X).trans hy.1, fun i => aux_sym_10705 (by omega) (aux_lem_28673 X i)⟩

theorem prod_eq_lem_35 {d : ℕ} (X : AuxNs6477 d) : auxDef_13294 X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold auxDef_13294
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem aux_eq_lem_15253 {d : ℕ} (X : AuxNs6477 d) {O : ValuationSubring X.K} (hO : X.aux_sym_8606 O) :
    O.valuation (auxDef_13294 X.D X.τ) = 1 := by
  rw [prod_eq_lem_35, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, aux_eq_lem_16497 X hO i, inv_one]

theorem aux_lem_23429 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (aux_sym_5293 : π ≠ 0)
    (h_step_13317 : O.valuation π ≤ 1) (h_step_21499 : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have h_step_46942 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_step_22640 : ρ ≠ 0 := div_ne_zero ha ha'
  have h_step_36804 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_step_46942, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [h_step_46942, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, h_step_22640, h_step_36804.le, h_step_36804, ?_⟩
    have aux_sym_5406 : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, aux_sym_5293, h_step_13317, h_step_21499 (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end AuxNs5486

open AuxNs5486 in
theorem AuxNs5486 : auxDef_1387 := by
  intro G G' aux_sym_5952 hR s d L m X b O hy hL h_step_3799 hms hb hO
  have hG := aux_sym_5952.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.aux_sym_3857 hk le_rfl).trans ((hG.aux_le_lem_5661 (h_step_3799.trans (hG.aux_sym_582 99 s))).trans
      (by simpa using aux_sym_5952.2 s))
  have key : ∀ k ≤ L, X.auxDef_9850 O L m b ∨ X.AuxNs6579 (G' s) b {f | X.AuxNs2025 m f} ∨
      ∃ u : Fin X.n → X.K, X.AuxStruct302 (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        auxDef_13294 X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * auxDef_13294 X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have aux_sym_6589 := aux_eq_lem_15253 X hO
      refine Or.inr (Or.inr ⟨X.τ, aux_lem_13687 X hy, aux_eq_lem_16497 X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, aux_sym_6589]⟩)
      intro h
      rw [h, map_zero] at aux_sym_6589
      exact zero_ne_one aux_sym_6589
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, aux_sym_5293, h_step_13317, h_step_21499, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.aux_sym_582 k s
      rcases hR (G^[k] s) d m X b O u (aux_sym_6756 X hsk hy) (hms.trans hsk) (aux_sym_10705 hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', h_step_14437, hlt⟩ | hsep
      · left
        unfold AuxNs6477.auxDef_9850
        exact ⟨u, hu1, Or.inl hle⟩
      · have h_step_19278 : auxDef_13294 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := aux_lem_23429 aux_sym_5293 h_step_13317 h_step_21499 hπ h_step_19278 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_step_14437, h_step_19278, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (aux_lem_20046 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, aux_sym_5293, -, h_step_21499, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold AuxNs6477.auxDef_9850
    exact ⟨u, hu1, Or.inr ⟨π, aux_sym_5293, h_step_21499 hL, hπ⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
