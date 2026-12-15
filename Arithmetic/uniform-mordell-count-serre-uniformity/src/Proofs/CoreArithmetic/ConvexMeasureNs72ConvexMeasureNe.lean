module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem convex_measure_ne_lem_50 {X : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    card_abs_prod_le_lem (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using card_le_lem_1186 hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (card_abs_zmod_ne_lem q (V ω)).trans (hb ω)

theorem core_arithmetic_mem_of_zmod_lem_6 {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), card_abs_prod_le_lem fun ω => P (Z ω) a :=
  (convex_measure_eq_lem_6512 hX hi fun z x => P z (x.val + c)).trans (zmod_mem_lem_20 q c fun a => card_abs_prod_le_lem fun ω => P (Z ω) a)

theorem core_arithmetic_mem_of_zmod_lem_2 {E : towerBound → ZMod m} {K : towerBound → ZMod k} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E K)) (hi : Indep (mvpoly_poly_eq_lem_28 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : card_abs_prod_le_lem (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), card_abs_prod_le_lem fun ω => P (Z ω) a :=
  (convex_measure_eq_lem_6512 hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (zmod_mem_lem_14 m k c fun a => card_abs_prod_le_lem fun ω => P (Z ω) a)

theorem convex_measure_eq_lem_3700 (hk : q / m = k) {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) :
    ∃ (E : towerBound → ZMod m) (K : towerBound → ZMod k), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E K) ∧ Indep (mvpoly_poly_eq_lem_28 E K) Z ∧
      card_abs_prod_le_lem (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, h_integrable_hyp_114⟩ := sum_eq_zero_of_submodule_card_lem (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := convex_measure_ne_lem_110 (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := core_arithmetic_mem_of_zmod_lem_6 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := core_arithmetic_mem_of_zmod_lem_2 (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW h_integrable_hyp_114 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((card_abs_le_lem_78 (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => convex_measure_le_lem_3616 _) fun _ => convex_measure_le_lem_142 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (convex_measure_eq_lem_1760 g W ω).1, fun ω => (convex_measure_eq_lem_1760 g W ω).2, hW.convex_measure_eq_lem_1760 g, hg ▸ h_integrable_hyp_114.convex_measure_eq_lem_1760 g, ?_⟩
  exact (convex_measure_eq_zero_lem_322 fun _ => ne_comm).trans_le hτ

theorem abs_le_lem_580 (hm : m ≤ q) {X : towerBound → ZMod q} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X Z) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_lt_hyp_2190, hτ⟩ := convex_measure_eq_lem_3700 (m := m) rfl hX hi
  refine ⟨E, (convex_measure_iff_lem_102.1 hE).1, convex_measure_eq_lem_6492 h_lt_hyp_2190 fun _ _ e => congrArg Prod.fst e,
    convex_measure_le_lem_1426 hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zmod_exists_lem_66 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : towerBound → ZMod q} {Y : towerBound → ZMod r}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) : ∃ (E : towerBound → ZMod Q) (Y' : towerBound → ZMod r) (K : towerBound → ZMod k),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Y') ∧ MatrixLinearNs1134 K ∧ Indep K (mvpoly_poly_eq_lem_28 E Y') ∧
      card_abs_prod_le_lem (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      card_abs_prod_le_lem (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨E, K, h_step_hyp_9670, h_step_hyp_2424, hτ⟩ := convex_measure_eq_lem_3700 hk hX hi
  obtain ⟨hE, hK, h_step_hyp_33482⟩ := convex_measure_iff_lem_102.1 h_step_hyp_9670
  obtain ⟨hY', h_step_hyp_42644⟩ := h_step_hyp_2424.symm.wittSubspaceDef_454 hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := convex_measure_ne_lem_50 (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (convex_measure_eq_lem_5114 h_step_hyp_2424.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    convex_measure_iff_lem_102.2 ⟨hE, hY', (convex_measure_eq_lem_5114 h_step_hyp_42644 fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    convex_measure_eq_lem_5114 (h_step_hyp_42644.convex_measure_eq_lem_18 h_step_hyp_33482).1.symm fun _ _ e => congrArg Prod.swap e,
    (convex_measure_le_lem_1206 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section IsDerivEqZeroPred10
variable {A B Q : ℕ} [NeZero Q] {X : towerBound → ZMod (2 * A + 1)} {Y : towerBound → ZMod (2 * B + 1)}

open Classical in
theorem abs_le_lem_2016 (hk : (2 * A + 1) / Q = k) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |card_abs_prod_le_lem (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := zmod_exists_lem_66 hk h
  have sum_ne_zero_of_abs_lem := (abs_ne_lem_44 _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := core_arithmetic_mem_of_zmod_lem_2 hE (convex_measure_eq_lem_6748 hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, card_abs_prod_le_lem (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [card_abs_prod_le_lem, ha]
  simp only [ind] at law
  rw [law, convex_measure_eq_zero_lem_322 (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at sum_ne_zero_of_abs_lem
  exact (abs_sub_le _ _ _).trans (add_le_add sum_ne_zero_of_abs_lem (abs_le_lem_392 (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem zmod_ne_lem_12 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := zmod_exists_lem_66 hk h
  obtain ⟨E₂, h_step_hyp_29610, hi₂, hτ₂⟩ := abs_le_lem_580 hm hK hi
  obtain ⟨h_eq_hyp_5152, hi₃⟩ := hi₂.wittSubspaceDef_454 h_step_hyp_29610 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', h_exp_le_hyp_114, hi', hτ'⟩ := convex_measure_ne_lem_104 (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) h_eq_hyp_5152
    (convex_measure_eq_lem_5114 hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', h_exp_le_hyp_114, hi', hτ'.trans (add_le_add ((convex_measure_le_lem_1206 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (convex_measure_le_lem_1426 hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem abs_ne_lem_40 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (v : ℤ) : ∃ g : convexMeasureDef_312,
    card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨g, h_le_hyp_11190, h_step_hyp_6388⟩ := combinatorics_graph_eq_lem_4516 hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := convex_measure_ne_lem_50 (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (convex_measure_eq_lem_5114 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, convex_measure_le_lem_1426 hw fun ω e => ?_⟩
  have zmodDef_180 : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun h_le_hyp_11190 ω
  have zmodDef_270 : Y (g.1.symm ω) = Y ω := congrFun h_step_hyp_6388 ω
  simp only [Function.comp, zmodDef_180, zmodDef_270, e]
  ring_nf
end IsDerivEqZeroPred10

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
