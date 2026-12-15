import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order

local notation "δ" => coreArithmeticDef_36 Finset.univ

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem core_arithmetic_eq_zero_lem_226 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem core_arithmetic_eq_lem_9538 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    coreArithmeticDef_2784 W h g = -coreArithmeticDef_2784 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold coreArithmeticDef_2784
  omega

private theorem core_arithmetic_eq_zero_lem_124 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : coreArithmeticDef_2784 W g g = 0 := by
  unfold coreArithmeticDef_2784
  rw [inv_mul_cancel, core_arithmetic_eq_zero_lem_226 hinv]
  ring

private theorem core_arithmetic_eq_lem_17116 (g h k : Γ) :
    coreArithmeticDef_2784 W g h + coreArithmeticDef_2784 W h k - coreArithmeticDef_2784 W g k = coreArithmeticDef_2784 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold coreArithmeticDef_2784
  rw [e]
  ring

private theorem core_arithmetic_eq_lem_16546 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    coreArithmeticDef_2784 W a⁻¹ (a⁻¹ * b) = -coreArithmeticDef_2784 W a b := by
  unfold coreArithmeticDef_2784
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem combinatorics_graph_eq_lem_4294 {e : Γ} (hC : CoreArithmeticStruct516 W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : coreArithmeticDef_2784 W a b = 1 ∨ coreArithmeticDef_2784 W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [core_arithmetic_eq_lem_9538 hC.inv]
    omega

private theorem core_arithmetic_eq_lem_12690 {e : Γ} (hC : CoreArithmeticStruct516 W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : coreArithmeticDef_2784 W a b = 1) (hbc : coreArithmeticDef_2784 W b c = 1) : coreArithmeticDef_2784 W a c = 1 := by
  have hcyc := core_arithmetic_eq_lem_17116 (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [core_arithmetic_eq_lem_9538 hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [core_arithmetic_eq_zero_lem_124 hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [core_arithmetic_eq_zero_lem_124 hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have core_arithmetic_eq_lem_15176 := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

private theorem core_arithmetic_eq_lem_20422 (hW : IsCombinatoricsGraphMemPred) (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem convex_measure_eq_of_diff_lem (hW : IsCombinatoricsGraphMemPred) (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem core_arithmetic_eq_lem_11000 (hW : IsCombinatoricsGraphMemPred) (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hW d V ε v).2.1

private theorem core_arithmetic_eq_lem_6592 (hW : IsCombinatoricsGraphMemPred) (v : V) : derivDef_8 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem core_arithmetic_eq_lem_24516 (hW : IsCombinatoricsGraphMemPred) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem core_arithmetic_eq_lem_22622 (hW : IsCombinatoricsGraphMemPred) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (derivDef_8 ε v g) = derivDef_8 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem combinatorics_graph_mem_lem_326 (g : Order.CoreArithmeticNs212 (d + 2)) : g ∈ core_arithmetic_prop_lem_12 Finset.univ := by
  unfold core_arithmetic_prop_lem_12
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.CoreArithmeticNs212 (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.CoreArithmeticNs212 (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem core_arithmetic_eq_lem_1404 (hW : IsCombinatoricsGraphMemPred) (u : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε u g) g⁻¹ = u := by
  rw [← core_arithmetic_eq_lem_20422 hW, mul_inv_cancel, core_arithmetic_eq_lem_11000 hW]

private theorem core_arithmetic_eq_lem_16432 (hW : IsCombinatoricsGraphMemPred) (u : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε (combinatoricsGraphDef_16 ε u g) g⁻¹ = (derivDef_8 ε u g)⁻¹ := by
  have h := convex_measure_eq_of_diff_lem hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, core_arithmetic_eq_lem_6592 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem combinatorics_graph_eq_lem_5500 (hW : IsCombinatoricsGraphMemPred) (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (derivDef_8 ε v g * h) = derivDef_8 ε v (g * h) := by
  rw [convex_measure_eq_of_diff_lem hW, convex_measure_eq_of_diff_lem hW v g, core_arithmetic_eq_lem_24516 hW, core_arithmetic_eq_lem_22622 hW]

private theorem combinatorics_graph_eq_lem_4792 (hW : IsCombinatoricsGraphMemPred) {v : V} {g : Order.CoreArithmeticNs212 (d + 2)}
    (hg : combinatoricsGraphDef_16 ε v g = v) (h : Order.CoreArithmeticNs212 (d + 2)) : derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε v h := by
  rw [convex_measure_eq_of_diff_lem hW, hg]

private theorem combinatorics_graph_eq_lem_3396 (hW : IsCombinatoricsGraphMemPred) {v : V} {x : Order.CoreArithmeticNs212 (d + 2)}
    (hx : combinatoricsGraphDef_16 ε v x = v) (y z : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (x * derivDef_8 ε v y * z) = derivDef_8 ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, combinatorics_graph_eq_lem_4792 hW hx, combinatorics_graph_eq_lem_4792 hW hx, combinatorics_graph_eq_lem_5500 hW]

private theorem combinatorics_graph_eq_lem_4140 (hW : IsCombinatoricsGraphMemPred) {v : V} {x y g : Order.CoreArithmeticNs212 (d + 2)}
    (h : derivDef_8 ε v (x * g) = derivDef_8 ε v (y * g)) : derivDef_8 ε v x = derivDef_8 ε v y := by
  have h1 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v x) g = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v y) g := by
    rw [← core_arithmetic_eq_lem_20422 hW, ← core_arithmetic_eq_lem_20422 hW, ← core_arithmetic_eq_lem_24516 hW v (x * g), h, core_arithmetic_eq_lem_24516 hW]
  have hd : combinatoricsGraphDef_16 ε v x = combinatoricsGraphDef_16 ε v y :=
    calc combinatoricsGraphDef_16 ε v x = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v x) g) g⁻¹ := (core_arithmetic_eq_lem_1404 hW _ g).symm
      _ = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v y) g) g⁻¹ := by rw [h1]
      _ = combinatoricsGraphDef_16 ε v y := core_arithmetic_eq_lem_1404 hW _ g
  rw [convex_measure_eq_of_diff_lem hW, convex_measure_eq_of_diff_lem hW, hd] at h
  exact mul_right_cancel h

private theorem combinatorics_graph_iff_lem_432 (hW : IsCombinatoricsGraphMemPred) {v : V} {g : Order.CoreArithmeticNs212 (d + 2)} :
    MatrixLinearNs2764 ε .univ v (derivDef_8 ε v g) ↔ MatrixLinearNs2764 ε .univ v g := by
  simp only [MatrixLinearNs2764, core_arithmetic_eq_lem_22622 hW]

private theorem combinatorics_graph_prop_lem_1658 (hW : IsCombinatoricsGraphMemPred) {v : V} {x : Order.CoreArithmeticNs212 (d + 2)}
    (hx : MatrixLinearNs2764 ε .univ v x) (m : ℤ) : MatrixLinearNs2764 ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply combinatorics_graph_eq_lem_4140 hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem combinatorics_graph_prop_lem_1418 (hW : IsCombinatoricsGraphMemPred) {v : V} {x : Order.CoreArithmeticNs212 (d + 2)}
    (hx : MatrixLinearNs2764 ε .univ v x) {m : ℤ} (hm : combinatoricsGraphDef_16 ε v (δ ^ m) = v) : MatrixLinearNs2764 ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : derivDef_8 ε v (δ ^ n) = derivDef_8 ε v (δ ^ m) * derivDef_8 ε v (δ ^ (n - m)) := by
    rw [← combinatorics_graph_eq_lem_4792 hW hm, ← zpow_add]
    congr 2
    omega
  rw [combinatorics_graph_eq_lem_4792 hW hm, e] at hn
  exact mul_left_cancel hn

private theorem combinatorics_graph_eq_lem_3228 (hW : IsCombinatoricsGraphMemPred) {g : Order.CoreArithmeticNs212 (d + 2)}
    (hg : ∀ u : V, combinatoricsGraphDef_16 ε u g = u) (m : ℤ) (u : V) : combinatoricsGraphDef_16 ε u (g ^ m) = u := by
  have h_le_hyp_8646 : combinatoricsGraphDef_16 ε u g⁻¹ = u := by
    have h := core_arithmetic_eq_lem_1404 hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, core_arithmetic_eq_lem_11000 hW]
  | succ n ih => rw [zpow_add_one, core_arithmetic_eq_lem_20422 hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, core_arithmetic_eq_lem_20422 hW, ih, h_le_hyp_8646]

private theorem card_eq_lem_130 (hW : IsCombinatoricsGraphMemPred) (hR : IsCoreArithmeticExistsPred258 ε) (u : V) :
    combinatoricsGraphDef_16 ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => combinatoricsGraphDef_16 ε w δ
      invFun := fun w => combinatoricsGraphDef_16 ε w δ⁻¹
      left_inv := fun w => core_arithmetic_eq_lem_1404 hW w _
      right_inv := fun w => by simpa using core_arithmetic_eq_lem_1404 hW (ε := ε) w δ⁻¹ }
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (n : ℕ) (w : V), combinatoricsGraphDef_16 ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, core_arithmetic_eq_lem_11000 hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.CoreArithmeticNs212 (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, core_arithmetic_eq_lem_20422 hW, ih, Equiv.Perm.mul_apply]
      rfl
  have h_step_hyp_10712 : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, deriv_coeff_nat_deg_le_lem_6]; rfl⟩
  have h_card_hyp_74 : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq h_step_hyp_10712).trans (Equiv.Set.univ V))
  have artin_galois_exists_of_submodule_matrix_lem : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, h_card_hyp_74]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [artin_galois_exists_of_submodule_matrix_lem])
  rw [deriv_coeff_nat_deg_le_lem_6]
  exact h

private theorem combinatorics_graph_eq_lem_318 (h_step_hyp_44430 : Chain2) {u : V} {h : Order.CoreArithmeticNs212 (d + 2)}
    (hh : MatrixLinearNs2764 ε .univ u h) {m : ℤ} (hm : 0 < m) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u h) (derivDef_8 ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((h_step_hyp_44430 d V ε Finset.univ u).2 h (combinatorics_graph_mem_lem_326 h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem combinatorics_graph_eq_lem_450 (h_step_hyp_44430 : Chain2) {u : V} {h : Order.CoreArithmeticNs212 (d + 2)}
    (hh : MatrixLinearNs2764 ε .univ u h) (g : Order.CoreArithmeticNs212 (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u (δ ^ n * g)) (derivDef_8 ε u h) = 1 :=
  ((h_step_hyp_44430 d V ε Finset.univ u).2 h (combinatorics_graph_mem_lem_326 h) hh).2.2.2.1 g

private theorem combinatorics_graph_eq_lem_2838 (h_step_hyp_44430 : Chain2) {u : V} {g h : Order.CoreArithmeticNs212 (d + 2)}
    (hg : MatrixLinearNs2764 ε .univ u g) (hh : MatrixLinearNs2764 ε .univ u h) (n : ℤ) {w : V} (hw : combinatoricsGraphDef_16 ε w (δ ^ n) = u) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w (δ ^ n * g)) (derivDef_8 ε w (δ ^ n * h)) =
      coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε u g) (derivDef_8 ε u h) :=
  ((h_step_hyp_44430 d V ε Finset.univ u).2 h (combinatorics_graph_mem_lem_326 h) hh).2.2.2.2 g (combinatorics_graph_mem_lem_326 g) hg n w hw

private theorem combinatorics_graph_eq_lem_340 (hW : IsCombinatoricsGraphMemPred) (h_step_hyp_44430 : Chain2)
    (hinv : ∀ g : Order.CoreArithmeticNs212 (d + 2), coreArithmeticDef_330 g⁻¹ = -coreArithmeticDef_330 g) {k : ℤ}
    (hk : ∀ u : V, combinatoricsGraphDef_16 ε u (δ ^ k) = u) {v : V} {a b : Order.CoreArithmeticNs212 (d + 2)}
    (ha : derivDef_8 ε v a = a) (hao : MatrixLinearNs2764 ε .univ v a) (hb : derivDef_8 ε v b = b)
    (hab : ∀ m : ℤ, b ≠ derivDef_8 ε v (a * δ ^ m)) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (a * δ ^ k)) b = coreArithmeticDef_2784 coreArithmeticDef_330 a b := by
  obtain ⟨w, hw⟩ : ∃ w, combinatoricsGraphDef_16 ε v a = w := ⟨_, rfl⟩
  have hk' : combinatoricsGraphDef_16 ε w (δ ^ (-k)) = w := by
    have h := core_arithmetic_eq_lem_1404 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : derivDef_8 ε w (δ ^ (-k)) = (derivDef_8 ε w (δ ^ k))⁻¹ := by
    have h := core_arithmetic_eq_lem_16432 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have h_val_hyp_160 : derivDef_8 ε w a⁻¹ = a⁻¹ := by rw [← hw, core_arithmetic_eq_lem_16432 hW, ha]
  have h_deg_hyp_22 : combinatoricsGraphDef_16 ε w a⁻¹ = v := by rw [← hw, core_arithmetic_eq_lem_1404 hW]
  have hab' : derivDef_8 ε w (a⁻¹ * b) = a⁻¹ * b := by rw [convex_measure_eq_of_diff_lem hW, h_val_hyp_160, h_deg_hyp_22, hb]
  have e1 : (derivDef_8 ε v (a * δ ^ k))⁻¹ = derivDef_8 ε w (δ ^ (-k) * a⁻¹) := by
    rw [combinatorics_graph_eq_lem_4792 hW hk', hneg, h_val_hyp_160, convex_measure_eq_of_diff_lem hW, ha, hw, mul_inv_rev]
  have e2 : (derivDef_8 ε v (a * δ ^ k))⁻¹ * b = derivDef_8 ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, combinatorics_graph_eq_lem_4792 hW hk', combinatorics_graph_eq_lem_4792 hW hk', h_val_hyp_160, hab', mul_assoc]
  have h_le_hyp_1830 : MatrixLinearNs2764 ε .univ w a⁻¹ := by
    intro n hn
    rw [h_val_hyp_160] at hn
    have hd : combinatoricsGraphDef_16 ε w (δ ^ n) = v := by rw [← core_arithmetic_eq_lem_24516 hW w (δ ^ n), ← hn, h_deg_hyp_22]
    have h2 := core_arithmetic_eq_lem_16432 hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have h_step_hyp_43854 : MatrixLinearNs2764 ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [convex_measure_eq_of_diff_lem hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := combinatorics_graph_eq_lem_2838 h_step_hyp_44430 h_le_hyp_1830 h_step_hyp_43854 (-k) hk'
  rw [h_val_hyp_160, hab', core_arithmetic_eq_lem_16546 hinv] at step
  have h3 := core_arithmetic_eq_lem_16546 hinv (derivDef_8 ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem combinatorics_graph_eq_lem_4960 (hW : IsCombinatoricsGraphMemPred) (h_step_hyp_44430 : Chain2) {e : Order.CoreArithmeticNs212 (d + 2)}
    (hC : CoreArithmeticStruct516 coreArithmeticDef_330 e) {k : ℤ} (hk : ∀ u : V, combinatoricsGraphDef_16 ε u (δ ^ k) = u)
    {v : V} {a b : Order.CoreArithmeticNs212 (d + 2)} (ha : derivDef_8 ε v a = a) (hao : MatrixLinearNs2764 ε .univ v a)
    (hb : derivDef_8 ε v b = b) (hbo : MatrixLinearNs2764 ε .univ v b) (hab : coreArithmeticDef_2784 coreArithmeticDef_330 a b = 1) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (a * δ ^ k)) (derivDef_8 ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = derivDef_8 ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = derivDef_8 ε v (b * δ ^ (-m)) := by
          rw [hm, combinatorics_graph_eq_lem_5500 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := combinatorics_graph_eq_lem_318 h_step_hyp_44430 hbo (neg_pos.mpr h)
        rw [hb, ← hba, core_arithmetic_eq_lem_9538 hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [core_arithmetic_eq_zero_lem_124 hC.inv] at hab
        omega
      · exact h
    have h4 := combinatorics_graph_eq_lem_318 h_step_hyp_44430 (combinatorics_graph_prop_lem_1658 hW hao k) hm0
    have e : derivDef_8 ε v (a * δ ^ k * δ ^ m) = derivDef_8 ε v (b * δ ^ k) := by
      rw [hm, combinatorics_graph_eq_lem_5500 hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, derivDef_8 ε v (b * δ ^ k) ≠ derivDef_8 ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply combinatorics_graph_eq_lem_4140 hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ derivDef_8 ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, combinatorics_graph_eq_lem_5500 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [combinatorics_graph_eq_lem_340 hW h_step_hyp_44430 hC.inv hk ha hao (core_arithmetic_eq_lem_22622 hW v _) h1,
      core_arithmetic_eq_lem_9538 hC.inv, combinatorics_graph_eq_lem_340 hW h_step_hyp_44430 hC.inv hk hb hbo ha h2,
      core_arithmetic_eq_lem_9538 hC.inv, neg_neg, hab]

end Walks

private abbrev CoreArithmeticStruct172 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.CoreArithmeticNs212 (d + 2) // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t}

theorem combinatorics_graph_eq_lem_3856 : IsCoreArithmeticEqPred2316 := by
  intro IsCombinatoricsGraphIffPred16 d V _ _ ε v hR
  have h_eq_hyp_2228 := IsCombinatoricsGraphIffPred16.val_fld_5926
  have h_eq_hyp_1710 := IsCombinatoricsGraphIffPred16.val_fld_6504
  have hW := IsCombinatoricsGraphIffPred16.val_fld_4346
  have h_step_hyp_26662 := IsCombinatoricsGraphIffPred16.val_fld_6370
  have h_step_hyp_44430 := IsCombinatoricsGraphIffPred16.chain
  classical
  have hC : CoreArithmeticStruct516 (coreArithmeticDef_330 (d := d + 2)) δ := h_eq_hyp_1710 d
  obtain ⟨k, h_step_hyp_5224⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), combinatoricsGraphDef_16 ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← h_step_hyp_5224, zpow_mul, zpow_natCast]
    exact combinatorics_graph_eq_lem_3228 hW (card_eq_lem_130 hW hR) m u
  have hk : ∀ u : V, combinatoricsGraphDef_16 ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, combinatoricsGraphDef_16 ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have h_lt_hyp_660 : 0 < k := by
    rw [← h_step_hyp_5224]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have coeff_ne_zero_of_val_lem : ∀ t : CoreArithmeticStruct172 ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have h_step_hyp_43090 : IsStrictTotalOrder (CoreArithmeticStruct172 ε v) (fun a b => coreArithmeticDef_2784 coreArithmeticDef_330 a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases combinatorics_graph_eq_lem_4294 hC (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [core_arithmetic_eq_zero_lem_124 hC.inv] at h
        omega
      trans := fun a b c hab hbc => core_arithmetic_eq_lem_12690 hC (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem c) hab hbc }
  let _ : LinearOrder (CoreArithmeticStruct172 ε v) :=
    linearOrderOfSTO (fun a b : CoreArithmeticStruct172 ε v => coreArithmeticDef_2784 coreArithmeticDef_330 a.1 b.1 = 1)
  have hlt : ∀ a b : CoreArithmeticStruct172 ε v, a < b ↔ coreArithmeticDef_2784 coreArithmeticDef_330 a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have h_step_hyp_14474 : ∀ t : CoreArithmeticStruct172 ε v, MatrixLinearNs2764 ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact combinatorics_graph_prop_lem_1418 hW (combinatorics_graph_prop_lem_1658 hW t.2.2 k) (hk' v)
  let schemesCurvesDef_654 : CoreArithmeticStruct172 ε v → CoreArithmeticStruct172 ε v := fun t =>
    ⟨derivDef_8 ε v (δ ^ (-k) * t.1 * δ ^ k), core_arithmetic_eq_lem_22622 hW _ _, (combinatorics_graph_iff_lem_432 hW).mpr (h_step_hyp_14474 t)⟩
  have h_step_hyp_56818 : ∀ t, (schemesCurvesDef_654 t).1 = derivDef_8 ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : CoreArithmeticStruct172 ε v,
      derivDef_8 ε v (δ ^ (-k) * t.1 * δ ^ k) = derivDef_8 ε v (δ ^ (-k) * derivDef_8 ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, combinatorics_graph_eq_lem_4792 hW (hk' v), combinatorics_graph_eq_lem_4792 hW (hk' v), core_arithmetic_eq_lem_22622 hW]
  have h_step_hyp_19428 : StrictMono schemesCurvesDef_654 := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [h_step_hyp_56818, h_step_hyp_56818, hsplit, hsplit, combinatorics_graph_eq_lem_2838 h_step_hyp_44430 ((combinatorics_graph_iff_lem_432 hW).mpr (combinatorics_graph_prop_lem_1658 hW a.2.2 k))
      ((combinatorics_graph_iff_lem_432 hW).mpr (combinatorics_graph_prop_lem_1658 hW b.2.2 k)) (-k) (hk' v), core_arithmetic_eq_lem_22622 hW, core_arithmetic_eq_lem_22622 hW]
    exact combinatorics_graph_eq_lem_4960 hW h_step_hyp_44430 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have h_surj_hyp_24 : Function.Surjective schemesCurvesDef_654 := by
    intro t
    have hoff : MatrixLinearNs2764 ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact combinatorics_graph_prop_lem_1418 hW (combinatorics_graph_prop_lem_1658 hW t.2.2 (-k)) (hk v)
    refine ⟨⟨derivDef_8 ε v (δ ^ k * t.1 * δ ^ (-k)), core_arithmetic_eq_lem_22622 hW _ _, (combinatorics_graph_iff_lem_432 hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show derivDef_8 ε v (δ ^ (-k) * derivDef_8 ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [combinatorics_graph_eq_lem_3396 hW (hk' v)]
    have e : (δ : Order.CoreArithmeticNs212 (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have h_step_hyp_28920 : ∀ (n : ℕ) (t : CoreArithmeticStruct172 ε v),
      (schemesCurvesDef_654^[n] t).1 = derivDef_8 ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_step_hyp_56818, ih, combinatorics_graph_eq_lem_3396 hW (hk' v)]
      congr 1
      push_cast
      group
  have h_eq_hyp_4600 : ∀ s t : CoreArithmeticStruct172 ε v, ∃ n : ℕ, t < schemesCurvesDef_654^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (combinatorics_graph_eq_lem_450 h_step_hyp_44430 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : combinatoricsGraphDef_16 ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : combinatoricsGraphDef_16 ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have h_step_hyp_13004 : MatrixLinearNs2764 ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact combinatorics_graph_prop_lem_1418 hW (combinatorics_graph_prop_lem_1658 hW t.2.2 _) hp
    let t₀ : CoreArithmeticStruct172 ε v := ⟨derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      core_arithmetic_eq_lem_22622 hW _ _, (combinatorics_graph_iff_lem_432 hW).mpr h_step_hyp_13004⟩
    let a : CoreArithmeticStruct172 ε v := ⟨derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1), core_arithmetic_eq_lem_22622 hW _ _,
      (combinatorics_graph_iff_lem_432 hW).mpr (combinatorics_graph_prop_lem_1418 hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos h_lt_hyp_660 (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := combinatorics_graph_eq_lem_318 h_step_hyp_44430 ((combinatorics_graph_iff_lem_432 hW).mpr h_step_hyp_13004) hpos
      rw [core_arithmetic_eq_lem_22622 hW, combinatorics_graph_eq_lem_5500 hW] at h4
      have e : derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.CoreArithmeticNs212 (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← h_step_hyp_5224, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : schemesCurvesDef_654^[n] t₀ = t := by
      apply Subtype.ext
      rw [h_step_hyp_28920]
      show derivDef_8 ε v (δ ^ (k * -(n : ℤ)) * derivDef_8 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [combinatorics_graph_eq_lem_3396 hW hq]
      have e : (δ : Order.CoreArithmeticNs212 (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (h_step_hyp_19428.iterate n) (h1.trans h2)
  let h_step_hyp_62200 : CoreArithmeticStruct172 ε v ≃o CoreArithmeticStruct172 ε v := StrictMono.orderIsoOfSurjective schemesCurvesDef_654 h_step_hyp_19428 h_surj_hyp_24
  obtain ⟨c, hc, hcz, hcg⟩ := h_eq_hyp_2228 (CoreArithmeticStruct172 ε v) h_step_hyp_62200 h_eq_hyp_4600
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = h_step_hyp_62200 t := by
      apply Subtype.ext
      rw [ht]
      show _ = derivDef_8 ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← h_step_hyp_5224, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have polynomial_rings_eq_lem_148 := (h_step_hyp_26662 d V ε).2.1 φ ε hφ
    have h_step_hyp_51180 : ∀ u : CoreArithmeticStruct172 ε v, MatrixLinearNs2764 ε .univ v (derivDef_8 ε v (φ u.1)) := fun u =>
      (combinatorics_graph_iff_lem_432 hW).mpr ((polynomial_rings_eq_lem_148.2.2 v u.1).2.mpr u.2.2)
    let f : CoreArithmeticStruct172 ε v → CoreArithmeticStruct172 ε v := fun u => ⟨derivDef_8 ε v (φ u.1), core_arithmetic_eq_lem_22622 hW _ _, h_step_hyp_51180 u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (φ a.1)) (derivDef_8 ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have h_step_hyp_50470 : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (h_step_hyp_62200 u) = h_step_hyp_62200 (f u) := by
      intro u
      apply Subtype.ext
      show derivDef_8 ε v (φ (derivDef_8 ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        derivDef_8 ε v (δ ^ (-k) * derivDef_8 ε v (φ u.1) * δ ^ k)
      rw [combinatorics_graph_eq_lem_3396 hW (hk' v),
        ((polynomial_rings_eq_lem_148.2.2 v (derivDef_8 ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (core_arithmetic_eq_lem_22622 hW _ _), map_mul, map_mul, h_step_hyp_50470, h_step_hyp_50470]
    have sum_eq_lem_1098 : s' = f s := Subtype.ext hs
    have measurableDef_2 : t' = f t := Subtype.ext ht
    rw [sum_eq_lem_1098, measurableDef_2]
    exact hcg f hf hfz s t

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
