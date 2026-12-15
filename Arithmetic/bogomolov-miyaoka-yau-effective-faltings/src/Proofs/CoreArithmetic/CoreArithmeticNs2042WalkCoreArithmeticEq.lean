import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

noncomputable section

open Filter Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem core_arithmetic_eq_lem_11000 (v : V) : combinatoricsGraphDef_16 ε v 1 = v := (hw d V ε v).2.1

private theorem core_arithmetic_eq_lem_20422 (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem convex_measure_eq_of_diff_lem (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem core_arithmetic_eq_lem_24516 (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) : combinatoricsGraphDef_16 ε v (derivDef_8 ε v g) = combinatoricsGraphDef_16 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem core_arithmetic_eq_lem_22622 (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) : derivDef_8 ε v (derivDef_8 ε v g) = derivDef_8 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem core_arithmetic_eq_lem_13220 {v : V} {A : Order.CoreArithmeticNs212 (d + 2)} (hA : combinatoricsGraphDef_16 ε v A = v) : combinatoricsGraphDef_16 ε v A⁻¹ = v := by
  have h := core_arithmetic_eq_lem_20422 hw ε v A A⁻¹
  rwa [mul_inv_cancel, core_arithmetic_eq_lem_11000 hw, hA, eq_comm] at h

private theorem core_arithmetic_eq_lem_10500 {v : V} {B : Order.CoreArithmeticNs212 (d + 2)} (hB : combinatoricsGraphDef_16 ε v B = v) (n : ℤ) :
    combinatoricsGraphDef_16 ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using core_arithmetic_eq_lem_11000 hw ε v
  | succ n ih => rw [zpow_add_one, core_arithmetic_eq_lem_20422 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, core_arithmetic_eq_lem_20422 hw, ih, core_arithmetic_eq_lem_13220 hw ε hB]

private theorem core_arithmetic_eq_lem_16462 {v : V} {A : Order.CoreArithmeticNs212 (d + 2)} (hA : combinatoricsGraphDef_16 ε v A = v) (x : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε v (A⁻¹ * derivDef_8 ε v x * A) = derivDef_8 ε v (A⁻¹ * x * A) := by
  have hA' := core_arithmetic_eq_lem_13220 hw ε hA
  rw [convex_measure_eq_of_diff_lem hw, convex_measure_eq_of_diff_lem hw, core_arithmetic_eq_lem_20422 hw, hA', core_arithmetic_eq_lem_22622 hw, core_arithmetic_eq_lem_24516 hw,
    convex_measure_eq_of_diff_lem hw, convex_measure_eq_of_diff_lem hw, core_arithmetic_eq_lem_20422 hw, hA']

end Walk

private theorem core_arithmetic_eq_lem_6596 (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 .univ ^ n) = (fun u => combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 .univ))^[n] w := by
  induction n with
  | zero => simpa using core_arithmetic_eq_lem_11000 hw ε w
  | succ n ih => rw [pow_succ, core_arithmetic_eq_lem_20422 hw, ih, Function.iterate_succ_apply']

private theorem card_eq_lem_56 (hw : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hε : IsCoreArithmeticExistsPred258 ε) (w : V) :
    combinatoricsGraphDef_16 ε w (coreArithmeticDef_36 .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => combinatoricsGraphDef_16 ε u (coreArithmeticDef_36 .univ)
  have core_arithmetic_le_of_exp_norm_lem : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (core_arithmetic_eq_lem_6596 hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := core_arithmetic_le_of_exp_norm_lem (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := core_arithmetic_le_of_exp_norm_lem w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [core_arithmetic_eq_lem_6596 hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem card_eq_lem_538 (hw : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hε : IsCoreArithmeticExistsPred258 ε) (w : V) (n : ℤ) :
    combinatoricsGraphDef_16 ε w ((coreArithmeticDef_36 .univ ^ Fintype.card V) ^ n) = w :=
  core_arithmetic_eq_lem_10500 hw ε (card_eq_lem_56 hw hε w) n

private theorem card_prop_lem_20 (hw : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hε : IsCoreArithmeticExistsPred258 ε) {v : V}
    {y : Order.CoreArithmeticNs212 (d + 2)} (hy : MatrixLinearNs2764 ε .univ v y) (n : ℤ) :
    MatrixLinearNs2764 ε .univ v (((coreArithmeticDef_36 .univ ^ Fintype.card V) ^ n)⁻¹ * y * (coreArithmeticDef_36 .univ ^ Fintype.card V) ^ n) := by
  set A := (coreArithmeticDef_36 (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : combinatoricsGraphDef_16 ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact card_eq_lem_538 hw hε v (-n)
  have hc : Commute A (coreArithmeticDef_36 .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := core_arithmetic_eq_lem_16462 hw ε hA' (A⁻¹ * y * A)
  have e2 := core_arithmetic_eq_lem_16462 hw ε hA' (coreArithmeticDef_36 .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section h_step_hyp_46158
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem core_arithmetic_eq_lem_9538 (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : coreArithmeticDef_2784 W y x = -coreArithmeticDef_2784 W x y := by
  unfold coreArithmeticDef_2784
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem core_arithmetic_eq_zero_lem_124 (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : coreArithmeticDef_2784 W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold coreArithmeticDef_2784; rw [inv_mul_cancel, h1]; ring

private theorem core_arithmetic_eq_lem_17116 (x y z : Γ) :
    coreArithmeticDef_2784 W x z = coreArithmeticDef_2784 W x y + coreArithmeticDef_2784 W y z - coreArithmeticDef_2784 W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold coreArithmeticDef_2784
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem core_arithmetic_eq_lem_12690 {δ : Γ} (hW : CoreArithmeticStruct516 W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : coreArithmeticDef_2784 W x y = 1) (hyz : coreArithmeticDef_2784 W y z = 1) : coreArithmeticDef_2784 W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [core_arithmetic_eq_zero_lem_124 hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | h_ne_hyp_168
  · rw [core_arithmetic_eq_zero_lem_124 hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [core_arithmetic_eq_lem_9538 hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => h_ne_hyp_168 (mul_left_cancel e))
    have := core_arithmetic_eq_lem_17116 (W := W) x y z
    omega

end h_step_hyp_46158

omit [Fintype V] in
private theorem core_arithmetic_prop_lem_90 (h_step_hyp_41202 : IsCoreArithmeticEqPred12) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hφ : CoreArithmeticNs3616 φ ε ε) {n : ℕ} (hn : 0 < n) (h : ConvexMeasureFixedNs (φ ^ n) ε) :
    ConvexMeasureFixedNs φ ε := by
  intro w g
  have hW := h_step_hyp_41202 d
  let x : ℕ → Order.CoreArithmeticNs212 (d + 2) := fun k => derivDef_8 ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have matrix_linear_le_lem_796 : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show derivDef_8 ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have core_arithmetic_exists_lem_630 : ∀ k, coreArithmeticDef_2784 coreArithmeticDef_330 (x (k + 1)) (x (k + 2)) = coreArithmeticDef_2784 coreArithmeticDef_330 (x k) (x (k + 1)) := by
    intro k
    show coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w ((φ ^ (k + 1)) g)) (derivDef_8 ε w ((φ ^ (k + 1 + 1)) g)) =
      coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε w ((φ ^ k) g)) (derivDef_8 ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show derivDef_8 ε w ((φ ^ n) g) = derivDef_8 ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra coeff_ne_zero_of_val_lem
  have h1 : x 1 ≠ x 0 := by
    show derivDef_8 ε w ((φ ^ 1) g) ≠ derivDef_8 ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((matrix_linear_le_lem_796 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((matrix_linear_le_lem_796 k).1 hk)
  have hconst : ∀ k, coreArithmeticDef_2784 coreArithmeticDef_330 (x k) (x (k + 1)) = coreArithmeticDef_2784 coreArithmeticDef_330 (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [core_arithmetic_exists_lem_630, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, coreArithmeticDef_2784 coreArithmeticDef_330 (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact core_arithmetic_eq_lem_12690 hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, core_arithmetic_eq_zero_lem_124 hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, coreArithmeticDef_2784 coreArithmeticDef_330 (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [core_arithmetic_eq_lem_9538 hW.inv, hs]; rfl
      | succ k ih =>
        exact core_arithmetic_eq_lem_12690 hW (hne1 _) (hne1 _) (hne1 0) (by rw [core_arithmetic_eq_lem_9538 hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, core_arithmetic_eq_zero_lem_124 hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : IsPrimeEqPred8) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
include hc

private theorem core_arithmetic_eq_lem_454 (h : CoreArithmeticNs3616 φ ε ε') : CoreArithmeticNs3616 φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem core_arithmetic_iff_lem_136 (h : CoreArithmeticNs3616 φ ε ε') (h' : CoreArithmeticNs3616 ψ ε' ε'') : CoreArithmeticNs3616 (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem core_arithmetic_iff_lem_928 (h : CoreArithmeticNs3616 φ ε ε') (w : V) (a b : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε' w (φ a) = derivDef_8 ε' w (φ b) ↔ derivDef_8 ε w a = derivDef_8 ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem core_arithmetic_iff_lem_290 (h : CoreArithmeticNs3616 φ ε ε') (w : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    MatrixLinearNs2764 ε' .univ w (φ g) ↔ MatrixLinearNs2764 ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem core_arithmetic_iff_lem_686 (hβ : CoreArithmeticNs3616 ψ ε' ε) : ConvexMeasureFixedNs (ψ * (φ * ψ⁻¹)) ε ↔ ConvexMeasureFixedNs φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (core_arithmetic_iff_lem_928 hc hβ w _ _).1 this
  · intro h w x
    have := (core_arithmetic_iff_lem_928 hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def coreArithmeticDef_1332 (hc : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.CoreArithmeticNs212 (d + 2))) where
  carrier := {φ | CoreArithmeticNs3616 φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := core_arithmetic_iff_lem_136 hc hb ha
  inv_mem' ha := core_arithmetic_eq_lem_454 hc ha

open Classical in
private def mvpolyPolyDef_20 (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.CoreArithmeticNs212 (d + 2)) :=
  if h : ∃ β, CoreArithmeticNs3616 β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem core_arithmetic_prop_lem_3498 {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, CoreArithmeticNs3616 β ε ε₀) :
    CoreArithmeticNs3616 (mvpolyPolyDef_20 ε₀ ε) ε ε₀ := by
  unfold mvpolyPolyDef_20
  split_ifs
  exact h.choose_spec

private theorem combinatorics_graph_prop_of_cont_lem_4 (hc : IsPrimeEqPred8) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (h : ∃ β, CoreArithmeticNs3616 β ε ε₀) (hφ : CoreArithmeticNs3616 φ ε ε') :
    mvpolyPolyDef_20 ε₀ ε' * (φ * (mvpolyPolyDef_20 ε₀ ε)⁻¹) ∈ coreArithmeticDef_1332 hc ε₀ :=
  core_arithmetic_iff_lem_136 hc (core_arithmetic_iff_lem_136 hc (core_arithmetic_eq_lem_454 hc (core_arithmetic_prop_lem_3498 h)) hφ)
    (core_arithmetic_prop_lem_3498 ⟨_, core_arithmetic_iff_lem_136 hc (core_arithmetic_eq_lem_454 hc hφ) (core_arithmetic_prop_lem_3498 h)⟩)

private abbrev CoreArithmeticStruct172 (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.CoreArithmeticNs212 (d + 2) // derivDef_8 ε v t = t ∧ MatrixLinearNs2764 ε .univ v t}

private def coreArithmeticDef_702 (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.CoreArithmeticNs212 (d + 2))
    (hg : MatrixLinearNs2764 ε .univ v g) : CoreArithmeticStruct172 ε v :=
  ⟨derivDef_8 ε v g, core_arithmetic_eq_lem_22622 hw ε v g, fun n => by rw [core_arithmetic_eq_lem_22622 hw]; exact hg n⟩

private def coreArithmeticDef_2006 (hw : IsCombinatoricsGraphMemPred) (hc : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : coreArithmeticDef_1332 hc ε) (t : CoreArithmeticStruct172 ε v) : CoreArithmeticStruct172 ε v :=
  coreArithmeticDef_702 hw ε v (φ.1 t.1) ((core_arithmetic_iff_lem_290 hc φ.2 v t.1).2 t.2.2)

private theorem core_arithmetic_eq_lem_13270 (hw : IsCombinatoricsGraphMemPred) (hc : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : coreArithmeticDef_1332 hc ε) (t : CoreArithmeticStruct172 ε v) :
    coreArithmeticDef_2006 hw hc ε v (φ * ψ) t = coreArithmeticDef_2006 hw hc ε v φ (coreArithmeticDef_2006 hw hc ε v ψ t) := by
  apply Subtype.ext
  show derivDef_8 ε v ((φ.1 * ψ.1) t.1) = derivDef_8 ε v (φ.1 (derivDef_8 ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (core_arithmetic_iff_lem_928 hc φ.2 v _ _).2 (core_arithmetic_eq_lem_22622 hw ε v _).symm

private theorem core_arithmetic_eq_lem_6314 (hw : IsCombinatoricsGraphMemPred) (hc : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : CoreArithmeticStruct172 ε v) : coreArithmeticDef_2006 hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def coreArithmeticDef_2532 (hw : IsCombinatoricsGraphMemPred) (hc : IsPrimeEqPred8) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    coreArithmeticDef_1332 hc ε →* Perm (CoreArithmeticStruct172 ε v) where
  toFun φ :=
    { toFun := coreArithmeticDef_2006 hw hc ε v φ
      invFun := coreArithmeticDef_2006 hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← core_arithmetic_eq_lem_13270, inv_mul_cancel, core_arithmetic_eq_lem_6314]
      right_inv := fun t => by rw [← core_arithmetic_eq_lem_13270, mul_inv_cancel, core_arithmetic_eq_lem_6314] }
  map_one' := Equiv.ext fun t => core_arithmetic_eq_lem_6314 hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => core_arithmetic_eq_lem_13270 hw hc ε v φ ψ t

private theorem core_arithmetic_eq_of_card_lem_8 (hw : IsCombinatoricsGraphMemPred) {ε : Fin (d + 2) → Sym2 V} (hε : IsCoreArithmeticExistsPred258 ε) {v : V}
    {c : CoreArithmeticStruct172 ε v → CoreArithmeticStruct172 ε v → ℝ}
    (hshift : ∀ s t t' : CoreArithmeticStruct172 ε v, t'.1 = derivDef_8 ε v ((coreArithmeticDef_36 .univ ^ Fintype.card V)⁻¹ * t.1 *
      coreArithmeticDef_36 .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : CoreArithmeticStruct172 ε v) (n : ℤ) (t : CoreArithmeticStruct172 ε v)
    (ht : t.1 = derivDef_8 ε v (((coreArithmeticDef_36 .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (coreArithmeticDef_36 .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := coreArithmeticDef_36 (d := d + 2) .univ ^ Fintype.card V
  have hB : combinatoricsGraphDef_16 ε v B = v := card_eq_lem_56 hw hε v
  let u : ℤ → CoreArithmeticStruct172 ε v := fun k => coreArithmeticDef_702 hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (card_prop_lem_20 hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, derivDef_8 ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = derivDef_8 ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = derivDef_8 ε v (B⁻¹ * derivDef_8 ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [core_arithmetic_eq_lem_16462 hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show derivDef_8 ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem core_arithmetic_eq_lem_25594 : IsCoreArithmeticEqPred1046 := by
  intro IsCombinatoricsGraphIffPred16 hoff h_eq_hyp_6708 d V _ _ ε v h_step_hyp_10214 hopen
  have h_step_hyp_41202 := IsCombinatoricsGraphIffPred16.val_fld_6504
  have hw := IsCombinatoricsGraphIffPred16.val_fld_4346
  have hc := IsCombinatoricsGraphIffPred16.val_fld_6370
  have hres := IsCombinatoricsGraphIffPred16.val_fld_2652
  classical
  set H := coreArithmeticDef_1332 hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, h_lin_indep_hyp_34, hshift, hinv⟩ := h_eq_hyp_6708 d V ε v h_step_hyp_10214
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ ConvexMeasureFixedNs φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have det_exists_lem_30 : K ≤ (coreArithmeticDef_2532 hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (coreArithmeticDef_2532 hw hc ε v) det_exists_lem_30
  let t₀ : CoreArithmeticStruct172 ε v := coreArithmeticDef_702 hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := CoreArithmeticStruct172 ε v
    act := MulAction.compHom _ ρ
    c := c
    val_fld_2056 := h_lin_indep_hyp_34
    matrix_eq_lem_1508 := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, CoreArithmeticNs3616 β ε₁ ε) ∧ CoreArithmeticNs3616 φ ε₁ ε₂ then
      ((⟨_, combinatorics_graph_prop_of_cont_lem_4 hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, CoreArithmeticNs3616 β ε₁ ε) ∧ MatrixLinearNs2764 ε₁ .univ v g then
      coreArithmeticDef_702 hw ε v (mvpolyPolyDef_20 ε ε₁ g) ((core_arithmetic_iff_lem_290 hc (core_arithmetic_prop_lem_3498 h.1) v g).2 h.2) else t₀
    witt_subspace_eq_of_mvpoly_poly_lem_350 := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬ConvexMeasureFixedNs φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, prop_fld_236⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => prop_fld_236 (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact core_arithmetic_prop_lem_90 h_step_hyp_41202 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, CoreArithmeticNs3616 β ε₂ ε := ⟨_, core_arithmetic_iff_lem_136 hc (core_arithmetic_eq_lem_454 hc hφ) (core_arithmetic_prop_lem_3498 h₁)⟩
      have h₃ : CoreArithmeticNs3616 (ψ * φ) ε₁ ε₃ := core_arithmetic_iff_lem_136 hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, CoreArithmeticNs3616 β ε₂ ε := ⟨_, core_arithmetic_iff_lem_136 hc (core_arithmetic_eq_lem_454 hc hφ) (core_arithmetic_prop_lem_3498 h₁)⟩
      have hg₂ : MatrixLinearNs2764 ε₂ .univ v (φ g) := (core_arithmetic_iff_lem_290 hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show derivDef_8 ε v ((mvpolyPolyDef_20 ε ε₂ * (φ * (mvpolyPolyDef_20 ε ε₁)⁻¹)) (derivDef_8 ε v (mvpolyPolyDef_20 ε ε₁ g))) =
        derivDef_8 ε v (mvpolyPolyDef_20 ε ε₂ (φ g))
      rw [(core_arithmetic_iff_lem_928 hc (combinatorics_graph_prop_of_cont_lem_4 hc h₁ hφ) v _ _).2 (core_arithmetic_eq_lem_22622 hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact core_arithmetic_iff_lem_686 hc (core_arithmetic_prop_lem_3498 h₁)
    · have hβ := core_arithmetic_prop_lem_3498 h₁
      set β := mvpolyPolyDef_20 ε ε₁
      set B := coreArithmeticDef_36 (d := d + 2) .univ ^ Fintype.card V
      have deriv_coeff_nat_deg_le_lem_6 : coreArithmeticDef_36 (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : MatrixLinearNs2764 ε .univ v (β g) := (core_arithmetic_iff_lem_290 hc hβ v g).2 hg
      have h_step_hyp_61750 : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have h_step_hyp_36784 : MatrixLinearNs2764 ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (core_arithmetic_iff_lem_290 hc hβ v _).1 (by rw [h_step_hyp_61750]; exact card_prop_lem_20 hw h_step_hyp_10214 hy n)
      rw [deriv_coeff_nat_deg_le_lem_6]
      simp only [h₁, hg, h_step_hyp_36784, and_self, ↓reduceDIte]
      refine core_arithmetic_eq_of_card_lem_8 hw h_step_hyp_10214 hshift s _ n _ ?_
      show derivDef_8 ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [h_step_hyp_61750, ← core_arithmetic_eq_lem_16462 hw ε (card_eq_lem_538 hw h_step_hyp_10214 v n)]
      rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
