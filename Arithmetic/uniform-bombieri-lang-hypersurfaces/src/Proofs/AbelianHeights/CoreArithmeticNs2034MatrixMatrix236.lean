module
public import Proofs.AbelianHeights.CoreArithmeticNs2034LinIndepMatrix

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

open AbcStatement Real Module Matrix Complex
open scoped Classical

namespace AbelianHeightsNs564

noncomputable def matrixMatrixDef_236 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem abelian_heights_ne_zero_lem_26 (Λ : PeriodPair) {v : Fin 2 → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrixMatrixDef_236 Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, matrixMatrixDef_236] using h)
  apply core_arithmetic_eq_lem_15176
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def abelianHeightsDef_394 (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem abelian_heights_eq_lem_924 (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((abelianHeightsDef_394 Λ v : Λ.lattice) : ℂ) = matrixMatrixDef_236 Λ v := by
  simp [abelianHeightsDef_394, matrixMatrixDef_236, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def zmodZmodDef_86 (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem abelian_heights_eq_of_zmod_lem_12 (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    polynomialRingsDef_88 Λ a - matrixMatrixDef_236 Λ m = matrixMatrixDef_236 Λ (zmodZmodDef_86 p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [polynomialRingsDef_88, matrixMatrixDef_236, zmodZmodDef_86]
  field_simp
  push_cast
  ring

theorem abelian_heights_eq_of_zmod_lem_34 {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem abelian_heights_ne_zero_of_zmod_lem {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    zmodZmodDef_86 p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [zmodZmodDef_86, Pi.zero_apply] at hi
  exact (abelian_heights_eq_of_zmod_lem_34 (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem zmod_eq_of_inj_lem_10 (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => zmodZmodDef_86 p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => abelian_heights_eq_of_zmod_lem_34 (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def mvpolyPolyIdealDef (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem witt_subspace_le_lem (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ mvpolyPolyIdealDef Λ v := by
  unfold mvpolyPolyIdealDef; split_ifs <;> positivity

theorem norm_eq_lem_138 (Λ : PeriodPair) {v : Fin 2 → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    mvpolyPolyIdealDef Λ v = ‖matrixMatrixDef_236 Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [mvpolyPolyIdealDef, h1, matrixMatrixDef_236]

theorem abs_sum_eq_lem_20 (Λ : PeriodPair) : Summable (mvpolyPolyIdealDef Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖matrixMatrixDef_236 Λ v‖ ^ (-4 : ℤ) := by
    have := (abelianHeightsDef_394 Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, abelian_heights_eq_lem_924]
  refine Summable.of_nonneg_of_le (witt_subspace_le_lem Λ) (fun v => ?_) hc
  unfold mvpolyPolyIdealDef
  split_ifs
  · simp [matrixMatrixDef_236, _root_.zpow_neg, inv_pow]
  · positivity

theorem inj_prop_of_zmod_lem_6 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (zmodZmodDef_86 p a) := fun m n h =>
  congrArg Prod.snd (zmod_eq_of_inj_lem_10 p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem combinatorics_graph_le_lem_2556 (hS : AbelianHeightsNs574) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : polynomialRingsDef_88 Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (abelianHeightsDef_394 Λ).surjective ⟨_, hz⟩
    have h1 : polynomialRingsDef_88 Λ a - matrixMatrixDef_236 Λ m = 0 := by
      rw [← abelian_heights_eq_lem_924, hm, sub_self]
    rw [abelian_heights_eq_of_zmod_lem_12] at h1
    exact div_ne_zero (abelian_heights_ne_zero_lem_26 Λ (abelian_heights_ne_zero_of_zmod_lem ha m)) hp h1
  have hsum := (abelianHeightsDef_394 Λ).hasSum_iff.mpr (hS Λ _ hz)
  have h_abs_hyp_36 : ∀ m, ‖((fun ω : Λ.lattice => 6 / (polynomialRingsDef_88 Λ a - ω) ^ 4) ∘ abelianHeightsDef_394 Λ) m‖ =
      6 * p ^ 4 * mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) := by
    intro m
    have hL := abelian_heights_ne_zero_lem_26 Λ (abelian_heights_ne_zero_of_zmod_lem ha m)
    simp only [Function.comp, abelian_heights_eq_lem_924]
    rw [abelian_heights_eq_of_zmod_lem_12, norm_eq_lem_138 Λ (abelian_heights_ne_zero_of_zmod_lem ha m)]
    have hn : ‖matrixMatrixDef_236 Λ (zmodZmodDef_86 p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have h_step_hyp_1150 : Summable fun m => 6 * (p : ℝ) ^ 4 * mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) :=
    ((abs_sum_eq_lem_20 Λ).comp_injective (inj_prop_of_zmod_lem_6 p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (polynomialRingsDef_88 Λ a - ω) ^ 4) ∘ abelianHeightsDef_394 Λ) m‖ :=
        norm_tsum_le_tsum_norm (h_step_hyp_1150.congr fun m => (h_abs_hyp_36 m).symm)
    _ = _ := tsum_congr h_abs_hyp_36

theorem combinatorics_graph_prop_of_card_sum_lem_4 (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) ≤ ∑' v, mvpolyPolyIdealDef Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => zmodZmodDef_86 p x.1.1 x.2 := by
    intro x y h
    have := zmod_eq_of_inj_lem_10 p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => mvpolyPolyIdealDef Λ (zmodZmodDef_86 p x.1.1 x.2) :=
    (abs_sum_eq_lem_20 Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m)
      = ∑' x : s × (Fin 2 → ℤ), mvpolyPolyIdealDef Λ (zmodZmodDef_86 p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (abs_sum_eq_lem_20 Λ) (witt_subspace_le_lem Λ) hinj

end AbelianHeightsNs564

open AbelianHeightsNs564 in
theorem abelian_heights_eq_lem_1412 : IsAbelianHeightsEqPred12 := by
  intro h_step_hyp_5028 h_step_hyp_32700 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, mvpolyPolyIdealDef Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((h_step_hyp_5028 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) :=
        Finset.sum_le_sum fun a ha => combinatorics_graph_le_lem_2556 h_step_hyp_32700 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, mvpolyPolyIdealDef Λ (zmodZmodDef_86 p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (combinatorics_graph_prop_of_card_sum_lem_4 p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
