module
public import Proofs.NumberField.NumberFieldMvpolyMatrixMem2
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2
public import Proofs.NumberField.NumberFieldPlaceMvpoly70
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4389 AuxNs4389.AuxNs5524

private theorem place_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem aux_le_lem_7748 (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem place_finrank_le_of_number_field_lem_15 {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have h_step_37854 : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have aux_sym_7610 : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos h_step_37854
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have h_step_46586 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos h_step_37854 hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul h_step_37854.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [h_step_46586]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (place_of_number_field_lem_2 θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst aux_sym_6653
  have h_step_19137 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem finrank_alg_hom_le_of_number_field_lem_6 {G : ℕ → ℕ} (h_step_34781 : numberFieldSumDef_15 G (auxDef_4561 G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_17734 : Type} [Fintype h_step_17734]
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ) (hD : AuxNs3294.AuxNs4373 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ)
    (hm : ∀ i ∉ T, aux_sym_388 m (aux_sym_6104 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l) (h_step_15263 : x h_step_10021 = algebraMap k F θ)
    (hcov : ∀ i, i = h_step_10021 ∨ ∃ l, i = aux_sym_10735 l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (aux_sym_6589 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (aux_sym_6104 i)) = 0)
    (h_step_37996 : ∀ s, aux_sym_5167.AuxNs3151.AuxNs332 ρ z (fun l => v s (aux_sym_10735 l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν I₀ ≠ 0)
    (aux_sym_2099 : ¬ aux_sym_6190 (G (aux_sym_7037.aux_sym_3567 G m)) fun t : T => x t) :
    logHeight (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν) ≤
      1 / ((aux_sym_7037.aux_sym_3567 G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        auxDef_4561 G (aux_sym_7037.aux_sym_3567 G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.aux_sym_2182 z := by
  classical
  have hr : r + 1 ≤ m := hD.aux_sym_4606.aux_le_lem_9187.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    alg_hom_ne_zero_of_number_field_finset_lem ω hD z o h_step_49849 ho hz T x aux_sym_10735 v h_step_37996 ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    alg_hom_ne_zero_of_number_field_finset_lem ω hD z o h_step_49849 ho hz T x aux_sym_10735 v h_step_37996 ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := place_of_number_field_lem_2 (algebraMap k F θ)
  have h_step_32314 := place_ideal_le_of_number_field_lem_7 (mvpolyMatrixDetDef_38 ω.aux_sym_4606 z o v aux_sym_10735 ν) I₀ hI₀
    (matrixDetDef_2 (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z)) (fun J t => finsetDef_188 T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => aux_le_lem_7748 r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at h_step_32314
  have aux_sym_7917 := place_ideal_le_of_number_field_lem_5 ω z o h_step_49849 ho
    (fun w : FinitePlace F => ∃ t, w (finsetDef_188 T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ aux_sym_7037.aux_sym_3567 G m := by
    unfold aux_sym_7037.aux_sym_3567
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (aux_sym_7037.auxDef_10692 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_step_50144 : Fintype.card (T ⊕ aux_sym_4135 ι T r) ≤ aux_sym_7037.aux_sym_3567 G m := by
    rw [card_eq_lem_34 T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold aux_sym_7037.aux_sym_3567
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (aux_sym_7037.auxDef_10692 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases h_step_34781 (aux_sym_7037.aux_sym_3567 G m) T (aux_sym_4135 ι T r) (aux_sym_6379 T aux_sym_6104 aux_sym_10735 z) h_step_50144
      (fun i => (of_mvpoly_finset_lem_21 T aux_sym_6104 hm aux_sym_10735 z i).mono hsize) F (finsetDef_188 T x z)
      (finsetDef_362 T v aux_sym_10735 z) (of_mvpoly_finset_lem_10 T aux_sym_6104 x hx aux_sym_10735 z hxc v hv1 aux_sym_6589) with hex | hfr
  · exact (aux_sym_2099 hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := finrank_sum_le_of_number_field_lem_5 T x z aux_sym_10735 h_step_10021 hxc hcov hr
  rw [h_step_15263] at hE
  have h_step_42058 := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((aux_sym_7037.aux_sym_3567 G m : ℝ) + 1))
  have hS := place_finrank_le_of_number_field_lem_15 hr hn hgm (algebraMap k F θ)
  linarith

end AuxNs3019.AuxNs3294.AuxNs5524
