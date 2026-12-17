import Mathlib
import Proofs.Calculus.ComplexDerivDist4
import Proofs.Metric.ComplexDistFinset
import Proofs.Polynomial.PolyComplexDistEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs6252

open Polynomial Metric aux_sym_1422.A.AuxNs1248

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def aux_sym_2422 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖complexDef_572 K g (w a α) l i‖

def aux_sym_1448 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  polyComplexSumDef_3 (fun i => complexDef_572 K g (w a α) l i)

def aux_sym_926 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (aux_sym_1448 K g w x.1 x.2.1 x.2.2).roots.toFinset)

def aux_sym_6166 (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def aux_sym_1631 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖aux_sym_2758 u‖ ≤ 1 ∧
    (∀ a, aux_sym_8606 (aux_sym_2422 K g w a) (aux_sym_6166 K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ aux_sym_926 K g w, 1 ≤ ‖u - z‖}

theorem aux_lem_26104 {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((aux_sym_6166 K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((aux_sym_6166 K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖aux_sym_2758 u‖ ^ (l : ℕ) ≤ b k * ‖aux_sym_2758 u‖ ^ (k : ℕ) := by
  intro l hl
  rw [norm_eq_lem_101, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [aux_sym_6166] using h l hl

theorem sum_eq_of_complex_lem_85 {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    aux_decl_56 K g v u = ∑ l : Fin (K + 1), aux_sym_2758 u ^ (l : ℕ) * ∑ i, complexDef_572 K g v l i * u ^ (i : ℕ) := by
  unfold aux_decl_56 complexSumDef_63
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complex_eq_lem_716]
  ring

theorem log_card_of_complex_lem (aux_sym_1810 : aux_sym_8648) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L aux_sym_9258 Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (h_step_25833 : 0 ≤ η) (aux_sym_2854 : 4 ≤ L) (h_step_20556 : 0 ≤ aux_sym_9258) (hY : 1 ≤ Y)
    (aux_sym_5952 : ∀ a, Fintype.card (J a) ≤ m)
    (h_step_17536 : (aux_sym_9258 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖aux_sym_2758 u‖ ≤ 1 / 4 → ‖complexSumDef_57 g (w a α) u - aux_decl_56 K g (w a α) u‖ ≤
      aux_sym_9258 * ‖complexDef_572 K g (w a α)‖ * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (aux_sym_8036 : ∀ a, ∃ α, complexDef_572 K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ AuxNs14, c a u α = complexSumDef_57 g (w a α) u) :
    AuxNs2555 c r η (aux_sym_1631 K g w L Y) ((aux_sym_926 K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have h_step_41279 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h_step_15457 : (0 : ℂ) ∈ aux_sym_926 K g w := by unfold aux_sym_926; exact Finset.mem_insert_self _ _
  have h_step_46011 : ∀ a α l, ∀ z ∈ (aux_sym_1448 K g w a α l).roots, z ∈ aux_sym_926 K g w := by
    intro a α l z hz
    unfold aux_sym_926
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have aux_sym_2099 : ∀ u : ℂ, ∃ z ∈ aux_sym_926 K g w, ∀ z' ∈ aux_sym_926 K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (aux_sym_926 K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, h_step_15457⟩
  choose aux_sym_7081 h_step_9658 h_step_3178 using aux_sym_2099
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : aux_sym_8606 (aux_sym_2422 K g w a) (aux_sym_6166 K) L (-2 * Real.pi * u.im) then h.choose else 0
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h_step_38305, h_step_44530, h_step_46754⟩ := finset_card_le_lem_79 (Real.log 2) 0 (Real.log (Y + 1)) h_step_11388
  have aux_sym_989 : ∀ a l, 0 ≤ aux_sym_2422 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_step_6697 : ∀ u ∈ aux_sym_1631 K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have h_step_46829 : ∀ u ∈ aux_sym_1631 K g w L Y, 1 ≤ ‖u - aux_sym_7081 u‖ ∧ ‖u - aux_sym_7081 u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (h_step_9658 u), (h_step_3178 u 0 h_step_15457).trans (by simpa using h_step_6697 u hu)⟩
  have hq : ∀ u ∈ aux_sym_1631 K g w L Y, 0 < ‖aux_sym_2758 u‖ ∧ ‖aux_sym_2758 u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖aux_sym_2758 u‖ := by rw [norm_eq_lem_101]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ aux_sym_1631 K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * aux_sym_2422 K g w a l * ‖aux_sym_2758 u‖ ^ (l : ℕ) ≤ aux_sym_2422 K g w a (kf u a) * ‖aux_sym_2758 u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact aux_lem_26104 _ L u _ h.choose_spec
  have h_step_41952 : ∀ u ∈ aux_sym_1631 K g w L Y, ∀ a, 0 < aux_sym_2422 K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := aux_sym_8036 a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < aux_sym_2422 K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖complexDef_572 K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖complexDef_572 K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * aux_sym_2422 K g w a l * ‖aux_sym_2758 u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < aux_sym_2422 K g w a (kf u a) * ‖aux_sym_2758 u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ aux_sym_926 K g w, 1 ≤ ‖u0 - z‖) →
      aux_sym_2422 K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (aux_sym_1448 K g w a α k).eval u0)‖)) := by
    intro a k u0 h_step_54295
    have h_step_12338 : ∀ α i, ‖complexDef_572 K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (aux_sym_1448 K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (aux_sym_1448 K g w a α k).coeff i = complexDef_572 K g (w a α) k i := coeff_eq_of_complex_lem_9 _ i
      rw [← hc']
      refine (poly_norm_le_of_complex_lem_14 _ u0 (fun z hz => h_step_54295 z (h_step_46011 a α k z hz)) _).trans ?_
      have hd : (aux_sym_1448 K g w a α k).natDegree ≤ δ := poly_le_of_complex_lem_4 _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (aux_sym_1448 K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (aux_sym_1448 K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have aux_sym_7858 : ‖(aux_sym_1448 K g w a α k).eval u0‖ ≤ ‖(fun α => (aux_sym_1448 K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (aux_sym_1448 K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (aux_sym_1448 K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (aux_sym_1448 K g w a α k).natDegree * ‖(aux_sym_1448 K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(aux_sym_1448 K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold aux_sym_2422
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => h_step_12338 α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine of_complex_finset_lem_4 c r η _ (fun u => (aux_sym_7081 u, ⌊Real.log ‖u - aux_sym_7081 u‖ / Real.log 2⌋, kf u))
    (aux_sym_926 K g w ×ˢ h_step_38305 ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨aux_sym_1538, aux_sym_5488⟩ := h_step_46829 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h_step_9658 u, h_step_46754 _ (Real.log_nonneg aux_sym_1538) (Real.log_le_log (by linarith) aux_sym_5488)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at h_step_44530
    push_cast
    have : (0 : ℝ) ≤ (aux_sym_926 K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((aux_sym_926 K g w).card : ℝ) * ((h_step_38305.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (aux_sym_926 K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, aux_sym_4640⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have h_step_23817 : ∀ u ∈ {u | u ∈ aux_sym_1631 K g w L Y ∧
        (aux_sym_7081 u, ⌊Real.log ‖u - aux_sym_7081 u‖ / Real.log 2⌋, kf u) = (ζ, n, aux_sym_4640)},
        u ∈ aux_sym_1631 K g w L Y ∧ aux_sym_7081 u = ζ ∧ kf u = aux_sym_4640 ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have aux_sym_1538 := (h_step_46829 u hu).1
      have aux_sym_4142 : 0 < ‖u - aux_sym_7081 u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - aux_sym_7081 u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - aux_sym_7081 u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ h_step_11388] at hfl
      rw [div_lt_iff₀ h_step_11388] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log aux_sym_4142]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log aux_sym_4142]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have h_step_54295 : ∀ u ∈ {u | u ∈ aux_sym_1631 K g w L Y ∧
        (aux_sym_7081 u, ⌊Real.log ‖u - aux_sym_7081 u‖ / Real.log 2⌋, kf u) = (ζ, n, aux_sym_4640)},
        ∀ a α, ∀ z ∈ (aux_sym_1448 K g w a α (aux_sym_4640 a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, h_step_23650, -⟩ := h_step_23817 u hu
      rw [← hz'] at h_step_23650
      exact h_step_23650.trans (h_step_3178 u z (h_step_46011 a α _ z hz))
    apply aux_sym_1810 ι J c (fun a z α => (aux_sym_1448 K g w a α (aux_sym_4640 a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) h_step_41279 hr0 h_step_25833
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (h_step_23817 u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := h_step_23817 u0 hu0
      have aux_sym_8976 := hFn a (aux_sym_4640 a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have aux_sym_6233 := h_step_41952 u0 hH a
        rw [hk] at aux_sym_6233
        have h_step_51736 : (fun α => (aux_sym_1448 K g w a α (aux_sym_4640 a)).eval u0) = 0 := h0
        rw [h_step_51736, norm_zero] at aux_sym_8976
        simp at aux_sym_8976
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (norm_eval_le_of_poly_lem (aux_sym_1448 K g w a α (aux_sym_4640 a)) (poly_le_of_complex_lem_4 _) u0 z h
          (fun ρ' h_step_39170 => h_step_54295 u0 hu0 a α ρ' h_step_39170) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (aux_sym_1448 K g w a α (aux_sym_4640 a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := h_step_23817 u hu
      obtain ⟨h_step_8519, -, -, -⟩ := h_step_23817 u0 hu0
      have aux_sym_8976 := hFn a (aux_sym_4640 a) u0 h_step_8519.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(aux_sym_2758 u ^ (aux_sym_4640 a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (aux_subset_lem_185 hH.1), aux_sym_1448, eval_sum_eq_of_complex_lem_7]
      have h_step_52168 := hkf u hH a
      rw [hk] at h_step_52168
      have hest := aux_sym_6827 (complexDef_572 K g (w a α)) (aux_sym_2422 K g w a) (aux_sym_4640 a) L aux_sym_9258 (aux_sym_2758 u) u (complexSumDef_57 g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖complexDef_572 K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) h_step_20556 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 h_step_52168
        (by rw [← sum_eq_of_complex_lem_85]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (aux_sym_1448 K g w a α (aux_sym_4640 a)).eval u0)‖ with hX
      have h_step_54353 : 0 ≤ X := norm_nonneg _
      have h_step_33477 : ∀ v ∈ aux_sym_1631 K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v aux_sym_6589 =>
        pow_le_pow_left₀ (by positivity) (by linarith [h_step_6697 v aux_sym_6589]) δ
      have h_step_14704 : 0 < L := by linarith
      rw [div_le_iff₀ h_step_14704]
      have h_step_23733 := aux_sym_989 a (aux_sym_4640 a)
      have h_step_7295 : aux_sym_2422 K g w a (aux_sym_4640 a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine aux_sym_8976.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast aux_sym_5952 a
        have := h_step_33477 u0 h_step_8519
        gcongr
      have aux_sym_5406 : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [aux_sym_5406] at h_step_17536
      have hK0 : (0 : ℝ) ≤ aux_sym_9258 + K := by positivity
      calc (1 + ‖u‖) ^ δ * aux_sym_2422 K g w a (aux_sym_4640 a) * (aux_sym_9258 + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (aux_sym_9258 + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (h_step_33477 u hH) h_step_7295 h_step_23733 (by positivity)) hK0
        _ = ((aux_sym_9258 + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right h_step_17536 h_step_54353
        _ = η * X * L := by ring

end

end

end aux_sym_1422.A.AuxNs6252
