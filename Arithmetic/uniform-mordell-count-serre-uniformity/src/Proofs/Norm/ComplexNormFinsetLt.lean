module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114

namespace AuxNs4313

private lemma aux_lt_lem_443 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.floor_le hb
  have h3 := Nat.lt_floor_add_one a
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h3
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private noncomputable def aux_decl_164 (M ε x : ℝ) : ℕ := ⌊2 * (x + M) / ε⌋₊

private lemma aux_le_lem_5037 {M ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ M) :
    aux_decl_164 M ε x ≤ ⌊4 * M / ε⌋₊ := by
  unfold aux_decl_164
  apply Nat.floor_le_floor
  rw [div_le_div_iff_of_pos_right hε]
  linarith [(abs_le.mp hx).2]

private lemma aux_lt_lem_134 {M ε x y : ℝ} (hε : 0 < ε) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : aux_decl_164 M ε x = aux_decl_164 M ε y) : |x - y| < ε / 2 := by
  have hx0 : 0 ≤ 2 * (x + M) / ε := by
    apply div_nonneg _ hε.le; linarith [(abs_le.mp hx).1]
  have hy0 : 0 ≤ 2 * (y + M) / ε := by
    apply div_nonneg _ hε.le; linarith [(abs_le.mp hy).1]
  have key := aux_lt_lem_443 hx0 hy0 h
  have e : 2 * (x + M) / ε - 2 * (y + M) / ε = (x - y) * (2 / ε) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / ε)] at key
  rwa [← lt_div_iff₀ (by positivity), div_div_eq_mul_div, one_mul] at key

private lemma complex_norm_le_lem_145 {N H : ℕ} {M : ℝ} (v : Fin N → ℂ) (b : Fin N → Fin (H + 1))
    (aux_sym_6589 : H * ∑ k, ‖v k‖ ≤ M) : ‖∑ k, ((b k : ℕ) : ℂ) * v k‖ ≤ M := by
  refine (norm_sum_le _ _).trans (le_trans ?_ aux_sym_6589)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (b k).isLt)
    (norm_nonneg _)

end AuxNs4313

open AuxNs4313 in
theorem aux_lem_10036 : AuxNs4313 := by
  intro N H ι _ u M ε hε h_step_13855 hu h_step_40890
  classical
  set s : (Fin N → Fin (H + 1)) → ι → ℂ := fun b i => ∑ k, ((b k : ℕ) : ℂ) * u i k with hs
  have h_step_35520 : ∀ b i, ‖s b i‖ ≤ M := fun b i => complex_norm_le_lem_145 (u i) b (hu i)
  have aux_sym_8919 : ∀ b i, |(s b i).re| ≤ M := fun b i => (Complex.abs_re_le_norm _).trans (h_step_35520 b i)
  have aux_sym_6739 : ∀ b i, |(s b i).im| ≤ M := fun b i => (Complex.abs_im_le_norm _).trans (h_step_35520 b i)
  set K : ℕ := ⌊4 * M / ε⌋₊ + 1 with hK
  let f : (Fin N → Fin (H + 1)) → ι × Bool → ℕ := fun b p =>
    if p.2 then aux_decl_164 M ε (s b p.1).re else aux_decl_164 M ε (s b p.1).im
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin N → Fin (H + 1))),
      f b ∈ Fintype.piFinset (fun _ : ι × Bool => Finset.range K) := by
    intro b _
    rw [Fintype.mem_piFinset]
    rintro ⟨i, c⟩
    rw [Finset.mem_range, hK, Nat.lt_succ_iff]
    cases c
    · exact aux_le_lem_5037 hε (aux_sym_6739 b i)
    · exact aux_le_lem_5037 hε (aux_sym_8919 b i)
  have h_step_10229 : (K : ℝ) ≤ 5 * M / ε := by
    have hM : 0 < M := hε.trans_le h_step_13855
    have h1 : (⌊4 * M / ε⌋₊ : ℝ) ≤ 4 * M / ε := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ M / ε := (one_le_div hε).mpr h_step_13855
    have h3 : 5 * M / ε = 4 * M / ε + M / ε := by ring
    rw [hK]; push_cast; linarith
  have hcard : (Fintype.piFinset (fun _ : ι × Bool => Finset.range K)).card <
      (Finset.univ : Finset (Fin N → Fin (H + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    have hr : (K : ℝ) ^ (Fintype.card ι * 2) < ((H + 1 : ℕ) : ℝ) ^ N := by
      calc (K : ℝ) ^ (Fintype.card ι * 2) ≤ (5 * M / ε) ^ (2 * Fintype.card ι) := by
            rw [mul_comm]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_10229 _
        _ < ((H + 1 : ℕ) : ℝ) ^ N := by push_cast; exact h_step_40890
    exact_mod_cast hr
  obtain ⟨b, -, b', -, aux_sym_8036, hfb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun k => ((b k : ℕ) : ℤ) - ((b' k : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply aux_sym_8036
    funext k
    have := congrFun h0 k
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact Fin.ext this
  · intro k
    have hb := Nat.lt_succ_iff.mp (b k).isLt
    have hb' := Nat.lt_succ_iff.mp (b' k).isLt
    rw [abs_le]
    constructor <;> push_cast <;> omega
  · intro i
    have hdiff : ∑ k, (((((b k : ℕ) : ℤ) - ((b' k : ℕ) : ℤ) : ℤ) : ℂ)) * u i k = s b i - s b' i := by
      simp only [hs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hdiff]
    have e1 := aux_lt_lem_134 hε (aux_sym_8919 b i) (aux_sym_8919 b' i) (congrFun hfb (i, true))
    have e2 := aux_lt_lem_134 hε (aux_sym_6739 b i) (aux_sym_6739 b' i) (congrFun hfb (i, false))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith

end AuxNs3019.AuxNs6114
