import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem aux_sym_4813 : aux_sym_5185 → aux_sym_9015 → complexNormFinsetDef_10 → aux_sym_7618 := by
  intro aux_sym_9616 aux_sym_647 aux_sym_4434 K _ _ U n T hU hn ⟨g, hg, aux_sym_5923⟩
  by_contra hT
  have aux_sym_4540 : (1 : ℝ) ≤ U := le_trans (by exact_mod_cast finrank_pos) hU
  have aux_sym_6544 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have aux_sym_8663 : 4 ≤ n ^ 2 := Nat.pow_le_pow_left aux_sym_6544 2
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  have inj := v.embedding.injective
  obtain ⟨b, hb, b', hb', aux_sym_8036, h₁, h₂⟩ := aux_sym_4434 (n ^ 2) (T.image v.embedding) (by omega)
    (by rw [card_image_of_injective _ inj]; omega)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hb
  obtain ⟨a', -, rfl⟩ := mem_image.1 hb'
  rw [filter_image, card_image_of_injective _ inj] at h₁ h₂
  simp only [← map_sub, v.norm_embedding_eq] at h₁ h₂
  have ne : a' - a ≠ 0 := sub_ne_zero.2 fun h => aux_sym_8036 (by rw [h])
  have aux_sym_9724 : 0 < v (a' - a) := InfinitePlace.pos_iff.2 ne
  let aux_sym_1783 : K[X] →ₗ[K] (K → K) := LinearMap.pi fun x => leval x
  have aux_sym_6025 : ∀ f x, aux_sym_1783 f x = f.eval x := fun f x => by simp [aux_sym_1783]
  have zero : ∀ (i : ℕ) (Z : Finset K), i ≤ Z.card → ∀ f ∈ degreeLT K i, (∀ x ∈ Z, f.eval x = 0) → f = 0 :=
    fun i Z hi f hf h => eq_zero_of_degree_lt_of_eval_finset_eq_zero Z
      ((mem_degreeLT.1 hf).trans_le (by exact_mod_cast hi)) h
  have rank : ∀ (i : ℕ) (Z : Finset K), i ≤ Z.card → aux_sym_332 ((degreeLT K i).map aux_sym_1783) Z = i := by
    intro i Z hi
    rw [aux_sym_332, ← Submodule.map_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj,
      (degreeLTEquiv K i).finrank_eq, Module.finrank_fin_fun]
    refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (zero i Z hi f.1 f.2 fun x hx => ?_)
    rw [← aux_sym_6025]
    exact congrFun hf ⟨x, hx⟩
  set j := n ^ 2 / 2 with hj
  obtain ⟨z, z', c, hz, hz', d, d', ex⟩ := aux_sym_647 K K (Fin (n ^ 2)) ((degreeLT K (n ^ 2)).map aux_sym_1783)
    ((degreeLT K (n ^ 2 - j)).map aux_sym_1783) (fun a => aux_sym_1783 (g a)) (T.filter fun x => 2 * v (a' - a) ≤ v (x - a))
    (T.filter fun x => v (x - a) ≤ v (a' - a)) (Submodule.map_mono (degreeLT_mono (Nat.sub_le _ _)))
    (by rw [← hg, Submodule.map_span, ← Set.range_comp]; rfl) (by
      rintro φ ⟨f, hf, rfl⟩
      simp only [aux_sym_6025]
      exact ⟨fun h x _ => by rw [zero _ _ h₂ f hf h, eval_zero], fun h x _ => by rw [zero _ _ h₁ f hf h, eval_zero]⟩)
  have e₁ := rank _ _ h₂
  rw [rank (n ^ 2 - j) _ ((Nat.sub_le _ _).trans h₂)] at ex
  generalize aux_sym_332 ((degreeLT K (n ^ 2)).map aux_sym_1783) (T.filter fun x => 2 * v (a' - a) ≤ v (x - a)) = r at *
  have mul : ∀ p : K[X], p.natDegree ≤ j → ∀ φ ∈ (degreeLT K (n ^ 2 - j)).map aux_sym_1783,
      (fun x => p.eval x) * φ ∈ (degreeLT K (n ^ 2)).map aux_sym_1783 := by
    rintro p hp φ ⟨f, hf, rfl⟩
    refine ⟨p * f, mem_degreeLT.2 ?_, funext fun x => by simp [aux_sym_6025]⟩
    by_cases h0 : f = 0
    · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hf)
      have := natDegree_mul_le (p := p) (q := f)
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (p * f).natDegree < n ^ 2))
  have val : ∀ x, v.1 (((X - C a) ^ j).eval x / (C ((a' - a) ^ j)).eval x) = (v (x - a) / v (a' - a)) ^ j := fun x => by
    rw [eval_pow, eval_sub, eval_X, eval_C, eval_C, ← div_pow, map_pow, map_div₀]; rfl
  have key := ex v.1 (fun x => ((X - C a) ^ j).eval x) (fun x => (C ((a' - a) ^ j)).eval x) ((2 ^ j) ^ (n ^ 2 - j)) 1
    (fun φ h => ⟨mul _ (by simp [natDegree_pow]) φ h, mul _ (by rw [natDegree_C]; omega) φ h⟩)
    (fun i => by simp [ne]) (by positivity)
    (fun I hI => by
      rw [← hI, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [val]
      exact pow_le_pow_left₀ zero_le_two ((le_div_iff₀ aux_sym_9724).2 (mem_filter.1 (hz i)).2) _)
    (fun I _ => prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun i _ => by
      rw [val]
      exact pow_le_one₀ (div_nonneg (apply_nonneg _ _) aux_sym_9724.le) ((div_le_one aux_sym_9724).2 (mem_filter.1 (hz' i)).2))
  have aux_sym_1063 : 0 ≤ r * Real.log r := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have aux_sym_2767 : aux_sym_7170 v.1 r ≤ 2 * (r * Real.log r) := by unfold aux_sym_7170; split_ifs <;> linarith
  have row : ∀ x ∈ T, logHeight (fun l => aux_sym_1783 (g (c l)) x) ≤ 2 * n * U := fun x hx => by
    simp only [aux_sym_6025]
    exact (logHeight_comp_le c fun a => (g a).eval x).trans (aux_sym_5923 x hx)
  have g₁ := ((aux_sym_9616 K r _ d).2 v).trans (add_le_add_left (sum_le_sum fun i _ => row _ (mem_filter.1 (hz i)).1) _)
  have g₂ := ((aux_sym_9616 K r _ d').2 v).trans (add_le_add_left (sum_le_sum fun i _ => row _ (mem_filter.1 (hz' i)).1) _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at g₁ g₂
  rw [Real.log_one, ← pow_mul, Real.log_pow] at key
  have aux_sym_1009 : (r : ℝ) = n ^ 2 := by exact_mod_cast e₁
  have n0 : (0 : ℝ) < n := by linarith
  have aux_sym_8942 : r * Real.log r ≤ r * (2 * n) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [aux_sym_1009, Real.log_pow]
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_self n0.le) zero_le_two
  have q : (r : ℝ) * r ≤ 5 * (j * (n ^ 2 - j) : ℕ) := by
    have : r * r ≤ 5 * (j * (n ^ 2 - j)) := by
      obtain ⟨i, hi⟩ : ∃ i, n ^ 2 - j = i := ⟨_, rfl⟩
      have : r = j + i := by omega
      have : i = j ∨ i = j + 1 := by omega
      have : 2 ≤ j := by omega
      rw [hi]
      rcases ‹i = j ∨ i = j + 1› with h | h <;> subst_vars <;> nlinarith
    exact_mod_cast this
  have aux_sym_1247 := Real.log_two_gt_d9
  have k₁ : (finrank ℚ K : ℝ) * (r * Real.log r) ≤ U * (r * (2 * n)) := mul_le_mul hU aux_sym_8942 aux_sym_1063 (by linarith)
  have aux_sym_6612 : (0 : ℝ) < r := by rw [aux_sym_1009]; positivity
  have k₂ : (r : ℝ) * (2 * n) ≤ U * (r * (2 * n)) := le_mul_of_one_le_left (by positivity) aux_sym_4540
  have k₃ : 120 * U * (r * n) ≤ r * r := by
    calc 120 * U * (r * n) ≤ n * (r * n) := by gcongr
      _ = _ := by rw [aux_sym_1009]; ring
  have k₄ : (0 : ℝ) ≤ (j * (n ^ 2 - j) : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_pos aux_sym_6612 aux_sym_6612, mul_le_mul_of_nonneg_left aux_sym_1247.le k₄]

end AuxNs604.AuxStruct23
