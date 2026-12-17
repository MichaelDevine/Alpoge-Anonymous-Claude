import Proofs.NumberField.NumberFieldMatrixDet2
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.IntermediateFieldMatrixNs4
open Matrix
variable {ι κ : Type} {v : aux_sym_3574} {k F : aux_sym_789} {s : Q ≃+* Q} {ρ : ℝ}
theorem aux_le_lem_4264 [Finite ι] (x : ι → Q) (i : ι) : v (x i) ≤ aux_sym_225 v x := le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i
theorem aux_sym_138 {G : ι → Q} (h : aux_sym_9773 k G) (i j : ι) : G i / G j ∈ k := by
  obtain ⟨y, m, c, c0, rfl⟩ := h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ c0]
  exact div_mem (m i) (m j)
theorem aux_sym_6600 {G : Fin 2 → Q} (h : aux_sym_9773 k G) {u : Q} (p : aux_sym_5591 G ![1, u]) : u ∈ k := by
  obtain ⟨c, c0, rfl⟩ := p
  simpa [c0] using aux_sym_138 h 1 0
theorem aux_lem_32805 {G μ : ι → Q} (m : AuxStruct101 k μ) : aux_sym_9773 k G → aux_sym_9773 k (μ * G) := fun ⟨y, h, c, c0, e⟩ => ⟨μ * y, fun i => mul_mem (m i) (h i), c, c0, by rw [e, mul_smul_comm]⟩
theorem aux_lem_2302 {G : Fin 2 → Q} {u : Q} (μ : Q) : aux_sym_5591 G ![1, u] → aux_sym_5591 (![1, μ] * G) ![1, u * μ] := fun ⟨c, c0, e⟩ =>
  ⟨c, c0, by rw [e]; exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp; ring⟩)⟩
theorem aux_sym_4092 (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ ρ) (aux_sym_9724 : 0 ≤ ρ) {G : Fin 2 → Q} (h : aux_sym_9773 k G) {i j : Fin 2} (le : v (G j) ≤ v (G i)) :
    v (G i * s (G j) - G j * s (G i)) ≤ ρ * (aux_sym_225 v G * aux_sym_225 v (s ∘ G)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul (aux_le_lem_4264 G i) (aux_le_lem_4264 (s ∘ G) i) (v.nonneg _) ((v.nonneg _).trans (aux_le_lem_4264 G i))) aux_sym_9724)
  by_cases z : G i = 0
  · simp [z]
  have e : G i * s (G j) - G j * s (G i) = (s (G j / G i) - G j / G i) * (G i * s (G i)) := by
    have := (map_ne_zero s).2 z
    rw [map_div₀]
    field_simp
  rw [e, map_mul, map_mul]
  exact mul_le_mul_of_nonneg_right (hs _ (aux_sym_138 h j i) (by rw [map_div₀]; exact div_le_one_of_le₀ le (v.nonneg _))) (mul_nonneg (v.nonneg _) (v.nonneg _))
theorem aux_sym_3399 (aux_sym_2268 : IsNonarchimedean v) (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) {G G' : Fin 2 → Q} {u ζ : Q} (h : aux_sym_5591 G ![1, u]) (h' : aux_sym_5591 G' ![1, ζ * u])
    (m : ζ * u ∈ k) (u1 : v u = 1) (aux_sym_7014 : v ζ = 1) (aux_sym_619 : 1 ≤ v (ζ - 1)) : G ≠ 0 ∧ s ∘ G' ≠ 0 ∧ ¬ AuxNs1940 v G (s ∘ G') := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := h'
  have aux_sym_3055 : v (ζ * u) = 1 := by rw [map_mul, u1, aux_sym_7014, mul_one]
  have a := hs _ m aux_sym_3055.le
  have a1 : v (s (ζ * u)) ≤ 1 := by
    have := aux_sym_2268 (s (ζ * u) - ζ * u) (ζ * u)
    rw [sub_add_cancel] at this
    exact this.trans (max_le a.le aux_sym_3055.le)
  have a2 : 1 ≤ v (s (ζ * u) - u) := not_lt.1 fun q => by
    have := aux_sym_2268 (s (ζ * u) - u) (-(s (ζ * u) - ζ * u))
    rw [v.map_neg, show s (ζ * u) - u + -(s (ζ * u) - ζ * u) = (ζ - 1) * u by ring, map_mul, u1, mul_one] at this
    exact (aux_sym_619.trans this).not_gt (max_lt q a)
  refine ⟨fun z => c0 (by simpa using congrFun z 0), fun z => d0 (by simpa using congrFun z 0), fun q => (q 0 1).not_ge ?_⟩
  have n1 : aux_sym_225 v (c • ![1, u]) ≤ v c := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, by simp [u1]⟩)
  have aux_sym_6544 : aux_sym_225 v (s ∘ (d • ![1, ζ * u])) ≤ v (s d) := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, show v (s (d * (ζ * u))) ≤ _ by
    rw [map_mul s d, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) a1⟩)
  refine (mul_le_mul n1 aux_sym_6544 ((v.nonneg _).trans (aux_le_lem_4264 _ 0)) (v.nonneg _)).trans ?_
  show _ ≤ v (c * 1 * s (d * (ζ * u)) - c * u * s (d * 1))
  rw [show c * 1 * s (d * (ζ * u)) - c * u * s (d * 1) = c * s d * (s (ζ * u) - u) by rw [map_mul s d, mul_one d]; ring, map_mul, map_mul]
  exact le_mul_of_one_le_right (mul_nonneg (v.nonneg _) (v.nonneg _)) a2
theorem aux_sym_303 (aux_sym_2268 : IsNonarchimedean v) {p l : ℕ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (vp : v p < 1) {ζ : Q} (h : IsPrimitiveRoot ζ l) : v ζ = 1 ∧ 1 ≤ v (ζ - 1) := by
  have aux_sym_7014 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) pl.ne_zero).1 (by rw [← map_pow, h.pow_eq_one, map_one])
  refine ⟨aux_sym_7014, not_lt.1 fun q => ?_⟩
  have ad : ∀ a b c, v a < 1 → v b < 1 → c = a + b → v c < 1 := fun a b c x y e => e ▸ (aux_sym_2268 a b).trans_lt (max_lt x y)
  have h1 : ∀ n : ℕ, v (ζ ^ n - 1) < 1 ∧ v (∑ i ∈ Finset.range n, ζ ^ i - n) < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact ⟨ad (ζ * (ζ ^ n - 1)) _ _ (by rw [map_mul, aux_sym_7014, one_mul]; exact ih.1) q (by ring), ad _ _ _ ih.2 ih.1 (by rw [Finset.sum_range_succ]; push_cast; ring)⟩
  have h2 := (h1 l).2
  rw [h.geom_sum_eq_zero pl.one_lt, zero_sub, v.map_neg] at h2
  have i : ∀ y, v y < 1 → ∀ a : ℤ, v (a * y) < 1 := fun y h a => by
    induction a using Int.induction_on with
    | zero => simp
    | succ n ih => exact ad _ _ _ ih h (by push_cast; ring)
    | pred n ih => exact ad _ (-y) _ ih (by rwa [v.map_neg]) (by push_cast; ring)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp pl).2 ne)
  exact (ad _ _ 1 (i _ vp a) (i _ h2 b) (by exact_mod_cast e.symm)).ne (map_one v)
theorem aux_sym_6291 {r n M N : ℕ} (aux_sym_6612 : 0 < r) (hN : n * (2 * M + 1) ≤ N) (j : Fin r → Fin n) (m : Fin r → ℤ) :
    r ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card ∨ ∃ (j₀ : Fin n) (m₀ : ℤ) (I : Finset (Fin r)), (∀ i ∈ I, j i = j₀ ∧ m i = m₀) ∧ r ≤ 2 * N * I.card := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.Icc (-M : ℤ) M) (fun b => ((Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|).filter fun i => (j i, m i) = b).card)
    ⟨(j ⟨0, aux_sym_6612⟩, 0), by simp⟩
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|) (f := fun i => (j i, m i)) (fun i h => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_Icc.2 (abs_le.1 (not_lt.1 (Finset.mem_filter.1 h).2))⟩) _ hb
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => (M : ℤ) < |m i|
  rw [Finset.card_product, Int.card_Icc, show ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 by omega, Finset.card_fin] at h1
  rw [Finset.card_fin] at h2
  have h3 := h1.trans (Nat.mul_le_mul_left _ hN)
  refine (le_or_gt _ _).imp_right fun h => ⟨b.1, b.2, _, fun i h => Prod.ext_iff.1 (Finset.mem_filter.1 h).2, le_trans ?_ ((Nat.mul_le_mul_left 2 h3).trans_eq (by ring))⟩
  omega
theorem aux_decl_367 {p l n r r' a M N D : ℕ} {Δ : ℝ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (aux_sym_2268 : IsNonarchimedean v) (vp : v p = (p : ℝ)⁻¹)
    (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) (d : ∀ z ∈ F, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹)
    (h_step_15322 : ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) (aux_sym_6147 : ∃ π ∈ F, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ F, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n)
    (α β γ : Fin n → Fin r → Fin 2 → Q) (oβ : ∀ j i, aux_sym_9773 k (β j i)) (h_step_45068 : ∀ j i, aux_sym_9773 k (γ j i)) {j : Fin r → Fin n} {c ζ : Fin r → Q}
    (hc : ∀ i, c i ∈ k ∧ c i ≠ 0 ∧ IsPrimitiveRoot (ζ i) l ∧ aux_sym_5591 (α (j i) i) ![1, c i] ∧ aux_sym_5591 (β (j i) i) ![1, ζ i * c i])
    (aux_sym_6612 : 0 < r) (hN : n * (2 * M + 1) ≤ N) (hr : 4 * N * r ≤ (4 * N + 1) * r')
    (lex : ∀ j (μ : Fin 2 → Q) ϖ (I : Finset (Fin r)), ϖ ≠ 0 → v ϖ < 1 → (∀ i, v ((μ * γ j i) 0 * s ((μ * γ j i) 1) - (μ * γ j i) 1 * s ((μ * γ j i) 0)) ≤
      v ϖ * (aux_sym_225 v (μ * γ j i) * aux_sym_225 v (s ∘ (μ * γ j i)))) → (∀ i ∈ I, μ * α j i ≠ 0 ∧ s ∘ (μ * β j i) ≠ 0 ∧ ¬ AuxNs1940 v (μ * α j i) (s ∘ (μ * β j i))) →
      a * ((I.card : ℝ) + r' - r) * -Real.log (v ϖ) ≤ Δ) :
    r * M * Real.log p ≤ 2 * D * ∑ i, |Real.log (v (c i))| ∨ a * r * Real.log p ≤ 4 * N * D * Δ := by
  obtain ⟨π, h_step_18391, h_step_47251, h_step_31248, hπ⟩ := h_step_15322
  obtain ⟨ϖ, h_step_36810, h_step_15856, h_step_35678, hϖ⟩ := aux_sym_6147
  have aux_sym_6360 : ∀ z ∈ F, z ≠ 0 → v z < 1 → Real.log p ≤ D * -Real.log (v z) ∧ 0 ≤ -Real.log (v z) := fun z m z0 aux_sym_7014 => by
    have := Real.log_le_log (pow_pos (v.pos z0) D) (d z m aux_sym_7014)
    rw [Real.log_pow, Real.log_inv] at this
    exact ⟨by linarith, neg_nonneg.2 (Real.log_nonpos (v.nonneg z) aux_sym_7014.le)⟩
  choose m hm using fun i => hπ _ (hc i).1 (hc i).2.1
  refine (aux_sym_6291 aux_sym_6612 hN j m).imp (fun h => ?_) fun ⟨j₀, m₀, I, hI, h⟩ => ?_
  · obtain ⟨l1, aux_sym_7933⟩ := aux_sym_6360 π (hF π h_step_18391).1 h_step_47251 h_step_31248
    have h1 := (Finset.card_nsmul_le_sum (Finset.univ.filter fun i => (M : ℤ) < |m i|) (fun i => |Real.log (v (c i))|) (M * -Real.log (v π)) fun i hi => by
      rw [hm, Real.log_zpow, abs_mul, abs_of_nonpos (neg_nonneg.1 aux_sym_7933)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hi).2.le) aux_sym_7933).trans (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
    rw [nsmul_eq_mul] at h1
    have h2 : (r : ℝ) ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h2 M.cast_nonneg) l1 (Real.log_natCast_nonneg p) (by positivity)).trans_eq (by ring)
  · obtain ⟨l1, aux_sym_7933⟩ := aux_sym_6360 ϖ h_step_36810 h_step_15856 h_step_35678
    have h_step_32945 : AuxStruct101 k ![1, π ^ (-m₀)] := Fin.forall_fin_two.2 ⟨one_mem k, zpow_mem h_step_18391 _⟩
    have hs' : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ v ϖ := fun z aux_sym_7331 aux_sym_7014 => by
      by_cases e : s z - z = 0
      · rw [e, map_zero]
        exact v.nonneg _
      obtain ⟨e, he⟩ := hϖ _ (sub_mem (hF z aux_sym_7331).2 (hF z aux_sym_7331).1) e
      have := hs z aux_sym_7331 aux_sym_7014
      rw [he] at this ⊢
      exact (zpow_le_zpow_right_of_le_one₀ (v.pos h_step_15856) h_step_35678.le ((zpow_lt_one_iff_right_of_lt_one₀ (v.pos h_step_15856) h_step_35678).1 this)).trans_eq (zpow_one _)
    have h1 := lex j₀ ![1, π ^ (-m₀)] ϖ I h_step_15856 h_step_35678 (fun i => (le_total _ _).elim (aux_sym_4092 hs' (v.nonneg _) (aux_lem_32805 h_step_32945 (h_step_45068 j₀ i))) fun le => by
      rw [v.map_sub]; exact aux_sym_4092 hs' (v.nonneg _) (aux_lem_32805 h_step_32945 (h_step_45068 j₀ i)) le) fun i hi => by
      obtain ⟨rfl, rfl⟩ := hI i hi
      have p2 := aux_lem_2302 (π ^ (-m i)) (hc i).2.2.2.2
      rw [mul_assoc] at p2
      have u := aux_sym_303 aux_sym_2268 pp pl ne (vp.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast pp.one_lt))) (hc i).2.2.1
      exact aux_sym_3399 aux_sym_2268 hs (aux_lem_2302 _ (hc i).2.2.2.1) p2 (aux_sym_6600 (aux_lem_32805 h_step_32945 (oβ _ i)) p2) (by rw [map_mul, map_zpow₀, hm, ← zpow_add₀ (v.pos h_step_47251).ne', add_neg_cancel, zpow_zero]) u.1 u.2
    have h2 : r + 4 * N * r ≤ 4 * N * (I.card + r') := by
      rcases le_total r r' with q | q
      · nlinarith [Nat.mul_le_mul_left (4 * N) q]
      · nlinarith
    have h3 : (r : ℝ) ≤ 4 * N * ((I.card : ℝ) + r' - r) := by
      have : (r : ℝ) + 4 * N * r ≤ 4 * N * (I.card + r') := by exact_mod_cast h2
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 a.cast_nonneg) l1 (Real.log_natCast_nonneg p) (mul_nonneg a.cast_nonneg (r.cast_nonneg.trans h3))).trans_eq (by ring)

theorem aux_sym_216 {P : Finset ℕ} {e Δ : ℕ → ℝ} {l r X Z : ℕ} {U : ℝ} (aux_sym_6612 : 0 < r) (aux_sym_2679 : 65536 ≤ X) (aux_sym_7812 : l ≤ X) (aux_sym_8455 : 0 < Z) (ZX : Z ≤ X) (aux_sym_7238 : (X : ℝ) ^ 3 ≤ U)
    (hP : U / Z ≤ ∑ p ∈ P, Real.log p) (h : ∀ p ∈ P, p ≠ l → r * (X ^ 7 : ℕ) * Real.log p ≤ 2 * (X ^ 2 : ℕ) * e p ∨ (X ^ 84 : ℕ) * r * Real.log p ≤ 4 * (X ^ 11 : ℕ) * (X ^ 2 : ℕ) * Δ p)
    (he : ∀ P' ⊆ P, ∑ p ∈ P', e p ≤ r * (2 * X ^ 2 * (X * (3 * U)))) (hΔ : ∀ P' ⊆ P, ∑ p ∈ P', Δ p ≤ 2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) : False := by
  classical
  have x0 : (65536 : ℝ) ≤ X := by exact_mod_cast aux_sym_2679
  have x1 : (0 : ℝ) < X := by linarith
  have r1 : (0 : ℝ) < r := Nat.cast_pos.2 aux_sym_6612
  have aux_sym_7338 : 0 < U := (pow_pos x1 3).trans_le aux_sym_7238
  push_cast at h
  obtain ⟨A, B, a, b, s⟩ : ∃ A B : ℝ, r * X ^ 7 * A ≤ 2 * X ^ 2 * (r * (2 * X ^ 2 * (X * (3 * U)))) ∧ X ^ 84 * r * B ≤ 4 * X ^ 11 * X ^ 2 * (2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) ∧
      ∑ p ∈ P.erase l, Real.log p = A + B := by
    refine ⟨_, _, le_trans ?_ (mul_le_mul_of_nonneg_left (he _ ((Finset.filter_subset (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      le_trans ?_ (mul_le_mul_of_nonneg_left (hΔ _ ((Finset.filter_subset (fun p : ℕ => ¬ r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      (Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).symm⟩ <;> rw [Finset.mul_sum, Finset.mul_sum]
    · exact Finset.sum_le_sum fun p m => (Finset.mem_filter.1 m).2
    · exact Finset.sum_le_sum fun p m => (h p (Finset.mem_of_mem_erase (Finset.mem_filter.1 m).1) (Finset.ne_of_mem_erase (Finset.mem_filter.1 m).1)).resolve_left (Finset.mem_filter.1 m).2
  have a' : X ^ 2 * A ≤ 12 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 5) (by linarith) (by positivity)
  have b' : X ^ 2 * B ≤ 40 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 82) (by linarith) (by positivity)
  have c : ∑ p ∈ P, Real.log p ≤ X + (A + B) := by
    rw [← s]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset l P) fun p _ _ => Real.log_natCast_nonneg p).trans ?_
    rw [Finset.sum_insert (P.notMem_erase l)]
    exact add_le_add ((Real.log_le_self l.cast_nonneg).trans (Nat.cast_le.2 aux_sym_7812)) le_rfl
  have d := (div_le_iff₀ x1).1 ((div_le_div_of_nonneg_left aux_sym_7338.le (Nat.cast_pos.2 aux_sym_8455) (Nat.cast_le.2 ZX)).trans (hP.trans c))
  nlinarith [mul_le_mul_of_nonneg_right d x1.le, mul_le_mul_of_nonneg_right x0 aux_sym_7338.le]
theorem aux_le_lem_2576 {C E Z n : ℕ} (C0 : 65536 ≤ C) (aux_sym_10119 : n ≤ C) (hE : (C ^ C ^ C ^ C ^ C).factorial ≤ E) (aux_sym_8725 : 3 ≤ Z) : ∃ ν, Z * C ≤ 2 ^ ν ∧ (2 ^ ν) ^ (198 + 398 * (n * n)) ≤ Z ^ E := by
  obtain ⟨ν, h1, h2⟩ := exists_nat_pow_near (x := Z * C) (y := 2) (Nat.mul_pos (by omega) (by omega)) one_lt_two
  have c0 : C ≠ 0 := by omega
  have e : C ^ 5 ≤ E := ((Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ c0) C))).trans (Nat.self_le_factorial _)).trans hE
  have b : 2 ^ (ν + 1) ≤ Z ^ (C + 2) := by
    rw [pow_succ, pow_succ, pow_succ']
    exact Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le)) (by omega)
  refine ⟨ν + 1, h2.le, (Nat.pow_le_pow_left b _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ e)))⟩
  have h3 := Nat.mul_le_mul aux_sym_10119 aux_sym_10119
  have h4 := Nat.mul_le_mul_right (C * C) C0
  have h5 := Nat.mul_le_mul C0 C0
  exact (Nat.mul_le_mul (show C + 2 ≤ C * C by nlinarith) (show 198 + 398 * (n * n) ≤ C * (C * C) by omega)).trans_eq (by ring)
theorem aux_lem_805 {X ν C l n : ℕ} (e : X = 2 ^ ν) (aux_sym_2679 : 65536 ≤ X) (aux_sym_7375 : C + 1 ≤ X) (aux_sym_7812 : l ≤ X) (aux_sym_10766 : n ≤ X) : (198 * ν * (n * n) + 1) * (4 * X ^ 11) * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧
    C * X ^ 66 + X ^ 66 * X ^ 66 + 1 ≤ X ^ 198 ∧ (X ^ 198) ^ (n * n) < 2 ^ (198 * ν * (n * n) + 1) ∧ 2 ^ (33 * ν) = X ^ 33 ∧ 4 ^ (33 * ν) = X ^ 66 ∧ 4 * X ^ 198 + 1 ≤ X ^ 199 ∧
    X ^ 3 * (2 * X ^ 7 + 1) ≤ X ^ 11 := by
  have x0 : 0 < X := by omega
  have h_step_55470 : ν ≤ X := e ▸ (Nat.lt_pow_self one_lt_two).le
  have up : ∀ c m, c < 65536 → c * X ^ m + 1 ≤ X ^ (m + 1) := fun c m h => by nlinarith [pow_succ X m, pow_pos x0 m, Nat.mul_le_mul_left (X ^ m) (show c + 1 ≤ X by omega)]
  refine ⟨?_, ?_, ?_, by rw [e, ← pow_mul, mul_comm], by rw [e, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring, up 4 _ (by norm_num),
    (Nat.mul_le_mul_left _ (up 2 7 (by norm_num))).trans_eq (by ring)⟩
  · calc _ ≤ (198 * X * (X * X) + 1) * (X * X ^ 11) * (X ^ 18 * (X * X)) := by gcongr <;> omega
      _ = (198 * X ^ 3 + 1) * X ^ 32 := by ring
      _ ≤ X ^ 4 * X ^ 32 := Nat.mul_le_mul_right _ (up 198 3 (by norm_num))
      _ ≤ _ := (pow_add _ _ _).ge.trans (Nat.pow_le_pow_right x0 (by norm_num))
  · have := Nat.mul_le_mul_right (X ^ 66) ((Nat.le_succ C).trans (aux_sym_7375.trans (Nat.le_self_pow (n := 66) (by norm_num) X)))
    exact (show _ ≤ 2 * X ^ 132 + 1 by rw [show X ^ 132 = X ^ 66 * X ^ 66 by ring]; omega).trans ((up 2 _ (by norm_num)).trans (Nat.pow_le_pow_right x0 (by norm_num)))
  · rw [e, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)

variable {Z Z' T G : Type} {e e' : ℕ} {y : Z → ι → Q} {x : ι → Q} {x' : κ → Q}
theorem aux_lem_21944 : aux_sym_9773 k x → aux_sym_9773 k x' → aux_sym_9773 k (aux_sym_4751 x x') := fun ⟨y, h, c, c0, e⟩ ⟨y', h', c', h_step_5013, e'⟩ =>
  ⟨aux_sym_4751 y y', fun _ => mul_mem (h _) (h' _), c * c', mul_ne_zero c0 h_step_5013, by rw [e, e']; exact funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem aux_lem_3858 (e : ℕ) : aux_sym_9773 k x → aux_sym_9773 k (aux_sym_176 e x) := fun ⟨y, h, c, c0, e'⟩ =>
  ⟨aux_sym_176 e y, fun _ => prod_mem fun _ _ => h _, c ^ e, pow_ne_zero _ c0, by rw [e']; exact funext fun _ => by simp [aux_sym_176, Finset.prod_mul_distrib]⟩
theorem aux_lem_29499 (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) : aux_sym_9773 k x → aux_sym_9773 k x' → aux_sym_9773 F (aux_sym_4751 x (s ∘ x')) := fun ⟨y, h, p⟩ ⟨y', h', c, c0, e⟩ => aux_lem_21944 ⟨y, fun i => (hF _ (h i)).1, p⟩
  ⟨s ∘ y', fun i => (hF _ (h' i)).2, s c, (map_ne_zero s).2 c0, by rw [e]; exact funext fun _ => map_mul s _ _⟩
theorem aux_lem_26636 {c : Q} (c0 : c ≠ 0) (j : κ → ι) : aux_sym_9773 k x → aux_sym_9773 k fun l => c * x (j l) := fun ⟨y, h, d, d0, e⟩ =>
  ⟨y ∘ j, fun _ => h _, c * d, mul_ne_zero c0 d0, by rw [e]; exact funext fun _ => (mul_assoc _ _ _).symm⟩
theorem aux_lem_11675 (e : ℕ) (h : x ≠ 0) : aux_sym_176 e x ≠ 0 := (Function.ne_iff.1 h).elim fun i n z => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun z fun _ => i)
theorem aux_decl_667 (φ : Z' → Z) : submoduleDef_75 e (fun z => y (φ z)) = (submoduleDef_75 e y).map (LinearMap.funLeft Q Q φ) := by
  rw [submoduleDef_75, submoduleDef_75, Submodule.map_span, ← Set.range_comp]
  rfl
theorem aux_sym_3805 {f g : Z → Q} (a : f ∈ submoduleDef_75 e y) (b : g ∈ submoduleDef_75 e' y) : f * g ∈ submoduleDef_75 (e + e') y := by
  have := Submodule.mul_mem_mul a b
  rw [submoduleDef_75, submoduleDef_75, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨Fin.append u w, funext fun z => by simp [aux_sym_176, Fin.prod_univ_add]⟩
theorem prod_lem_85 (g : Fin e → Z → Q) (h : ∀ i, g i ∈ submoduleDef_75 2 y) : ∏ i, g i ∈ submoduleDef_75 (2 * e) y := by
  induction e with
  | zero => exact Submodule.subset_span ⟨![], funext fun z => by simp [aux_sym_176]⟩
  | succ e ih => rw [Fin.prod_univ_castSucc]; exact aux_sym_3805 (ih _ fun i => h _) (h _)
variable [Fintype ι] [Fintype κ]
theorem of_matrix_lem_323 {A : Matrix κ ι Q} (m : ∀ i, AuxStruct101 k (A i)) : aux_sym_9773 k x → aux_sym_9773 k (A *ᵥ x) := fun ⟨y, h, c, c0, e⟩ =>
  ⟨A *ᵥ y, fun i => sum_mem fun j _ => mul_mem (m i j) (h j), c, c0, by rw [e, mulVec_smul]⟩
theorem aux_sym_5526 {f : Z → Q} (c : κ → Q) (g : κ → Z → Q) (h : ∀ j, g j ∈ submoduleDef_75 e y) (e1 : ∀ z, f z = ∑ j, c j * g j z) : f ∈ submoduleDef_75 e y :=
  (show ∑ j, c j • g j = f from funext fun z => by simp [e1]) ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (h j)
theorem aux_sym_3764 {f : Z → Q} (h : f ∈ submoduleDef_75 e y) : ∃ p : AuxStruct153 e ι, ∀ z, f z = p ⬝ᵥ aux_sym_176 e (y z) := ((Submodule.mem_span_range_iff_exists_fun Q).1 h).imp fun p e z => by
  simp [← e, dotProduct]
theorem aux_le_lem_5459 {A B : Set Z} (h : A ⊆ B) : aux_sym_332 e y A ≤ aux_sym_332 e y B := by
  have : Module.Finite Q (submoduleDef_75 e fun z : B => y z) := .span_of_finite _ (Set.finite_range _)
  exact (congrArg (fun U : Submodule Q (A → Q) => Module.finrank Q U) (aux_decl_667 (y := fun z : B => y z) (Set.inclusion h))).trans_le (Submodule.finrank_map_le _ _)
theorem aux_sym_10077 (hk : aux_sym_7685) {x' : ι → Q} (n : x ≠ 0) (n' : x' ≠ 0) {c : Q} (c0 : c ≠ 0) (j : κ → _) {H : ℝ} (h : ht x ≤ H) (h' : ht x' ≤ H) :
    ht (fun l => c * aux_sym_4751 (aux_sym_176 e x) (aux_sym_176 e' x') (j l)) ≤ (e + e' : ℕ) * H := by
  refine ((hk _ _ (c • aux_sym_4751 (aux_sym_176 e x) (aux_sym_176 e' x')) _).2.2.2.2.2.1 fun l => .inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
  rw [(hk _ ι _ x).2.1 _ ⟨c, c0, rfl⟩, (hk _ _ _ _).2.2.2.1 (aux_lem_11675 e n) (aux_lem_11675 e' n'), (hk _ _ x x).2.2.2.2.1, (hk _ _ x' x).2.2.2.2.1, Nat.cast_add, add_mul]
  gcongr
theorem mem_of_matrix_lem_15 {x : T → ι → Q} (A : Matrix (Fin 2) (Fin e → ι) Q) (μ : Fin 2 → Q) (i j : Fin 2) :
    (fun w : T × T => (μ * A *ᵥ aux_sym_176 e (x w.1)) i * (s ∘ (μ * A *ᵥ aux_sym_176 e (x w.2))) j) ∈ submoduleDef_75 e (aux_sym_4166 x s) :=
  aux_sym_5526 (fun u : (Fin e → ι) × (Fin e → ι) => μ i * A i u.1 * s (μ j * A j u.2)) _ (fun u => Submodule.subset_span ⟨fun n => (u.1 n, u.2 n), rfl⟩) fun w => by
    simp only [Pi.mul_apply, Function.comp_apply, mulVec, dotProduct, Finset.mul_sum, map_sum, Finset.sum_mul, Fintype.sum_prod_type_right, aux_sym_176, aux_sym_4166, aux_sym_4751, map_mul, map_prod,
      Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable [AddCommGroup T] [AddCommGroup G]
theorem aux_lem_356 (aux_sym_7120 : cardDef_32) {y : G → ι → Q} {L : aux_sym_4778 ι} (aux_sym_1945 : aux_decl_75 y L) (φ : T →+ G) (z : G) {S : Set T} {W : ℕ} (hW : (2 * (2 * e) + 1) ^ Fintype.card ι ≤ W) (p : AuxStruct153 e ι)
    (h : ∀ a ∈ aux_sym_7815 S W, p ⬝ᵥ aux_sym_176 e (y (φ a + z)) = 0) : ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ aux_sym_176 e (y (φ a + z)) = 0 := fun a m => by
  have c' : aux_decl_75 (fun a => y (φ a)) L := ⟨fun _ => aux_sym_1945.ne _, fun a b => by rw [map_add, map_sub]; exact aux_sym_1945.add _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_1945.ne (φ a - z))
  obtain ⟨q, hq⟩ := aux_sym_3764 (aux_sym_5526 (y := fun a => y (φ a)) p (fun u => ∏ i, fun a => aux_decl_3 L (y (φ a)) (y z) (u i, j)) (fun u => prod_lem_85 _ fun i =>
    aux_sym_5526 (fun w => L (u i, j) w * aux_sym_176 2 (y z) w.2) _ (fun w => Submodule.subset_span ⟨w.1, rfl⟩) fun a => Finset.sum_congr rfl fun w _ => by unfold aux_sym_4751; ring) fun _ => rfl)
  have k : ∀ a, ∃ c ≠ 0, (fun w => q w.1) ⬝ᵥ aux_sym_4751 (aux_sym_176 (2 * e) (y (φ a))) (aux_sym_176 0 (y (φ a))) = (c * y (φ a - z) j) ^ e * p ⬝ᵥ aux_sym_176 e (y (φ a + z)) := fun a =>
    (aux_sym_1945.add (φ a) z).imp fun c h => ⟨h.1, Eq.trans (by simp [dotProduct, aux_sym_4751, aux_sym_176, Fintype.sum_prod_type]) ((hq a).symm.trans (by
      simp only [Finset.prod_apply, h.2, Pi.smul_apply, smul_eq_mul, aux_sym_4751, dotProduct, aux_sym_176, Finset.prod_mul_distrib, Finset.mul_sum, Finset.prod_const, Finset.card_fin]
      exact Finset.sum_congr rfl fun _ _ => by ring))⟩
  obtain ⟨c, c0, e1⟩ := k a
  refine (mul_eq_zero.1 (e1.symm.trans (aux_sym_7120 ι ι T _ _ L L _ 0 _ S c' c' (fun a ⟨l, h1, h2⟩ => ?_) a m))).resolve_left (pow_ne_zero _ (mul_ne_zero c0 hj))
  obtain ⟨c, -, e2⟩ := k a
  rw [e2, h a ⟨l, h1.trans (by simpa using hW), h2⟩, mul_zero]
theorem aux_sym_4696 (k : aux_sym_789) [FiniteDimensional ℚ k] (s : Q ≃+* Q) : ∃ F : aux_sym_789, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ Module.finrank ℚ k ^ 2 ∧ ∀ z ∈ k, z ∈ F ∧ s z ∈ F := by
  have e := (k.equivMap s.toRingHom.toRatAlgHom).toLinearEquiv
  have := e.finiteDimensional
  exact ⟨k ⊔ k.map s.toRingHom.toRatAlgHom, inferInstance, (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.finrank_eq, sq]),
    fun z m => ⟨le_sup_left (a := k) m, le_sup_right (a := k) ⟨z, m, rfl⟩⟩⟩
end aux_sym_3085.P.IntermediateFieldMatrixNs4

open aux_sym_3085 aux_sym_3085.P.IntermediateFieldMatrixNs4 Matrix in
theorem aux_sym_3085.P.aux_sym_2458 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (aux_sym_7120 : aux_sym_3085.cardDef_32) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (mod : aux_sym_3085.auxDef_229) (aux_sym_3716 : aux_sym_3085.auxDef_10684) (aux_sym_2923 : aux_sym_3085.matrixDetFinrankDef) (aux_sym_6351 : aux_sym_3085.auxDef_6918) (aux_sym_7988 : aux_sym_3085.cardDef_63)
    (lex : aux_sym_3085.detLogFinsetDef) (val : aux_sym_3085.auxDef_663) (aux_sym_5630 : aux_sym_3085.auxDef_5391) (aux_sym_6359 : aux_sym_3085.matrixPrimeCardDef) (aux_sym_7274 : aux_sym_3085.auxDef_4219) : aux_sym_3085.finrankPrimeDef_3 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ aux_sym_5355 k' s l Z b ζ S t U aux_sym_2730 fd aux_sym_5944 ⟨t0, aux_sym_4540, hS, hU⟩ aux_sym_7269 ⟨P, hP, aux_sym_6589⟩ pl lb h_step_39750 h_step_36945 aux_sym_6407 aux_sym_446
  by_contra aux_sym_3389
  obtain ⟨L, G, eq, aux_sym_543, -⟩ := mod ι T D k R β x ξ τ aux_sym_5355
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := ql T _ (aux_sym_3716 ι T D k R β x ξ τ aux_sym_5355 L G eq).1.2
  have aux_sym_9241 : ∀ i, AuxStruct101 k' (L i) := fun i j => aux_sym_2730 (eq.aux_sym_9241 i j)
  obtain ⟨⟨L', aux_sym_1945⟩, h_step_55294⟩ := aux_sym_5630 ι T x L s eq.aux_sym_8728
  replace h_step_55294 := h_step_55294 _ (aux_sym_7274 ι T D k R β x ξ τ aux_sym_5355)
  have C0 := aux_sym_7488.2.1 2 R
  have aux_sym_2639 := (aux_sym_7488.2.2.1 2 R _ le_rfl).trans (aux_sym_7488.1 _ 3 R R le_rfl le_rfl)
  have aux_sym_6929 := aux_sym_7488.1 3 4 R R (by norm_num) le_rfl
  generalize aux_sym_8248 2 R = C at h_step_55294 C0 aux_sym_2639
  generalize aux_sym_8248 3 R = E at aux_sym_446 aux_sym_2639 aux_sym_6929
  generalize aux_sym_8248 4 R = E' at aux_sym_7269 aux_sym_6929
  have aux_sym_1305 : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have aux_sym_1247 := pl.two_le
  have n1 := aux_sym_5355.le.1
  have cd := Fintype.card_prod ι ι
  obtain ⟨n, Pm, hn, aux_sym_5410, hE⟩ := aux_sym_6359 ι T x L k' l b ζ eq.aux_sym_8728 aux_sym_5355.inj pl aux_sym_3389 lb h_step_39750 h_step_36945 aux_sym_9241 aux_sym_6407
  generalize Fintype.card ι = g at n1 cd hn hE
  obtain ⟨ν, h1, h2⟩ := aux_le_lem_2576 (C := C) (Z := Z) (n := g) (by omega) (by omega) aux_sym_2639 (by omega)
  obtain ⟨X, aux_sym_4936⟩ : ∃ X, X = 2 ^ ν := ⟨_, rfl⟩
  rw [← aux_sym_4936] at h1 h2
  have aux_sym_7375 : 3 * C ≤ X := (Nat.mul_le_mul_right C (by omega)).trans h1
  have ZX : Z ≤ X := (Nat.le_mul_of_pos_right Z (by omega)).trans h1
  have aux_sym_7812 : l * g + 1 ≤ X := lt_of_lt_of_le (Nat.mul_lt_mul'' (by omega) (by omega)) h1
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩ := aux_lem_805 (C := C) (l := l) (n := g) aux_sym_4936 (by omega) (by omega) (by omega) (by omega)
  have x0 : 0 < X := by omega
  have aux_sym_9569 : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m * (t + 1) ≤ U := fun m h => le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.pow_le_pow_right x0 h).trans (h2.trans (Nat.pow_le_pow_right (by omega) aux_sym_6929))) (by linarith)) aux_sym_7269
  have aux_sym_1023 : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m ≤ U := fun m h => (le_mul_of_one_le_right (by positivity) (by linarith)).trans (aux_sym_9569 m h)
  obtain ⟨W, h_step_35953⟩ : ∃ W, W = (X ^ 199) ^ (g * g) := ⟨_, rfl⟩
  obtain ⟨F, aux_sym_5389, aux_sym_4399, hF⟩ := aux_sym_4696 k' s
  replace aux_sym_4399 := aux_sym_4399.trans (Nat.pow_le_pow_left (show _ ≤ X by omega) 2)
  have h_step_25314 : Module.finrank ℚ k' ≤ X ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero X)
  have h_step_35949 : ∀ a ∈ aux_sym_7815 S W, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b m => (h b m).elim (fun h => AddSubgroup.subset_closure h) fun h => neg_mem_iff.1 (AddSubgroup.subset_closure h)
  have h_step_53525 : ∀ a ∈ AddSubgroup.closure (insert b S), aux_sym_9773 k' (x a) := fun a m => by
    have h_step_15250 : aux_sym_9773 k' (x 0) := aux_sym_543.imp fun _ h => ⟨fun i => aux_sym_2730 (h.1 i), h.2⟩
    induction m using AddSubgroup.closure_induction with
    | mem a h => exact h.elim (fun e => e ▸ aux_sym_6407) fun h => (hS a h).1
    | zero => exact h_step_15250
    | add a a' _ _ h h' => exact ((aux_sym_9845 ι T x L eq.aux_sym_8728).2 k' aux_sym_9241 a a' h h').1
    | neg a _ h => exact zero_sub a ▸ ((aux_sym_9845 ι T x L eq.aux_sym_8728).2 k' aux_sym_9241 0 a h_step_15250 h).2
  have hh : ∀ a ∈ aux_sym_7815 S W, ∀ (m : ℕ) w, w = a + m • b → ∀ n ≤ X ^ 33, ht (x (n • w)) ≤ 2 * U ∧ aux_sym_9773 k' (x (n • w)) := by
    rintro a h m _ rfl n hn
    refine ⟨(hU _).trans ?_, h_step_53525 _ (nsmul_mem (add_mem (AddSubgroup.closure_mono (Set.subset_insert _ _) (h_step_35949 a h))
      (nsmul_mem (AddSubgroup.subset_closure (Set.mem_insert _ _)) _)) _)⟩
    rw [← natCast_zsmul, aux_sym_1323, aux_sym_1492 a _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, pl.pos, lb⟩).nsmul, two_mul, Int.cast_natCast]
    refine add_le_add ((mul_le_mul_of_nonneg_left (aux_sym_4257 S W t t0 (fun a h => (hS a h).2) a h) (sq_nonneg _)).trans (le_trans ?_ (aux_sym_9569 (66 + 398 * (g * g)) (by omega)))) le_rfl
    rw [← mul_assoc]
    exact mul_le_mul (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)).trans_eq (by rw [h_step_35953]; ring)) (by linarith) t0 (by positivity)
  have h_step_48525 : ∀ a ∈ aux_sym_7815 S W, ∀ (m : ℕ) w, w = a + m • b → ht (x w) ≤ 2 * U ∧ aux_sym_9773 k' (x w) := fun a h m w e => one_nsmul w ▸ hh a h m w e 1 (pow_pos x0 _)
  have yb : ∀ (m : ℕ) c, c = m • b → ∀ w ∈ aux_sym_92 (aux_sym_7815 S W) c, ∀ n ≤ X ^ 33, ht (aux_sym_4166 x s (n • w)) ≤ 4 * U ∧ aux_sym_9773 F (aux_sym_4166 x s (n • w)) := by
    rintro m _ rfl _ ⟨a, h, rfl⟩ n hn
    have a1 := hh a h 0 a (by simp) n hn
    have a2 := hh a h m _ rfl n hn
    refine ⟨((hk _ _ _ _).2.2.2.1 (eq.aux_sym_8728.ne _) fun z => eq.aux_sym_8728.ne _ (funext fun i => (map_eq_zero s).1 (congrFun z i))).trans_le
      ((add_le_add a1.1 (((hk _ ι _ (x 0)).2.2.1 s.toRingHom).trans_le a2.1)).trans_eq (by ring)), aux_lem_29499 hF a1.2 a2.2⟩
  generalize 198 * ν * (g * g) + 1 = J at m1 aux_sym_9946
  have aux_sym_1352 : ∀ i ≤ J * (4 * X ^ 11), i * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧ C * X ^ 66 + i * (X ^ 84 * (2 * l)) + 1 ≤ X ^ 198 := fun i h =>
    have a := (Nat.mul_le_mul_right _ h).trans m1
    ⟨a, le_trans (add_le_add (add_le_add le_rfl (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right (X ^ 66) a))) le_rfl) aux_sym_1112⟩
  obtain ⟨r1, r2⟩ := aux_sym_7988 _ _ (aux_sym_4166 x s) (aux_sym_92 (aux_sym_7815 S W) 0) (C * X ^ 66) (X ^ 84 * (2 * l)) (4 * X ^ 11) J aux_sym_1945.ne ⟨_, 0, ⟨[], Nat.zero_le _, by simp, rfl⟩, rfl⟩
  rw [cd] at r1 r2
  obtain ⟨i, hi, hr⟩ := r2 (by positivity) ((Nat.pow_le_pow_left (aux_sym_1352 _ le_rfl).2 _).trans_lt aux_sym_9946)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_1352 (i + 1) hi
  obtain ⟨c, c0, hc⟩ := h_step_55294 (33 * ν) ((i + 1) * (X ^ 18 * (2 * l))) (C * X ^ 66) (by rw [aux_sym_8362])
  rw [aux_sym_3185, aux_sym_8362, show (i + 1) * (X ^ 18 * (2 * l)) * X ^ 66 + C * X ^ 66 = C * X ^ 66 + i * (X ^ 84 * (2 * l)) + X ^ 84 * (2 * l) by ring] at hc
  rw [add_one_mul, ← add_assoc] at aux_sym_5555
  have aux_sym_3657 : (i + 1) * (X ^ 18 * (2 * l)) + C * X ^ 66 ≤ X ^ 67 := (add_le_add aux_sym_5336 le_rfl).trans (by rw [← one_add_mul, pow_succ' X 66]; exact Nat.mul_le_mul_right _ (by omega))
  generalize C * X ^ 66 + i * (X ^ 84 * (2 * l)) = K at hr hc aux_sym_5555
  generalize (i + 1) * (X ^ 18 * (2 * l)) = a₁ at hc aux_sym_3657
  generalize C * X ^ 66 = b₁ at hc aux_sym_3657
  have aux_sym_7754 : ∀ d d', auxDef_778 (K + X ^ 84 * (2 * l)) (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) d) = auxDef_778 (K + X ^ 84 * (2 * l)) (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) d') →
      ∀ f ∈ submoduleDef_75 (K + X ^ 84 * (2 * l)) (aux_sym_4166 x s), (∀ z ∈ aux_sym_92 (aux_sym_7815 S W) d, f z = 0) → ∀ z ∈ aux_sym_92 (aux_sym_7815 S W) d', f z = 0 := by
    rintro d d' e f hf h _ ⟨a, m, rfl⟩
    obtain ⟨p, hp⟩ := aux_sym_3764 hf
    have ad : ∀ a, (AddMonoidHom.id T).prod (.id T) a + (0, d) = (a, a + d) := fun a => Prod.ext (add_zero a) rfl
    refine (hp _).trans (e.ge (fun q h => h _ ⟨a, h_step_35949 a m, rfl⟩) p ?_)
    rintro _ ⟨a', m', rfl⟩
    have := aux_lem_356 aux_sym_7120 aux_sym_1945 ((AddMonoidHom.id T).prod (.id T)) (0, d) (W := W) (by rw [cd, h_step_35953]; exact Nat.pow_le_pow_left (by omega) _) p
      (fun a m => by rw [ad, ← hp]; exact h _ ⟨a, m, rfl⟩) a' m'
    rwa [ad] at this
  have e0 := aux_sym_446 (K + X ^ 84 * (2 * l)) (((Nat.le_succ _).trans aux_sym_5555).trans ((Nat.pow_le_pow_right x0 (Nat.le_add_right _ _)).trans h2))
  obtain ⟨r, j, z, z', aux_sym_5656, hz, d1, d2, sp⟩ := aux_sym_6351 _ _ (fun J z => c z * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ z J) (aux_sym_92 (aux_sym_7815 S W) b) (aux_sym_92 (aux_sym_7815 S W) 0) fun p =>
    have m := aux_sym_5526 p _ (fun J => hc.le (Submodule.subset_span ⟨J, rfl⟩)) fun _ => rfl
    ⟨aux_sym_7754 _ _ e0 _ m, aux_sym_7754 _ _ e0.symm _ m⟩
  replace aux_sym_5656 : r = aux_sym_332 (K + X ^ 84 * (2 * l)) (aux_sym_4166 x s) (aux_sym_92 (aux_sym_7815 S W) 0) := aux_sym_5656.trans (by
    rw [aux_sym_332, aux_decl_667 (y := aux_sym_4166 x s) Subtype.val, ← hc, Submodule.map_span, ← Set.range_comp]; rfl)
  obtain ⟨aux_sym_6612, -, aux_sym_1252⟩ := r1 (K + X ^ 84 * (2 * l))
  rw [← aux_sym_5656] at aux_sym_6612 aux_sym_1252 hr
  have aux_sym_8942 : Real.log r ≤ U := (Real.log_le_self r.cast_nonneg).trans (le_trans
    (by exact_mod_cast aux_sym_1252.trans ((Nat.pow_le_pow_left aux_sym_5555 _).trans_eq (pow_mul _ _ _).symm)) (aux_sym_1023 (198 * (g * g)) (by omega)))
  have : Nonempty aux_sym_3574 := ⟨AbsoluteValue.trivial⟩
  choose! v s' v1 v2 v3 using aux_sym_6589
  have h_step_44457 : ∀ (m : ℕ) d, d = m • b → ∀ z : Fin r → T × T, (∀ i, z i ∈ aux_sym_92 (aux_sym_7815 S W) d) → (of fun i l => c (z i) * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ (z i) (j l)).det ≠ 0 → ∀ P' ⊆ P,
      ∑ p ∈ P', aux_sym_7622 (v p) (of fun i l => c (z i) * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ (z i) (j l)) ≤ X ^ 2 * (r * (5 * X ^ 67 * U)) := fun m d e z hz dt P' aux_sym_6682 => by
    have a1 := fun i => yb m d e _ (hz i) _ le_rfl
    have a2 := fun i => yb m d e _ (hz i) 1 (pow_pos x0 _)
    simp only [one_nsmul] at a2
    refine ((aux_sym_2923 F r (X ^ 2) _ aux_sym_5389 aux_sym_4399 dt fun i => aux_lem_26636 (c0 _) j (aux_lem_21944 (aux_lem_3858 _ (a1 i).2) (aux_lem_3858 _ (a2 i).2))).1 P' v fun p m => v1 p (aux_sym_6682 m)).trans ?_
    have a3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (aux_sym_10077 hk (aux_sym_1945.ne _) (aux_sym_1945.ne _) (c0 (z i)) j (a1 i).1 (a2 i).1).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_3657) (by linarith))
    rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_pow] at a3
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((add_le_add a3 (mul_le_mul_of_nonneg_left (aux_sym_8942.trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (n := 67) (Nat.one_le_cast.2 x0)))) r.cast_nonneg)).trans_eq (by ring)) (by positivity)
  have aux_sym_8407 := h_step_44457 1 b (one_nsmul b).symm z (fun i => (hz i).1) d1
  have aux_sym_6691 := h_step_44457 0 0 (zero_nsmul b).symm z' (fun i => (hz i).2) d2
  choose a ha aux_sym_10896 using fun i => (hz i).1
  choose a' ha' ea' using fun i => (hz i).2
  obtain rfl : (fun i => (a i, a i + b)) = z := funext aux_sym_10896
  obtain rfl : (fun i => (a' i, a' i)) = z' := funext fun i => (congrArg (Prod.mk (a' i)) (add_zero (a' i)).symm).trans (ea' i)
  choose aux_sym_4775 cc h_step_7650 c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 using fun i => hE (a i)
  have h_step_16214 : ∀ j, ∀ a ∈ aux_sym_7815 S W, ∀ (m : ℕ) w, w = a + m • b → aux_sym_9773 k' (Pm j *ᵥ aux_sym_176 (2 * l) (x w)) := fun j a h m w e => of_matrix_lem_323 (aux_sym_5410 j) (aux_lem_3858 (2 * l) (h_step_48525 a h m w e).2)
  have aux_sym_3549 : ∀ i, cc i ∈ k' := fun i => aux_sym_6600 (h_step_16214 _ _ (ha i) 0 _ (by simp)) (aux_sym_10146 i)
  refine aux_sym_216 (e := fun p => ∑ i, |Real.log (v p (cc i))|) (Δ := fun p => aux_sym_7622 (v p) (of fun i l => c (a i, a i + b) * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ (a i, a i + b) (j l)) +
    aux_sym_7622 (v p) (of fun i l => c (a' i, a' i) * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ (a' i, a' i) (j l))) aux_sym_6612 (by omega) (show l ≤ X by omega) (by omega) ZX (aux_sym_1023 3 (by omega)) hP (fun p m ne => aux_decl_367 (s := s) (k := k') (c := cc) (j := aux_sym_4775) (ζ := h_step_7650) (v1 p m).1 pl ne (v1 p m).2.1 (v1 p m).2.2
    (fun z h h' => by rw [← v3 p m z h]; exact v2 p m z h') hF ((val F _ aux_sym_5389 aux_sym_4399).1 p _ (v1 p m)).1 ((val k' _ fd h_step_25314).1 p _ (v1 p m)).2 ((val F _ aux_sym_5389 aux_sym_4399).1 p _ (v1 p m)).2
    (fun j i => Pm j *ᵥ aux_sym_176 _ (x (a i))) (fun j i => Pm j *ᵥ aux_sym_176 _ (x (a i + b))) (fun j i => Pm j *ᵥ aux_sym_176 _ (x (a' i))) (fun j i => h_step_16214 j _ (ha i) 1 _ (by simp))
    (fun j i => h_step_16214 j _ (ha' i) 0 _ (by simp)) (fun i => ⟨aux_sym_3549 i, c1 i, c2 i, aux_sym_10146 i, aux_sym_10046 i⟩) aux_sym_6612 ((Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left aux_sym_7812 3))).trans aux_sym_6905)
    (hr.trans (Nat.mul_le_mul_left _ (aux_le_lem_5459 (Set.subset_union_right (s := aux_sym_92 (aux_sym_7815 S W) b))))) fun j₀ μ ϖ I =>
      lex _ _ (aux_sym_4166 x s) (aux_sym_92 (aux_sym_7815 S W) b ∪ aux_sym_92 (aux_sym_7815 S W) 0) p (v p) r K (X ^ 84) (2 * l) (fun l w => c w * row (aux_sym_4166 x s) (X ^ 33) a₁ b₁ w (j l))
        (fun i => (a i, a i + b)) (fun i => (a' i, a' i)) (fun w => μ * Pm j₀ *ᵥ aux_sym_176 _ (x w.1))
        (fun w => s ∘ (μ * Pm j₀ *ᵥ aux_sym_176 _ (x w.2))) ϖ I (v1 p m) aux_sym_1945.ne (fun i => ⟨.inl (hz i).1, .inr (hz i).2⟩) d1 d2 (fun f h => sp f (hc.ge h)) (mem_of_matrix_lem_15 (Pm j₀) μ))
    (fun P' aux_sym_6682 => ?_) fun P' aux_sym_6682 => Finset.sum_add_distrib.trans_le ((add_le_add (aux_sym_8407 P' aux_sym_6682) (aux_sym_6691 P' aux_sym_6682)).trans_eq (two_mul _).symm)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ((val k' _ fd h_step_25314).2 _ (aux_sym_3549 i) (c1 i) P' v fun p m => v1 p (aux_sym_6682 m)).trans ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have h_step_13506 : (l : ℝ) * g + 1 ≤ X := by exact_mod_cast aux_sym_7812
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((aux_sym_4544 i _ fun m => (h_step_48525 _ (ha i) m _ rfl).1).trans (mul_le_mul (Nat.cast_le.2 (by omega))
    ((add_le_add le_rfl ((pow_le_pow_left₀ (by positivity) h_step_13506 2).trans (aux_sym_1023 2 (by omega)))).trans_eq (by ring)) (by positivity) X.cast_nonneg)) (by positivity)
