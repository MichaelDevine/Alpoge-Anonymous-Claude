import Proofs.Valuation.ValuationDerivationSum

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lem_621 {w : Valuation F Γ} {δ q : F → F} (ap : aux_sym_49 2 w δ) (fr : AuxStruct248 w δ q) (aux_sym_6544 : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * aux_sym_4775 D δ g h) ≤ Y) (h2 : w (c * aux_sym_165 D g) ≤ Y) (h3 : w (c * aux_sym_165 D h) ≤ Y) :
    w (c ^ 2 * aux_sym_198 D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [aux_sym_6544, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * aux_sym_198 D δ q (-g) h = (c * aux_sym_4775 D δ g h - (δ g + δ (-g)) / (2 * g) * (c * aux_sym_165 D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * aux_sym_165 D h) ^ 2 + q h / h ^ 2 * (c * aux_sym_165 D g) ^ 2 + c * aux_sym_165 D g * (c * aux_sym_165 D h) := by
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem aux_lem_11073 (hD : auxDef_4473) : auxDef_11994 := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr aux_sym_7933 l1 ⟨σ, E, h_step_6593, h_step_38355, aux_sym_3392⟩
  have aux_sym_4960 := hS K F D u s w δ q h2 ap fr
  have aux_sym_6544 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, aux_sym_8753, aux_sym_10939⟩ := (aux_sym_10621 s (w.map_add_lt aux_sym_7933 l1)).resolve_left fun c => aux_sym_7933.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_step_5375 : w (u 3 / u 2) = 1 := by rw [map_div₀, aux_sym_10939.trans aux_sym_8753.symm, div_self (pos v2).ne']
  have h_step_1179 := lt v2 (aux_sym_8753 ▸ aux_sym_7933)
  have aux_sym_7269 : ∀ {a b : F}, w a < aux_sym_4 w u → w b = aux_sym_4 w u → w (a + b) = aux_sym_4 w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ aux_sym_5734 D w δ u → aux_sym_344 w u G < aux_sym_5734 D w δ u :=
    fun e hf hk => by
      rw [aux_sym_344, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 aux_sym_4960.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have aux_sym_10535 : ∀ G, aux_sym_344 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prod_eq_of_valuation_lem_10 w u 1
  have R : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 ≤ aux_sym_5734 D w δ u := by
    by_cases z : aux_sym_6 D w u < aux_sym_2 D w u
    · rw [aux_sym_4960.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ auxDef_5698 D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.aux_decl_290 (Equiv.swap 1 i.succ)) w (by rw [eq_of_valuation_lem_306]; exact hi)).1
      rw [aux_sym_9759] at this
      fin_cases i
      · exact z (by rw [aux_sym_7863, aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85] at hi; exact hi)
      · exact this.ne (aux_sym_7269 aux_sym_7933 aux_sym_8753)
      · exact this.ne (aux_sym_7269 aux_sym_7933 aux_sym_10939)
    have : aux_sym_6 D w u ≤ aux_sym_2 D w u := max_le (aux_le_lem_9175 _ _ _ _) (aux_le_lem_9175 _ _ _ _)
    calc _ ≤ (aux_sym_2 D w u * aux_sym_2 D w u) ^ 7 := by gcongr
      _ = aux_sym_2 D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ aux_sym_5734 D w δ u := by rw [aux_sym_5734, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ aux_sym_6 D w u → w (aux_sym_241 D u i j 3 * aux_sym_241 D u k l 3) ^ 7 ≤ aux_sym_5734 D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← eq_of_valuation_lem_247 aux_sym_10939, ← eq_of_valuation_lem_247 aux_sym_10939]; gcongr; exact aux_le_lem_9175 _ _ _ _) R
  suffices h : ∃ E' M, auxDef_4460 D w δ q u E' ∧ aux_sym_344 w u (E' - M) < aux_sym_5734 D w δ u ∧
      w M = w (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E h_step_6593 h_step_38355).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 aux_sym_4960.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [prod_eq_of_valuation_lem_10, h_step_6593] at aux_sym_3392
    rw [aux_sym_10535] at a c
    rw [← w.map_eq_of_sub_lt (aux_lt_lem_151 (a.trans_eq aux_sym_3392.symm))] at aux_sym_3392
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (aux_lt_lem_151 (c.trans_eq aux_sym_3392.symm)), m, ← aux_sym_10535, aux_sym_344,
      show (∏ i, u i) ^ 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (aux_sym_241 D u 0 1 3 * aux_sym_241 D u 1 3 3) by
          rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 1 / u 3) = x; generalize aux_sym_165 D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, h_step_5375, one_pow, one_mul, map_mul] at aux_sym_3392
    rwa [eq_of_valuation_lem_247 aux_sym_10939, eq_of_valuation_lem_247 aux_sym_10939]
  obtain ⟨aux_sym_9003, aux_sym_6212⟩ := s.aux_eq_zero_lem_2035
  by_cases N : aux_sym_7087 D w u
  · have h_step_31829 := s.off 0 1 (by decide)
    have h_step_39727 : w (u 0) = w (u 1) := aux_lem_28390 (by rw [add_comm]; exact N.2.1)
    have aux_sym_4072 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_step_39727, div_self (pos v1).ne']
    have aux_sym_6407 : (u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) + u 0 * aux_sym_165 D (u 0 / u 1) / u 3 := by
      rw [aux_eq_lem_13914 h_step_31829 v3, aux_eq_lem_13914 v1 v3, aux_eq_lem_13914 v0 v1, map_add]; field_simp; ring
    have aux_sym_8407 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.aux_decl_324
    have on : aux_sym_165 D (-(u 1 / u 3)) = aux_sym_165 D (u 1 / u 3) := by simp [aux_sym_165, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, h_step_5375, one_mul]⟩
    have e : aux_sym_1012 D δ q u / u 0 - u 3 / u 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * aux_sym_198 D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [aux_sym_1012, neg_div, aux_sym_8407, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, aux_sym_6407]
      generalize aux_sym_198 D δ q _ _ = f; generalize aux_sym_165 D (u 1 / u 3) = x; generalize aux_sym_165 D (u 0 / u 1) = y
      field_simp; ring
    have Z := aux_sym_4960.2.2 N.1
    have key : ∀ y : F, aux_sym_344 w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < aux_sym_5734 D w δ u → w (u 1 * aux_sym_8883 D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3)) ≤ w y → w (u 0 * aux_sym_165 D (u 0 / u 1) / u 3) ≤ w y →
        aux_sym_344 w u (aux_sym_1012 D δ q u / u 0 - u 3 / u 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2)) < aux_sym_5734 D w δ u := fun y h a b c => by
      have := aux_lem_621 (D := D) ap fr aux_sym_6544 (div_ne_zero v1 v3) (div_ne_zero h_step_31829 v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold aux_sym_8883; generalize aux_sym_4775 D δ _ _ = j; field_simp) b (aux_sym_6407 ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, aux_sym_10535, aux_sym_10535, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have aux_sym_5336 := key (u 1 * aux_sym_8883 D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize aux_sym_8883 D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, aux_sym_4072, h_step_5375, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_step_1179 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), aux_sym_10939]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [aux_sym_6248, if_pos N])) le_rfl
    have aux_sym_5555 := key ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * aux_sym_241 D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, aux_sym_4072, h_step_5375, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [aux_sym_43, h_step_39727, aux_sym_8753, aux_sym_10939, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, aux_sym_10939, ← eq_of_valuation_lem_247 aux_sym_10939]
          have := aux_le_lem_9175 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * aux_sym_2 D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have aux_sym_3657 := key (u 0 * aux_sym_165 D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := aux_sym_241 D u 0 1 3 * aux_sym_241 D u 0 1 3) (by rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, h_step_5375, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_step_1179 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (aux_sym_5336 a b); have c2 := fun a b => c (aux_sym_5555 a le_rfl b); have aux_sym_10146 := fun a b => c (aux_sym_3657 a b le_rfl)
    generalize w (u 1 * aux_sym_8883 D δ u) = x at c1 c2 aux_sym_10146
    generalize w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3)) = y at c1 c2 aux_sym_10146
    generalize w (u 0 * aux_sym_165 D (u 0 / u 1) / u 3) = z at c1 c2 aux_sym_10146
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => aux_sym_10146 (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => aux_sym_10146 b (a.trans b)
  · have t0 : aux_sym_7863 0 u = u := by ext i; simp [aux_sym_7863]
    have aux_sym_4725 : auxDef_4460 D w δ q (u ∘ Equiv.swap 0 2) (aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [aux_sym_9759]; exact aux_sym_8753, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, aux_sym_7269 l1 aux_sym_8753]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, aux_sym_7269 aux_sym_7933 aux_sym_8753]; exact aux_sym_7933.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.aux_decl_324, w.map_neg]
        rw [aux_sym_7863, eq_of_valuation_lem_306, eq_of_valuation_lem_306, aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85, eq_of_valuation_lem_85, eq_of_valuation_lem_85, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have aux_sym_6691 := ((hN K F D _ (s.aux_decl_290 _) w δ q h2 ap fr).2 _ aux_sym_4725).1
    rw [aux_sym_4960.2.1, aux_sym_344, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at aux_sym_6691
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨aux_sym_7933, aux_sym_8753, aux_sym_10939, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((aux_sym_7269 aux_sym_7933 aux_sym_8753).trans aux_sym_8753.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((aux_sym_7269 aux_sym_7933 aux_sym_10939).trans aux_sym_10939.symm)
    refine (aux_lem_26485 w u 1 _ (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' h_step_1179 (by norm_num)) aux_sym_6691
      rw [aux_sym_9676, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize aux_sym_260 D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 1 / u 3) = x; generalize aux_sym_165 D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, h_step_5375, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (aux_sym_8753 ▸ l1)).le).trans_lt h_step_1179

end aux_sym_5167.aux_sym_6426
