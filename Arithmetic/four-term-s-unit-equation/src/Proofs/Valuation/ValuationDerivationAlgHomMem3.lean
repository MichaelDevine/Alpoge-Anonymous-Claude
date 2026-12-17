import Proofs.Valuation.ValuationDerivationAlgHomLe5

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_mem_lem_1130 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem aux_lem_13841 [IsAlgClosed K] [CharZero K] (hS : auxDef_180) {u : Fin 4 → F} (s : aux_sym_9970 D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : aux_sym_49 2 w δ) (fr : AuxStruct248 w δ q) (N : aux_sym_7087 D w u) (un : ∀ i, w (u i) = aux_sym_4 w u)
    (hX : aux_sym_5734 D w δ u < aux_sym_2 D w u ^ 14) :
    aux_sym_344 w u (aux_sym_1012 D δ q u / u 0 - u 3 / u 2 * (aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 2)) < aux_sym_5734 D w δ u := by
  have aux_sym_4960 := hS K F D u s w δ q h2 ap fr
  have aux_sym_6544 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have aux_sym_8753 := un 2; have aux_sym_10939 := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_step_5375 : w (u 3 / u 2) = 1 := by rw [map_div₀, aux_sym_10939.trans aux_sym_8753.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ aux_sym_5734 D w δ u → aux_sym_344 w u G < aux_sym_5734 D w δ u :=
    fun e hf hk => by
      rw [aux_sym_344, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 aux_sym_4960.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have aux_sym_10535 : ∀ G, aux_sym_344 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prod_eq_of_valuation_lem_10 w u 1
  have h_step_31829 := s.off 0 1 (by decide)
  have h_step_39727 : w (u 0) = w (u 1) := aux_lem_28390 (by rw [add_comm]; exact N.2.1)
  have aux_sym_4072 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_step_39727, div_self (pos v1).ne']
  have aux_sym_6407 : (u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) + u 0 * aux_sym_165 D (u 0 / u 1) / u 3 := by
    rw [aux_eq_lem_13914 h_step_31829 v3, aux_eq_lem_13914 v1 v3, aux_eq_lem_13914 v0 v1, map_add]; field_simp; ring
  have aux_sym_8407 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.aux_decl_324
  have on : aux_sym_165 D (-(u 1 / u 3)) = aux_sym_165 D (u 1 / u 3) := by simp [aux_sym_165, neg_div_neg_eq]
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
  have h_step_28513 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans aux_sym_8753.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < aux_sym_5734 D w δ u →
      aux_sym_344 w u G < aux_sym_5734 D w δ u := fun e hf hk => by rwa [aux_sym_344, e, map_mul, hf, one_mul]
  have aux_sym_10411 : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ aux_sym_5734 D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < aux_sym_5734 D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using aux_sym_4960.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have aux_sym_5336 := key (u 1 * aux_sym_8883 D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize aux_sym_8883 D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, aux_sym_4072, h_step_5375, h_step_28513, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u 3 ^ 3) = aux_sym_6248 D w δ u := by
          rw [aux_sym_6248, if_pos N, map_mul, map_pow w (u 3), aux_sym_10939]
        have a : aux_sym_6248 D w δ u ^ 14 ≤ aux_sym_5734 D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8 ≤ aux_sym_5734 D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [aux_sym_43, un 0, un 1, aux_sym_8753, aux_sym_10939, max_self, min_self, div_self (aux_sym_10939 ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact aux_sym_10411 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have aux_sym_5555 := key ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * aux_sym_241 D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, aux_sym_4072, h_step_5375, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [aux_sym_43, un 0, un 1, aux_sym_8753, aux_sym_10939, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, aux_sym_10939, un 1, ← eq_of_valuation_lem_247 aux_sym_10939]
        have := aux_le_lem_9175 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * aux_sym_2 D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have aux_sym_3657 := key (u 0 * aux_sym_165 D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := aux_sym_241 D u 0 1 3 * aux_sym_241 D u 0 1 3) (by rw [P]; unfold aux_sym_241; generalize aux_sym_165 D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, h_step_5375, h_step_28513, one_pow, mul_one])
    (by have a : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 ≤ aux_sym_5734 D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← eq_of_valuation_lem_247 aux_sym_10939, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (aux_sym_10411 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (aux_sym_5336 a b); have c2 := fun a b => c (aux_sym_5555 a le_rfl b); have aux_sym_10146 := fun a b => c (aux_sym_3657 a b le_rfl)
  generalize w (u 1 * aux_sym_8883 D δ u) = x at c1 c2 aux_sym_10146
  generalize w ((u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3)) = y at c1 c2 aux_sym_10146
  generalize w (u 0 * aux_sym_165 D (u 0 / u 1) / u 3) = z at c1 c2 aux_sym_10146
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => aux_sym_10146 (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => aux_sym_10146 b (a.trans b)

theorem aux_le_lem_1649 {u : Fin 4 → F} (s : aux_sym_9970 D u) {B : Set F} (hB : aux_sym_363 u ⊆ B)
    (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (aux_sym_9748 ((C.S e.1).w e.2 (u i))) (aux_sym_9748 ((C.S e.1).w e.2 (u j))) ≤ aux_sym_9748 ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, aux_sym_2167, -, -, -, h3⟩)
  · simp [aux_eq_zero_lem_955 f (hB (.inl ⟨i, rfl⟩)), aux_eq_zero_lem_955 f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (aux_mem_lem_1255 (by norm_num) ha))).1
    rw [m _ (mem_of_derivation_lem D _ u i), m _ (mem_of_derivation_lem D _ u j), m _ (aux_mem_lem_1130 _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → aux_sym_9748 (v (u k)) ≤ aux_sym_9748 (v (u i + u j)) := fun k c =>
      (((aux_sym_2097 (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [aux_sym_2167.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end aux_sym_5167.aux_sym_6426
