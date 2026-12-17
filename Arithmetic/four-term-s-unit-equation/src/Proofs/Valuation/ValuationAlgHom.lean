import Proofs.Valuation.ValuationDerivationFinsetEq

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

theorem aux_lem_11836 : auxDef_13515 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, AuxNs1828 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.fld_2792 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (aux_lt_lem_1300 _).1 (C.S x).aux_sym_1668 h.1
  choose q0 hq using hq
  have low := fun x => (aux_lem_12508 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.aux_decl_308 s hB x).some).1
  have out := C.aux_sym_10485 (fun x => ¬ auxDef_5698 D (C.S x).aux_sym_6643 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : auxDef_5698 D ((C.S e.1).w e.2) u :=
      ⟨i, (iff_of_valuation_lem_41 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (aux_lt_lem_800 s.ne _ e'.2 _ hi)⟩
    by_cases o : auxDef_11970 (C.S e.1).aux_sym_6643 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | AuxNs3684 u (C.S x)} C.height (Set.toFinite _) (C.aux_sym_8187 s hB)
  obtain ⟨n, aux_sym_3336, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ auxDef_11970 S.aux_sym_6643 u := fun o => mv (-1) <| by
    rw [show u aux_sym_3336 / u n - algebraMap K F (-1) = (u aux_sym_3336 + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.aux_decl_308 s hB x
  set b := u 0 + u 3
  have aux_sym_3389 : b ≠ 0 := s.off 0 3 (by decide)
  have aux_sym_8738 : ∀ i j, i ≠ j → S.aux_sym_6643 (u i + u j) = S.aux_sym_6643 b := fun i j h =>
    le_antisymm (aux_sym_348.aux_le_lem_8242 S d0 (eq d0 i j 0 3 h (by decide)).le) (aux_sym_348.aux_le_lem_8242 S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have aux_sym_3228 : ∀ i, S.aux_sym_6643 (u i + u i) < S.aux_sym_6643 (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (aux_lt_lem_1300 S).1).trans_le (of_valuation_lem_9.1 hn i)
  have nb : S.aux_sym_6643 (u n) = S.aux_sym_6643 b := by
    refine le_antisymm ?_ (S.aux_sym_6643.map_add_le (of_valuation_lem_9.1 hn 0) (of_valuation_lem_9.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [aux_sym_3228 i, aux_sym_8738 i j h ▸ not_le.1 c]
  have aux_sym_9905 : ∀ a, S.aux_sym_6643 (a / b) < 1 ↔ S.aux_sym_6643 a < S.aux_sym_6643 b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ aux_sym_3389)]
  have aux_sym_4613 : ∀ i, S.aux_sym_6643 (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ aux_sym_3389), ← nb]; exact of_valuation_lem_9.1 hn i
  have hc : ∀ i, ∃ c : K, S.aux_sym_6643 ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, aux_sym_9905, ← nb]; exact aux_sym_3228 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ aux_sym_3389).ne']
  choose c hc using hc
  have hc' : ∀ i, S.aux_sym_6643 (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have aux_sym_6833 : ∀ a : K, ¬ S.aux_sym_6643 (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.aux_sym_6643 (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.aux_sym_6643.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.aux_sym_6643 (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ aux_sym_3389).ne']
    have cn : S.aux_sym_6643 (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.aux_sym_6643.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c aux_sym_3336 - a) / (c n - a)) ?_
    have e : u aux_sym_3336 / u n - algebraMap K F ((c aux_sym_3336 - a) / (c n - a)) = ((u aux_sym_3336 / b - algebraMap K F (c aux_sym_3336 - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u aux_sym_3336 / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.aux_sym_6643.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (aux_sym_4613 _)).trans_lt (v _)
  have c1 : ∀ i, S.aux_sym_6643 (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.aux_sym_6643.map_sub_le (S.aux_sym_6643.map_add_le (aux_sym_4613 i) (aux_sym_4613 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.aux_sym_3986 x) (u 3 / b) 4 c k 1 (C.fld_2792 x)
    (le_antisymm (aux_sym_4613 3) (by simpa using aux_sym_6833 0)) aux_sym_6833 hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.aux_sym_6643 ((u i + u j) / b) = 1 := by rw [map_div₀, aux_sym_8738 i j h, div_self (pos _ aux_sym_3389).ne']
    rw [← one]
    refine S.aux_sym_6643.map_eq_of_sub_lt ?_
    rw [one]
    convert S.aux_sym_6643.map_sub_lt (S.aux_sym_6643.map_sub_lt (hc j) (hc i)) ((aux_sym_9905 _).2 (nb ▸ aux_sym_3228 j)) using 2
    simp; ring
  · have one : S.aux_sym_6643 (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.aux_sym_6643.map_sub_le (aux_sym_4613 3) (c1 i)) (not_lt.1 (aux_sym_6833 _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (aux_sym_348.aux_lt_lem_159 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have aux_sym_10448 : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ aux_sym_3389), ← map_div₀, aux_sym_6745 (pos _ (div_ne_zero (s.ne i) aux_sym_3389)).ne' one_ne_zero, e1, S.size, one,
        aux_lem_10182]
      exact .inr ⟨rfl, hi⟩
    have aux_sym_2141 : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at aux_sym_10448 ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using aux_sym_10448)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← aux_sym_2141 j hj, ← map_div₀]
    have m := fun δ a => of_list_lem_4 (M := 200) (by norm_num) (aux_mem_lem_1255 one_pos (mem_of_derivation_lem D δ u a))
    refine C.aux_sym_148 (u i / u j) (fun δ q => sub δ q (mem_of_list_lem_32 (by norm_num) (mem_of_derivation_lem D δ u i) (mem_of_derivation_lem D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = aux_sym_4 ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨of_valuation_lem_9.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨aux_eq_lem_10426 s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (of_valuation_lem_9.2 fun r => aux_sym_348.aux_le_lem_8242 _ e'.2
        ((iff_of_valuation_list_lem (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (of_valuation_lem_9.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [aux_eq_lem_12649 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [aux_eq_zero_lem_955 h (hB (.inl ⟨i, rfl⟩)), aux_eq_zero_lem_955 h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(aux_sym_10448.trans_eq (aux_sym_2141 j hj).symm).le, ((aux_sym_2141 a h).trans (aux_sym_2141 j hj).symm).le]

end aux_sym_5167.aux_sym_6426
