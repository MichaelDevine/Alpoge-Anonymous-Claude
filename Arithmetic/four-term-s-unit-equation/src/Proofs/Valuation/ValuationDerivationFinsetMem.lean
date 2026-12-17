import Proofs.Valuation.ValuationDerivationAlgHomLe2

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem of_list_lem_4 {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ auxDef_1897 N L → g ∈ auxDef_1897 M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem mem_of_list_lem_44 {N : ℕ} {L : List F} {g : F} : g ∈ auxDef_1897 N L → g⁻¹ ∈ auxDef_1897 N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem mem_of_list_lem_56 {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ auxDef_1897 N L → g ^ n ∈ auxDef_1897 (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem mem_of_list_lem_15 {N M : ℕ} {L : List F} {g h : F} (aux_sym_6713 : g ≠ 0) :
    g ∈ auxDef_1897 N L → h ∈ auxDef_1897 M L → g * h ∈ auxDef_1897 (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 aux_sym_6713 i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem aux_mem_lem_2792 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : aux_sym_165 D (u i / u j) ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def aux_sym_241 (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * aux_sym_165 D (u i / u j) ^ 7))
theorem eq_of_valuation_lem_247 {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = aux_sym_4 w u) (i j : Fin 4) :
    pp D w u i j = w (aux_sym_241 D u i j n) := by
  unfold pp aux_sym_241
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem aux_sym_7224 (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    aux_sym_241 D u i j n ∈ auxDef_1897 11 (aux_sym_1281 D δ u) :=
  have m := fun i => aux_mem_lem_1255 one_pos (mem_of_derivation_lem D δ u i)
  mem_of_list_lem_15 (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (mem_of_list_lem_56 2 (mem_of_list_lem_44 (m n)))
    (mem_of_list_lem_15 (hu i) (m i) (mem_of_list_lem_15 (hu j) (m j) (mem_of_list_lem_56 7 (aux_mem_lem_1255 one_pos (aux_mem_lem_2792 δ u i j)))))
theorem aux_le_lem_9175 (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ aux_sym_2 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem ne_zero_of_valuation_lem_28 {u : Fin 4 → F} (s : aux_sym_9970 D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = aux_sym_4 w u ∧
    aux_sym_2 D w u = w (aux_sym_241 D u i j n) ∧ aux_sym_241 D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : aux_sym_2 D w u = w (aux_sym_241 D u c.1 c.2 n) := hc.trans (eq_of_valuation_lem_247 hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.aux_sym_8187
  have := aux_le_lem_9175 (D := D) w u i j
  rw [e, z, eq_of_valuation_lem_247 hn] at this
  simp [aux_sym_241, aux_sym_165, s.ne, h] at this
theorem eq_of_valuation_lem {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = aux_sym_4 w u)
    (h : ∀ k l, w (aux_sym_241 D u k l n) ≤ w (aux_sym_241 D u i j n)) : aux_sym_2 D w u = w (aux_sym_241 D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (eq_of_valuation_lem_247 hn c.1 c.2).trans_le (h _ _)) ((eq_of_valuation_lem_247 hn i j).symm.trans_le (aux_le_lem_9175 w u i j))

theorem le_of_valuation_lem_24 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : aux_sym_9748 (v (u n)) = aux_sym_9748 (aux_sym_4 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (f : ∀ i, aux_sym_61 v u i = 0 ∨ 7 ≤ aux_sym_61 v u i) (n0 : aux_sym_241 D u i j n ≠ 0) : 0 ≤ aux_sym_9748 (v (aux_sym_241 D u i j n)) := by
  have aux_sym_543 : aux_sym_165 D (u i / u j) ≠ 0 := fun z => n0 (by simp [aux_sym_241, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => aux_sym_543 (by simp [aux_sym_165, z])
  have aux_sym_6612 := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → aux_sym_9748 (v (a * b)) = aux_sym_9748 (v a) + aux_sym_9748 (v b) := fun a b ha hb => by
    rw [map_mul, aux_lem_10337 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → aux_sym_9748 (v (a ^ k)) = k * aux_sym_9748 (v a) := fun a k ha => by
    rw [map_pow, aux_eq_lem_11043 (by simpa)]
  have a1 := M _ _ aux_sym_6612 (hu j)
  have a2 := M _ _ aux_sym_543 aux_sym_6612
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show aux_sym_165 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ aux_sym_6612] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, aux_lem_10182] at a3
  have := h1 _ d0; have aux_sym_4494 := f i; have fj := f j
  unfold aux_sym_61 at aux_sym_4494 fj
  rw [aux_sym_241, M _ _ (by simp [hu]) (by simp [hu, aux_sym_543]), M _ _ (hu i) (by simp [hu, aux_sym_543]), M _ _ (hu j) (by simp [aux_sym_543]),
    P _ _ (inv_ne_zero (hu n)), P _ _ aux_sym_543]
  push_cast; omega

theorem aux_lem_31519 : auxDef_4173 := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, aux_sym_2 D ((C.S x).w d) u ≠ 0 ∧ aux_sym_6360 (aux_sym_2 D ((C.S x).w d) u) = aux_sym_6360 (aux_sym_2 D (C.S x).aux_sym_6643 u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := ne_zero_of_valuation_lem_28 s ((C.S x).w d)
    rw [e, eq_of_valuation_lem (of_valuation_lem_9.2 fun k => aux_sym_348.aux_le_lem_8242 _ d (of_valuation_lem_9.1 hn k)) fun k l =>
      aux_sym_348.aux_le_lem_8242 _ d ((eq_of_valuation_lem_247 hn k l).symm.trans_le ((aux_le_lem_9175 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ aux_sym_9748 (aux_sym_2 D ((C.S x).w d) u)) → ¬ AuxNs3684 u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.fld_2792 x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).aux_sym_1668 b.1
    obtain ⟨i, j, n, -, e, n0⟩ := ne_zero_of_valuation_lem_28 s (C.S x).aux_sym_6643
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (aux_sym_2097 (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).aux_sym_4058]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.aux_sym_8187 s hB
  obtain ⟨d0⟩ := C.aux_decl_308 s hB x
  obtain ⟨Y, -, h_step_25304, hY⟩ := C.max (fun e => aux_sym_2 D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := ne_zero_of_valuation_lem_28 s (C.S x).aux_sym_6643
      have le : ∀ a, aux_sym_9748 (aux_sym_2 D ((C.S x).w a) u) ≤ aux_sym_9748 ((C.S x).w a (aux_sym_241 D u i j n)) := fun a => by
        have := (eq_of_valuation_lem_247 (aux_eq_lem_10426 s.ne _ (stop x h) hn a) i j).symm.trans_le (aux_le_lem_9175 (D := D) _ u i j)
        rw [aux_sym_2097 (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (eq_zero_of_sum_lem_4 ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := ne_zero_of_valuation_lem_28 s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ aux_sym_10853 D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b aux_sym_3389 hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := eq_of_valuation_lem (of_valuation_lem_9.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ mem_of_list_lem_32 (by norm_num)
        (mem_of_derivation_lem D _ u k) (mem_of_derivation_lem D _ u n) (s.ne n)) (of_valuation_lem_9.1 hn k)) fun k l => tr _ _ n0
          (of_list_lem_4 (by norm_num) (mem_of_list_lem_15 (inv_ne_zero n0) (mem_of_list_lem_44 (aux_sym_7224 _ s.ne i j n)) (aux_sym_7224 _ s.ne k l n)))
          ((eq_of_valuation_lem_247 hn k l).symm.trans_le ((aux_le_lem_9175 _ u k l).trans h.le))
      rw [h, h']
      exact C.aux_lem_9355 he (sub _ _ (of_list_lem_4 (by norm_num) (aux_sym_7224 _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := ne_zero_of_valuation_lem_28 s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, aux_sym_2167, aux_sym_8261, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [aux_sym_165, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := aux_lem_198 s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (of_list_lem_4 (by norm_num) (aux_sym_7224 _ s.ne i j n)))).1]
        refine le_of_valuation_lem_24 s.ne ?_ h1 (f v aux_sym_2167 aux_sym_8261) n0
        unfold aux_sym_61 at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg aux_sym_9748 (hY ⟨x, d⟩)).trans h_step_25304).ge) m

end aux_sym_5167.aux_sym_6426
