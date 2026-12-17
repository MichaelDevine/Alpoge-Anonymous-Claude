import Proofs.Valuation.ValuationDerivationSumLt

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

theorem aux_lt_lem_151 {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem aux_sym_9452 : auxDef_9979 := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, h_step_31574, aux_sym_9899, h_step_13830, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have aux_sym_6544 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).aux_sym_6643 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using aux_sym_348.aux_lt_lem_159 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, AuxNs1828 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.fld_2792 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).aux_sym_1668 h.1
  choose q0 hq using hq
  have sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.aux_decl_308 s hB C.root
  have aux_sym_6212 : ∀ x d, aux_sym_9748 ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, aux_sym_8455, h_step_3653, aux_sym_5944⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using aux_sym_6544, by simp only [(C.S x).size]⟩, fun _ => aux_sym_6212 x⟩)
    (fun e e' he n => C.aux_lem_9355 he (sub _ _ (aux_mem_lem_1255 (by norm_num) (by simp [aux_sym_1281]))) n)
    (fun e => .inr (aux_sym_6212 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using aux_sym_6544) trivial
  have aux_sym_6612 := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, aux_sym_2679, h_step_29963, hX⟩ := C.max (fun e => aux_sym_5734 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨aux_sym_6612 x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, aux_sym_8244⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (eq_zero_of_sum_lem_4 g1 (fun i => (h i).trans (g2 i)) aux_sym_8244 d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.aux_lem_9355 he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, aux_sym_2167, aux_sym_8261, h1, h2, h3⟩)
      · exact (h_step_31574 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using aux_sym_9899 K F D u s _ _ v 0 1 7 aux_sym_2167 (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v aux_sym_2167 aux_sym_8261) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (aux_sym_6612 _ _) trivial
  have aux_sym_4960 := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).aux_sym_1668 (hq x)
  have h_step_54353 : ∀ x, aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.aux_decl_308 s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).aux_sym_6643 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact aux_eq_lem_1849 (aux_sym_4960 x).1 aux_sym_2679 ((rc x d).symm.trans (congrArg aux_sym_6360 (hX ⟨x, d⟩))) (by rw [g1, (C.S x).aux_sym_4058, h_step_29963])
  have h_step_1054 : ∀ x, (C.S x).aux_sym_6643 2 = Z := fun x => by
    obtain ⟨d⟩ := C.aux_decl_308 s hB x
    exact aux_eq_lem_1849 (by simpa using aux_sym_6544) aux_sym_8455 (((C.S x).size d 2).symm.trans (congrArg aux_sym_6360 (aux_sym_5944 ⟨x, d⟩)))
      (by rw [(C.S x).aux_sym_4058, h_step_3653])
  set τ := Z ^ 49 * X with hτ
  have h_step_23458 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ aux_sym_8455) aux_sym_2679
  have h_step_41061 : aux_sym_9748 τ = 0 := by rw [aux_lem_10337 (pow_ne_zero _ aux_sym_8455) aux_sym_2679, aux_eq_lem_11043 aux_sym_8455, h_step_3653, h_step_29963]; simp
  have h_step_42316 : aux_sym_6360 τ < aux_sym_6360 X := by
    have := s0 C.root
    rw [h_step_1054, aux_sym_6745 aux_sym_8455 one_ne_zero, h_step_3653, aux_lem_10182, aux_sym_1385] at this
    rw [aux_lem_10854 (pow_ne_zero _ aux_sym_8455) aux_sym_2679, aux_lem_27474 aux_sym_8455]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => aux_sym_8261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = aux_sym_344 ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      auxDef_4460 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.aux_decl_290 σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (val k e') = aux_sym_6360 (val k e) - l * aux_sym_9748 (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.aux_lem_9355 he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (h_step_31574 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [aux_sym_9748]
      · exact (h_step_13830 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have aux_sym_7269 : ∀ k e, val k e ≠ 0 → aux_sym_6360 τ < aux_sym_6360 (val k e) → ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (aux_sym_6360 τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨h_step_6593, aux_sym_5432, aux_sym_5270, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).aux_sym_1668 (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have aux_sym_4870 : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).aux_sym_6643 a * (C.S x).aux_sym_6643 (aux_sym_5432 - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, aux_sym_5336, h, e⟩ := form k x d
      have := hA K F D _ (s.aux_decl_290 h_step_6593) _ _ _ (bs x) (hq x) (C.frob x) d (h_step_6593⁻¹ * σ) aux_sym_5432 E (by simp [aux_sym_5336, ← aux_sym_5270]) h0
        (by convert h using 1; ext; simp)
      rw [prod_eq_of_valuation_lem_10, aux_sym_5270, (aux_sym_4960 x).2.1, h_step_1054, h_step_54353] at this
      exact ⟨E, by rw [e, prod_eq_of_valuation_lem_10, aux_sym_5336]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := aux_sym_4870 d
    have lt : τ < ((C.S x).aux_sym_6643 a * (C.S x).aux_sym_6643 E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, aux_sym_6745 h_step_23458 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).aux_sym_6643.map_eq_of_sub_lt (aux_lt_lem_151 (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * aux_sym_5432 ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := aux_sym_4870 d'
      have := aux_sym_348.aux_lt_lem_159 (C.S x) d' (aux_lt_lem_151 (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => eq_zero_of_sum_lem_4 ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → aux_sym_6360 (val k e) ≤ aux_sym_6360 τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [aux_sym_2097 n h_step_23458, h_step_41061]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ aux_sym_9748 (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, h_step_54353⟩, fun x => ⟨fun d => (congrArg aux_sym_9748 (hX ⟨x, d⟩)).trans h_step_29963, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (h_step_54353 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [h_step_54353]
    by_cases c : ∀ e, val k e ≠ 0 → aux_sym_6360 (val k e) ≤ aux_sym_6360 τ
    · exact ⟨τ, h_step_41061, low k c ⟨x, d⟩, (aux_sym_6745 h_step_23458 aux_sym_2679).2 (.inl h_step_42316)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, h_step_25304, hY⟩ := aux_sym_7269 k e n c
      exact ⟨Y, h_step_25304, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → aux_sym_6360 (val k e) ≤ aux_sym_6360 τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from aux_sym_5944 ⟨x, d⟩, show aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, aux_sym_3415, h_step_25304, hY⟩ := aux_sym_7269 k e n c
      exact .inl fun x d h => (h_step_13830 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => aux_sym_3415 ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg aux_sym_9748 (hY ⟨x, d⟩)).trans h_step_25304)

end aux_sym_5167.aux_sym_6426
