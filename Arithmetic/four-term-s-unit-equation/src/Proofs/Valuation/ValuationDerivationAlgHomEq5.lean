import Proofs.Valuation.ValuationDerivationFinsetLe3

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lem_28390 {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem aux_sym_9970.aux_decl_324 {u : Fin 4 → F} (s : aux_sym_9970 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem aux_sym_10621 {u : Fin 4 → F} (s : aux_sym_9970 D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < aux_sym_4 w u) :
    (w (u 0) = aux_sym_4 w u ∧ w (u 1) = aux_sym_4 w u) ∨
      (w (u 0) < aux_sym_4 w u ∧ w (u 1) < aux_sym_4 w u ∧ w (u 2) = aux_sym_4 w u ∧ w (u 3) = aux_sym_4 w u) := by
  obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 w u
  have le := fun i => (of_valuation_lem_9.1 hn i).trans_eq hn
  by_cases a : w (u 0) = aux_sym_4 w u
  · exact .inl ⟨a, (aux_lem_28390 (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = aux_sym_4 w u
  · exact absurd ((aux_lem_28390 (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.aux_decl_324, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (aux_lem_28390 (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(aux_lem_28390 (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def AuxNs4571 (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem AuxNs4571.aux_sym_303 {v : Fin 4 → F} (s : aux_sym_9970 D v) {w : Valuation F Γ} (h : AuxNs4571 w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = aux_sym_4 w v := by
  have e : w (v 2) = w (v 3) := aux_lem_28390 (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.aux_decl_324, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, of_valuation_lem_9.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem lt_of_valuation_lem_50 [IsAlgClosed K] [CharZero K] (hA : auxDef_11994) (hB : auxDef_12583) (hC : auxDef_13108) (hD : auxDef_4473) (hL : Loc)
    {v : Fin 4 → F} (s : aux_sym_9970 D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : aux_sym_49 2 w δ)
    (fr : AuxStruct248 w δ q) (r : ∀ k, aux_sym_5257 D w δ q v k ↔ k = 0 ∨ k = 1) :
    (AuxNs4571 w v → (w (aux_sym_241 D v 0 1 3) * w (aux_sym_241 D v 1 3 3)) ^ 7 = aux_sym_5734 D w δ v ∧ w (aux_sym_241 D v 0 3 3) = w (aux_sym_241 D v 1 3 3)) ∧
    (¬ AuxNs4571 w v → w (v 0) = aux_sym_4 w v ∧ w (v 1) = aux_sym_4 w v ∧
      (w (v 2) = aux_sym_4 w v → w (v 3) = aux_sym_4 w v → w (aux_sym_165 D (v 0 / v 1)) < w (aux_sym_165 D (v 0 / v 3)))) := by
  have aux_sym_4960 := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have aux_sym_1186 := (o.aux_sym_303 s).2
    have a := hA hL K F D v s w δ q h2 ap fr (aux_sym_1186 ▸ o.1) (aux_sym_1186 ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.aux_decl_290 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [aux_sym_9759, ← aux_sym_1186]; exact o.2)
      (by rw [aux_sym_9759, ← aux_sym_1186]; exact o.1) ((iff_of_valuation_lem_5 _ (aux_sym_4960.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [eq_of_valuation_lem_85, eq_of_valuation_lem_85, aux_sym_4960.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [eq_of_valuation_lem_284 w s.ne 1 0] at b
    simp only [eq_of_valuation_lem_247 aux_sym_1186] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => aux_sym_4960.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < aux_sym_2 D w v → (w (v a) = aux_sym_4 w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = aux_sym_4 w v ∨ w (v c) = aux_sym_4 w v ∧ w (v d) = aux_sym_4 w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : aux_sym_6 D w (v ∘ τ) < aux_sym_2 D w (v ∘ τ) := by rwa [eq_of_valuation_lem_306, aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85]
    have p := aux_sym_10621 (s.aux_decl_290 τ) (hD K F D _ (s.aux_decl_290 τ) w z').1
    rw [aux_sym_9759] at p
    exact ⟨fun n c => (r _).1 ((iff_of_valuation_lem_5 τ (aux_sym_4960.2.1 τ) 1).1 (hB hL K F D _ (s.aux_decl_290 τ) w δ q h2 ap fr z'
      (by rwa [aux_sym_9759]) ((iff_of_valuation_lem_5 τ (aux_sym_4960.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : auxDef_5698 D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [aux_sym_7863, aux_sym_6, eq_of_valuation_lem_85, eq_of_valuation_lem_85] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases aux_sym_10621 s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨aux_sym_5336, aux_sym_5555 | aux_sym_5555⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (aux_sym_5336 aux_sym_5555 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 aux_sym_5555.1 (.inr rfl)) (by decide)
  · obtain ⟨aux_sym_5336, aux_sym_5555 | aux_sym_5555⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (aux_sym_5336 aux_sym_5555 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, eq_of_valuation_lem_284 w s.ne 1 2]; exact z)).1 aux_sym_5555.2 (.inr rfl))
        (by decide)

theorem aux_sym_348.aux_eq_lem_10160 (S : aux_sym_348 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact aux_eq_lem_1849 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.aux_sym_4058])

theorem aux_sym_8492 [CharZero K] (S : aux_sym_348 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.aux_sym_6643 η < 1) : S.aux_sym_6643 η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.aux_sym_6643 η = 1 := le_antisymm (by simpa using aux_sym_348.aux_le_lem_8242 S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have aux_sym_10448 : ∀ g, S.aux_sym_6643 g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact aux_sym_348.aux_lt_lem_159 S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (aux_sym_10448 _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using aux_sym_348.aux_lt_lem_159 S d (g := 2) (h := η) (e0 ▸ (aux_lt_lem_1300 S).1))
  have aux_sym_1323 : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((aux_lt_lem_1300 S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, aux_sym_1323, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using aux_sym_10448 _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.aux_sym_6643 (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (aux_sym_10448 _ k) t using 2
    rw [eq]; ring
  · have aux_sym_5336 : 1 ≤ S.w d (algebraMap K F (1 - c)) := aux_sym_348.aux_eq_lem_10160 S d _ ▸ not_lt.1 k
    refine (s1.le.trans aux_sym_5336).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ aux_sym_5336
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end aux_sym_5167.aux_sym_6426
