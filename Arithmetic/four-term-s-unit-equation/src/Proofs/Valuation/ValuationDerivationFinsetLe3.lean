import Proofs.Valuation.ValuationDerivationFinsetEq
import Proofs.Valuation.ValuationDerivation

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem le_of_valuation_lem_329 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : aux_sym_9748 (v (u n)) = aux_sym_9748 (aux_sym_4 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (f : ∀ i, aux_sym_61 v u i = 0 ∨ 7 ≤ aux_sym_61 v u i) (n0 : aux_sym_241 D u i j n ≠ 0) :
    aux_sym_61 v u i + aux_sym_61 v u j - 7 ≤ aux_sym_9748 (v (aux_sym_241 D u i j n)) := by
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
  unfold aux_sym_61 at aux_sym_4494 fj ⊢
  rw [aux_sym_241, M _ _ (by simp [hu]) (by simp [hu, aux_sym_543]), M _ _ (hu i) (by simp [hu, aux_sym_543]), M _ _ (hu j) (by simp [aux_sym_543]),
    P _ _ (inv_ne_zero (hu n)), P _ _ aux_sym_543]
  push_cast; omega

theorem aux_ne_zero_lem_545 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : aux_sym_363 u ⊆ B) (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u) (sub : ∀ δ q, aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, aux_sym_61 ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ aux_sym_61 ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = aux_sym_4 ((C.S e.1).w e.2) u → aux_sym_241 D u i j n ≠ 0 →
        0 ≤ aux_sym_9748 ((C.S e.1).w e.2 (aux_sym_241 D u i j n)) ∧
        aux_sym_61 ((C.S e.1).w e.2) u i + aux_sym_61 ((C.S e.1).w e.2) u j - 7 ≤ aux_sym_9748 ((C.S e.1).w e.2 (aux_sym_241 D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, aux_sym_2167, aux_sym_8261, h1, -, h3⟩)
  · have o : ∀ i, aux_sym_61 ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 ((C.S e.1).w e.2) u
      rw [aux_sym_61, ← hn, aux_eq_zero_lem_955 h (hB (.inl ⟨i, rfl⟩)), aux_eq_zero_lem_955 h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : aux_sym_165 D (u i / u j) ∈ R := by
      rw [aux_sym_165, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ aux_sym_9748 ((C.S e.1).w e.2 (aux_sym_241 D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := aux_lem_198 hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v aux_sym_2167 aux_sym_8261 i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [aux_sym_61, aux_sym_61, hn] at this
    rw [o, o, (h3 _ (sub _ _ (of_list_lem_4 (by norm_num) (aux_sym_7224 _ hu i j n)))).1]
    exact ⟨le_of_valuation_lem_24 hu (by omega) h1 (f v aux_sym_2167 aux_sym_8261) n0, le_of_valuation_lem_329 hu (by omega) h1 (f v aux_sym_2167 aux_sym_8261) n0⟩

theorem aux_lem_24445 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : aux_sym_348 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = aux_sym_4 (S.w d) u) : ¬ AuxNs3684 u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, aux_sym_6360 (S.w d (u n)) = aux_sym_6360 (S.w d (u i)) ∧ aux_sym_9748 (S.w d (u i)) ≤ aux_sym_9748 (S.w d (u n)) := fun d => by
    have := (aux_sym_2097 (by simp [hu]) (by simp [hu])).1 (of_valuation_lem_9.1 (h d) n)
    have e : S.aux_sym_6643 (u n) = S.aux_sym_6643 (u i) := le_antisymm (aux_sym_348.aux_le_lem_8242 S d (of_valuation_lem_9.1 (h d) n)) (of_valuation_lem_9.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := eq_zero_of_sum_lem_4 (S.fin (u n / u i)) (fun d => by rw [aux_eq_lem_12649 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [aux_eq_lem_12649 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), aux_eq_lem_1849 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact of_valuation_lem_9.1 (h d) j
  exact mv c hc

theorem aux_iff_lem_840 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : auxDef_2509) {u : Fin 4 → F} (s : aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) {q0 q I} (b : ∃ t, AuxNs1828 S t) (h0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (h : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d))
    (ty : auxDef_11957 u S q I) (d : S.Dir) (k : Fin 4) :
    (aux_sym_5257 D S.aux_sym_6643 S.δ0 q0 u k ↔ k ∈ I) ∧ (aux_sym_5257 D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := aux_lt_lem_1300 S
  have aux_sym_4960 := hS K F D u s _ _ _ s0 S.aux_sym_1668 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have aux_sym_10448 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have h_step_29963 : aux_sym_9748 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.aux_sym_6643 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.aux_sym_4058]
  have aux_sym_4936 := aux_eq_lem_1849 sd.1 aux_sym_4960.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans h_step_29963.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ auxDef_4460 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [aux_sym_8261, dif_pos h'] at t
  obtain ⟨aux_sym_5336, aux_sym_7635⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t aux_sym_5336 aux_sym_7635
  generalize h'.choose.2 = G at t aux_sym_7635
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ auxDef_4460 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, aux_sym_344 w (u ∘ σ) G = aux_sym_344 w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [aux_sym_5336, ← c], by convert aux_sym_7635 using 1; ext; simp, fun w => by rw [prod_eq_of_valuation_lem_10, prod_eq_of_valuation_lem_10, c, aux_sym_5336]⟩
  have aux_sym_1626 : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, aux_sym_344 w (u ∘ σ) (E - G) < X →
      (aux_sym_344 w (u ∘ σ) E = X ↔ aux_sym_344 w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [prod_eq_of_valuation_lem_10] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact aux_lt_lem_151 lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (aux_lt_lem_151 lt)]
  have id : aux_sym_344 (S.w d) (u ∘ ρ) G = aux_sym_5734 D S.aux_sym_6643 S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, aux_sym_2778, y2⟩ := t.2 n; exact (aux_sym_2778.trans_lt y2).ne c, t.1⟩
  have i0 : aux_sym_344 S.aux_sym_6643 (u ∘ ρ) G = aux_sym_5734 D S.aux_sym_6643 S.δ0 u ↔ k ∈ I := by
    unfold aux_sym_344 at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, h_step_25304, aux_sym_2778, y2⟩ := t.2 n
      have aux_sym_6713 : G ≠ 0 := fun z => aux_sym_4960.1 (by simp [← c, z])
      have aux_sym_3415 : Y ≠ 0 := fun z => aux_sym_6713 (by simpa [z] using aux_sym_2778)
      rw [aux_sym_2097 (by simpa) aux_sym_3415, S.size, c] at aux_sym_2778
      rw [aux_sym_6745 aux_sym_3415 aux_sym_4960.1, h_step_29963, h_step_25304] at y2
      rcases aux_sym_2778 with aux_sym_2778 | aux_sym_2778 <;> rcases y2 with y2 | y2 <;> first | linarith [aux_sym_2778.1] | linarith | exact y2.2.false
    · have aux_sym_6713 : G ≠ 0 := fun z => aux_sym_4960.1 (by simp [← t.1 c, z])
      exact aux_eq_lem_1849 (by simpa) aux_sym_4960.1 (by rw [← t.1 c, S.size]) (by rw [h_step_29963, S.aux_sym_4058])
  have a0 := fun σ c E h_step_38355 => aux_sym_1626 S.aux_sym_6643 σ E _ ((hA K F D _ (s.aux_decl_290 σ) S _ _ b h0 h d _ E G (mv σ c).1 h_step_38355
    (mv σ c).2.1).trans_lt (by rw [aux_sym_4960.2.1]; exact aux_sym_10448 s0 aux_sym_4960.1))
  refine ⟨⟨fun ⟨σ, E, c, h_step_38355, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E h_step_38355).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, h_step_38355, r⟩ => id.1 ?_, fun c => ⟨ρ, G, aux_sym_5336, aux_sym_7635, aux_sym_4936 ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, h_step_38355⟩ := (hN K F D u s _ _ _ s0 S.aux_sym_1668 h0).1 k
    exact ⟨σ, E, c0, h_step_38355, (a0 σ c0 E h_step_38355).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← aux_sym_4936, ← (mv σ c).2.2]
    exact (aux_sym_1626 _ σ E _ ((((hN K F D _ (s.aux_decl_290 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_step_38355).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact aux_sym_10448 (s2 d) sd.1))).1 r

theorem iff_of_valuation_lem_5 {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : aux_sym_5734 D w δ (u ∘ τ) = aux_sym_5734 D w δ u) (k : Fin 4) : aux_sym_5257 D w δ q (u ∘ τ) k ↔ aux_sym_5257 D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem eq_of_valuation_lem_85 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [aux_sym_9759]; rfl
theorem eq_of_valuation_lem_306 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u :=
  le_antisymm (Finset.sup_le fun c _ => (eq_of_valuation_lem_85 w u σ _ _).trans_le (aux_le_lem_9175 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [eq_of_valuation_lem_85] using aux_le_lem_9175 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem aux_eq_lem_13914 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = D a / a - D b / b := by
  rw [aux_sym_165, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem eq_of_valuation_lem_284 (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [aux_eq_lem_13914 (hu i) (hu j), aux_eq_lem_13914 (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end aux_sym_5167.aux_sym_6426
