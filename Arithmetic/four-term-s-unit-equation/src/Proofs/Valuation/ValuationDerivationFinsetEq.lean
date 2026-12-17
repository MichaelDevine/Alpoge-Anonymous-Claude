import Proofs.Valuation.ValuationDerivationFinsetMem
import Proofs.Valuation.ValuationAlgHomSumLt

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_12649 {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (w (a / b)) = aux_sym_9748 (w a) - aux_sym_9748 (w b) := by
  have := aux_lem_10337 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem aux_sym_9759 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 w u
  rw [← hn, ← (of_valuation_lem_9 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using of_valuation_lem_9.1 hn (σ j)]; simp

theorem iff_of_valuation_lem_38 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_6 D w (u ∘ σ) < aux_sym_2 D w u ↔ ∃ k l, w (aux_sym_241 D u (σ 0) (σ 1) 0) < w (aux_sym_241 D u k l 0) ∧
      w (aux_sym_241 D u (σ 2) (σ 3) 0) < w (aux_sym_241 D u k l 0) := by
  obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (aux_sym_241 D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [eq_of_valuation_lem_247 hn, ← map_mul]; congr 1; unfold aux_sym_241; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [aux_sym_9759]; rfl
  unfold aux_sym_6 aux_sym_2
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem aux_lt_lem_800 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : aux_sym_348 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_2 D S.aux_sym_6643 u) : aux_sym_6 D (S.w d) (u ∘ σ) < aux_sym_2 D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (iff_of_valuation_lem_38 hu _ σ).1 h
  (iff_of_valuation_lem_38 hu _ σ).2 ⟨k, l, aux_sym_348.aux_lt_lem_159 S d a, aux_sym_348.aux_lt_lem_159 S d b⟩

theorem iff_of_valuation_list_lem {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ auxDef_1897 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ auxDef_1897 200 L) (hb : b ∈ auxDef_1897 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | aux_sym_3389
  · simp
  have := t _ (mem_of_list_lem_15 (inv_ne_zero aux_sym_3389) (mem_of_list_lem_44 hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem iff_of_valuation_lem_41 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ aux_sym_10853 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_6 D w (u ∘ σ) < aux_sym_2 D w u ↔ aux_sym_6 D w' (u ∘ σ) < aux_sym_2 D w' u := by
  have m := fun i j => of_list_lem_4 (M := 200) (by norm_num) (aux_sym_7224 (D := D) δ hu i j 0)
  simp only [iff_of_valuation_lem_38 hu, ← not_le, iff_of_valuation_list_lem t (m _ _) (m _ _)]

theorem aux_lem_26485 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    aux_sym_344 w (u ∘ σ) E ≤ max (aux_sym_344 w (u ∘ σ) (E - E')) (aux_sym_344 w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [prod_eq_of_valuation_lem_10]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem aux_lt_lem_1300 [CharZero K] (S : aux_sym_348 2 K F D) : S.aux_sym_6643 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using aux_sym_348.aux_lt_lem_159 S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem aux_lem_12508 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : auxDef_2509) {u : Fin 4 → F} (s : aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {q0 q}
    (b : ∃ t, AuxNs1828 S t) (h0 : AuxStruct248 S.aux_sym_6643 S.δ0 q0) (h : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) (ty : auxDef_11957 u S q ∅)
    (d : S.Dir) : AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u ∧ AuxNs1402 D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := aux_lt_lem_1300 S
  have aux_sym_4960 := hS K F D u s _ _ _ s0 S.aux_sym_1668 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have aux_sym_10448 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      auxDef_4460 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, aux_sym_9748 Y = 0 ∧ aux_sym_344 (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < aux_sym_5734 D S.aux_sym_6643 S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ auxDef_4460 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [aux_sym_8261, dif_pos h', prod_eq_of_valuation_lem_10, h'.choose_spec.1, ← prod_eq_of_valuation_lem_10] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have aux_sym_4936 : aux_sym_5734 D (S.w d) (S.δ d) u = aux_sym_5734 D S.aux_sym_6643 S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.aux_sym_6643 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact aux_eq_lem_1849 sd.1 aux_sym_4960.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.aux_sym_4058]))
  constructor <;> intro σ E h_step_42058 <;> obtain ⟨τ, E', t0, i', Y, h_step_25304, aux_sym_2778, y2⟩ := form σ <;>
    refine (aux_lem_26485 _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.aux_decl_290 σ) S _ _ b h0 h d τ E E' t0 h_step_42058 i').trans_lt (by rw [aux_sym_4960.2.1]; exact aux_sym_10448 s0 aux_sym_4960.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold aux_sym_344 at aux_sym_2778 ⊢
    rw [← map_pow] at aux_sym_2778 ⊢
    generalize (_ : F) ^ 7 = G at aux_sym_2778 ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have aux_sym_3415 : Y ≠ 0 := fun z => n (by simpa [z] using aux_sym_2778)
    rw [aux_sym_2097 (by simpa) aux_sym_3415] at aux_sym_2778 ⊢
    rw [S.size] at aux_sym_2778
    exact aux_sym_2778.imp_right fun c => ⟨c.1, by rw [h_step_25304, S.aux_sym_4058]⟩
  · exact (((hN K F D _ (s.aux_decl_290 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_step_42058).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact aux_sym_10448 (s2 d) sd.1)
  · exact aux_sym_2778.trans_lt (aux_sym_4936 ▸ y2)

theorem aux_eq_zero_lem_955 {S : aux_sym_348 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : subalgebraDef_14 S q B d) {a : F} (ha : a ∈ B) :
    aux_sym_9748 (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [aux_sym_9748]
  have := aux_eq_lem_12649 (w := S.w d) one_ne_zero n
  rw [map_one, aux_lem_10182, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end aux_sym_5167.aux_sym_6426
