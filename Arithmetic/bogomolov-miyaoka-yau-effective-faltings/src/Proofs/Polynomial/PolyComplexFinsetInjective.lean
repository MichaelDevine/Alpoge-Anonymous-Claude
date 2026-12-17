import Proofs.General.AuxDefs29

noncomputable section

open Set Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs5779

private lemma aux_injective_lem_128 {D : ℕ} (R : AuxNs141 D) (b : AuxNs46 D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma eval_prod_lem {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma aux_sym_3146 {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← eval_prod_lem, h, eval_mul, mul_eq_zero, eval_prod_lem, eval_prod_lem]

private lemma ne_of_complex_prod_lem {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro aux_sym_5033
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (eval_prod_lem a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (eval_prod_lem x _).2 ⟨l, aux_sym_5033.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem aux_lem_24150 : auxDef_10672 := by
  intro hc hj aux_sym_6589 k d n hk aux_sym_5302
  classical
  obtain ⟨R⟩ := hc.aux_sym_6301 (d + 2)
  obtain ⟨R'⟩ := hc.aux_sym_6301 (d + n + 2)
  obtain ⟨S⟩ := hc.aux_sym_4124 k (d + 2) hk
  choose ε hε using fun u : AuxNs5779.aux_sym_8606 k (d + 2) => hc.aux_sym_5887 k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : AuxNs3805 k (d + 2) n → AuxNs46 (d + n + 2) := fun u => ⟨aux_sym_9001 _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have aux_sym_8200 : ∀ u : AuxNs3805 k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.aux_sym_5632.aux_decl_326 i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : aux_decl_332 (joined u).1 = _ := R'.prod (joined u)
    have h2 : aux_decl_332 u.1.1.2 = _ := R.prod u.aux_sym_5632.aux_decl_326
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : AuxNs3805 k (d + 2) n,
      ((∏ i, (X - C (R.y u.aux_sym_5632.aux_decl_326 i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← aux_sym_8200 u, ← R'.prod (joined u)]
    exact (joined u).2
  have h_step_1479 : ∀ (u : AuxNs3805 k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.aux_sym_5632.aux_decl_326 i :=
    fun u i => (aux_sym_3146 (aux_sym_8200 u) _).2 (Or.inl ⟨i, rfl⟩)
  have h_step_22725 : ∀ (u : AuxNs3805 k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (aux_sym_3146 (aux_sym_8200 u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ aux_sym_1391 using h_step_1479
  choose m hm using h_step_22725
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.aux_sym_5632.aux_decl_326 hii'
    simp only at this
    rw [← aux_sym_1391 u i, ← aux_sym_1391 u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose aux_sym_10462 hvx using fun (u : AuxNs3805 k (d + 2) n) l =>
    (aux_sym_6589 k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : AuxNs3805 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.aux_sym_5632 h.choose
    else if h' : ∃ l, m u l = p then s(aux_sym_10462 u h'.choose, aux_sym_10462 u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply ne_of_complex_prod_lem (hsep u) i l
    rw [← aux_sym_1391, ← hm, h]
  have h_step_53098 : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have h_step_29917 : ∀ u i, ε' u (j₀ u i) = ε u.aux_sym_5632 i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have h_step_23317 : ∀ u l, ε' u (m u l) = s(aux_sym_10462 u l, aux_sym_10462 u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [h_step_53098 u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, aux_sym_2928 := aux_sym_5302, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => aux_sym_1391 u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, aux_sym_10462 u l, hvx u l, h_step_23317 u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (aux_sym_3146 (aux_sym_8200 u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, aux_injective_lem_128 R' _ ((aux_sym_1391 u i).trans hi)⟩ hp
      · exact ⟨l, aux_injective_lem_128 R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨h_step_29917 u i, (hε u.aux_sym_5632).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [h_step_23317]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
