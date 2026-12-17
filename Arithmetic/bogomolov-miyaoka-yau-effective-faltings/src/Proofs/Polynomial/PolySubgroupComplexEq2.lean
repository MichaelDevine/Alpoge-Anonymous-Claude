import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolySubgroupNs
open _root_.aux_sym_5167.aux_sym_7962.Order _root_.aux_sym_5167.aux_sym_7962.AuxNs102 Complex

variable {k d : ℕ}

private theorem aux_eq_lem_8897 (Q : AuxStruct41 k (d + 2)) (w : aux_sym_8606 k (d + 2)) (L : ℕ) (a : ℕ → ℝ)
    (col : Fin (d + 2) → ℕ) (t : ℕ) (ha : StrictMono a) (hcol : auxDef_4448 Q.R w L a col) (i : Fin (d + 2))
    (hi : (Q.R.y w.aux_decl_326 i).re ∈ Ioo (a t) (a (t + 1))) : col i = t := by
  obtain ⟨h₁, h₂⟩ := (hcol.2 i).2
  rcases lt_trichotomy (col i) t with hlt | heq | hgt
  · have : a (col i + 1) ≤ a t := ha.monotone (by omega)
    linarith [hi.1]
  · exact heq
  · have : a (t + 1) ≤ a (col i) := ha.monotone (by omega)
    linarith [hi.2]

theorem complex_eventually_le_lem_6 (aux_sym_3050 : AuxStruct327) (aux_sym_451 : complexEventuallyNhdsDef_2) (Q : AuxStruct41 k (d + 2))
    (w : aux_sym_8606 k (d + 2)) (L : ℕ) (a : ℕ → ℝ) (col : Fin (d + 2) → ℕ) (t : ℕ) (h' : ℝ) (ha : StrictMono a)
    (hcol : auxDef_4448 Q.R w L a col)
    (h_step_9405 : ∀ v, ∀ g ∈ aux_sym_60 {i | col i = t}, ∃ n : ℕ,
      auxDef_106 (Q.ε w) v g = auxDef_106 (Q.ε w) v (aux_sym_160 {i | col i = t} ^ n))
    (hat : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t})
    (hadm : aux_sym_7570 w.1 (a t) (a (t + 1)) h') (j₀ : Fin k) :
    ∃ e : ℂ × ℂ → ℂ, (∀ z ∈ w.1.aux_sym_5632 {T | T.re ∈ Ioo (a t) (a (t + 1))},
        ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[w.1.aux_sym_5632 univ] z, e z' = e z) ∧
      ∀ x ∈ Ioo (a t) (a (t + 1)), (∀ y, aux_sym_8954 w.1 x y) → ∀ y j,
        e (⟨x, y⟩, Q.S.Y j (w.1, x, y)) = if (Q.S.M w.1 (a t) (a (t + 1)) h').SameCycle j₀ j then 1 else 0 := by
  classical
  set σ := Q.S.M w.1 (a t) (a (t + 1)) h' with hσ
  set c : Order.aux_sym_348 (d + 2) := aux_sym_160 {i | col i = t} with hc
  have hmul : ∀ v g g', auxDef_106 (Q.ε w) v (g * g') = auxDef_106 (Q.ε w) (auxDef_106 (Q.ε w) v g) g' := fun v g g' =>
    (((aux_sym_3050.aux_sym_7360 d (Fin k) (Q.ε w) v).2.2.2.2 g).1 g').1
  have aux_sym_3753 : ∀ v, auxDef_106 (Q.ε w) v 1 = v := fun v => (aux_sym_3050.aux_sym_7360 d (Fin k) (Q.ε w) v).2.1
  have h_step_41739 : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = ({i | col i = t} : Finset (Fin (d + 2))) := by
    ext i
    simpa using Set.ext_iff.1 hat i
  have aux_sym_5024 : ∀ v, σ v = auxDef_106 (Q.ε w) v c := fun v => by
    rw [hσ, (Q.edges w).2.2 _ _ _ v hadm, h_step_41739]
  have aux_sym_5406 : ∀ (n : ℕ) v, auxDef_106 (Q.ε w) v (c ^ n) = (σ ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [aux_sym_3753]
    | succ n ih => intro v; rw [pow_succ, hmul, ih, pow_succ', Perm.mul_apply, aux_sym_5024]
  set l : Fin k → ℂ := fun j => if σ.SameCycle j₀ j then 1 else 0 with hl
  have hinv : ∀ a' b' h j, a t < a' → b' < a (t + 1) → aux_sym_7570 w.1 a' b' h → l (Q.S.M w.1 a' b' h j) = l j := by
    intro a' b' h j ha' hb' h_step_29033
    set P := Q.R.at w {T | T.re ∈ Ioo a' b' ∧ T.im < h} with hP
    have hsub : aux_sym_160 P ∈ aux_sym_60 {i | col i = t} := by
      unfold aux_sym_160 aux_sym_133
      apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have h_step_14342 : i ∈ P := by simpa using (List.mem_filter.1 hi).2
      have aux_sym_8919 : (Q.R.y w.aux_decl_326 i).re ∈ Ioo a' b' := by
        simp only [hP, AuxNs141.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h_step_14342
        exact h_step_14342.1
      have h_step_14475 : col i = t := aux_eq_lem_8897 Q w L a col t ha hcol i ⟨ha'.trans aux_sym_8919.1, aux_sym_8919.2.trans hb'⟩
      exact Subgroup.subset_closure ⟨i, by simpa using h_step_14475, rfl⟩
    obtain ⟨n, hn⟩ := h_step_9405 j _ hsub
    rw [(Q.edges w).2.2 _ _ _ j h_step_29033, ← hP, hn, aux_sym_5406]
    simp only [hl, Perm.sameCycle_pow_right]
  obtain ⟨e, he₁, he₂⟩ := aux_sym_451 k (d + 2) Q.S w.1 (a t) (a (t + 1)) l Q.pos hinv
  refine ⟨e, fun z hz => ⟨?_, (he₁ z hz).2⟩, fun x hx hreg y j => he₂ x hx hreg y j⟩
  obtain ⟨j, hj⟩ := (he₁ z hz).1
  rw [← hj, hl]
  dsimp only
  split_ifs <;> simp

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolySubgroupNs
