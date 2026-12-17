import Proofs.Computability.PrimeComputable

namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_le_lem_9327 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : aux_sym_5167.AuxNs4792 ι V), a.AuxNs149 k → a.AuxNs149 k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem list_sum_le_lem_3 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_sum_le_lem_3 l x hx).trans (Nat.le_add_left _ _)

theorem aux_le_lem_7874 {α : Type} : ∀ (x : aux_sym_7815 α), 1 ≤ aux_decl_877 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ aux_decl_877 x + aux_decl_877 y
    have := aux_le_lem_7874 x
    omega
  | .inf x y => by
    show 1 ≤ aux_decl_877 x + aux_decl_877 y
    have := aux_le_lem_7874 x
    omega

theorem list_le_lem_19 {α : Type} (x₀ : aux_sym_7815 α) : ∀ (l : List (aux_sym_7815 α)), ∀ x ∈ l, aux_decl_877 x ≤ aux_decl_877 (aux_sym_7815.listDef_3 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show aux_decl_877 x ≤ aux_decl_877 y + aux_decl_877 (aux_sym_7815.listDef_3 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_le_lem_19 x₀ l x hx).trans (Nat.le_add_left _ _)

theorem list_le_lem_10 {α : Type} (x₀ : aux_sym_7815 α) : ∀ (l : List (aux_sym_7815 α)), l.length ≤ aux_decl_877 (aux_sym_7815.listDef_3 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ aux_decl_877 y + aux_decl_877 (aux_sym_7815.listDef_3 x₀ l)
    have h1 := list_le_lem_10 x₀ l
    have h2 := aux_le_lem_7874 y
    omega

theorem aux_lem_27814 : auxDef_10747 := by
  intro T hT k' hk r hr
  have h_step_53081 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have h_step_42528 : (r.K T.o).AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 T.k) := aux_sym_7815.AuxNs366.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have h_step_40885 : (aux_sym_7815.listDef_3 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)))).AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 T.k) := h_step_42528
  have hKs := (aux_sym_7815.aux_lem_4021 _ _ _).1 h_step_40885
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have aux_sym_2965 : aux_decl_877 (r.K T.o) ≤ T.k :=
    (list_sum_le_lem_3 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : aux_decl_877 (aux_sym_7815.listDef_3 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := aux_sym_2965
  refine ⟨aux_sym_7815.AuxNs366.mono (aux_le_lem_9327 hk) hS, aux_sym_7815.AuxNs366.mono (aux_le_lem_9327 hk) h_step_42528, aux_sym_2965, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := list_le_lem_10 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 T.k) ∧
        (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ)) : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)).AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], aux_sym_7815.AuxNs366.mono (aux_le_lem_9327 hk) hw'.1, ?_, ?_⟩
    · have h1 := list_le_lem_19 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.c r.ω r.γ)) _ _ hmem
      have h2 : aux_decl_877 f.P ≤ aux_decl_877 (f.P ⊓ aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (aux_decl_877 f.P) (aux_decl_877 (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_step_53081⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
