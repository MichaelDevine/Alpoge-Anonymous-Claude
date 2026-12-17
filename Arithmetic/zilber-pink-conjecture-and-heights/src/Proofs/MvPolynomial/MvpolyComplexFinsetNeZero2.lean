import Proofs.MvPolynomial.MvpolyPolyMatrix211

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_6742
open aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_604 MvPolynomial AuxNs893
open aux_sym_3620 (E)
attribute [local irreducible] aux_sym_3620.E

theorem aux_sym_187 (aux_sym_1573 : AuxNs4987) (aux_sym_6713 : F.mvpolyIdealComplexDef_41) (p1 : aux_sym_3096.aux_sym_918) {κ : Type} [Fintype κ] {j R v e w : ℕ} (h_step_33566 : aux_sym_3620.aux_sym_6058 R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, AuxNs217 e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (aux_sym_10146 : 1 + (v + 1) * e ≤ R) (aux_sym_10046 : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ aux_sym_8115 (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => complex_eval_eq_of_mvpoly_lem_5 (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have aux_sym_1123 := aux_lem_28283 (K := F.aux_sym_4014) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : aux_decl_91 F.aux_sym_4014 (Set.range t ∪ Set.range u) = K at aux_sym_1123
  have h_step_42480 : IsAlgClosed K := hK ▸ inferInstance
  have aux_sym_10772 : ∀ c, t c ∈ K := fun c => hK ▸ mem_of_complex_lem_103 (Or.inl ⟨c, rfl⟩)
  have aux_sym_2527 : ∀ c, u c ∈ K := fun c => hK ▸ mem_of_complex_lem_103 (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 aux_sym_1123).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases aux_sym_660 aux_sym_1573 aux_sym_6713 h_step_33566 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, aux_sym_2616⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have aux_sym_6886 := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ aux_sym_2778 y2 => by
      rw [ev]; exact f1 _ ρ aux_sym_2778 (by rintro (i | i); exacts [i.elim, y2 i])
    exact mvpoly_aeval_ne_zero_of_complex_lem_4 (f := rename (Sum.elim Empty.elim id) G) (fun z => aux_sym_2616 (by rw [← ev, z, map_zero]))
      ⟨aux_sym_6886.1, fun m => by exact_mod_cast aux_sym_6886.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (mem_of_subfield_complex_lem_15 (of_subfield_complex_lem_9 (aux_sym_7729.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (aux_sym_7729.aux_sym_353 _).mul (aux_sym_7729.aux_sym_353 _))
        aux_sym_2527 (t := x) ((aux_lem_6541 _ _).trans ((ev _).trans f2)) fun y => z ((aux_lem_6541 _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : aux_decl_91 K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have aux_sym_10696 : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ mem_of_complex_lem_103 ⟨.inl o, rfl⟩
  have aux_sym_10031 : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine mem_of_subfield_complex_lem_15 (of_subfield_complex_lem_9 (aux_sym_7729.aux_sym_39 Finset.univ fun m => (aux_sym_7729.const (bL (some (c, m)))).mul
      (aux_sym_7729.aux_decl_100 Finset.univ fun o => of_subfield_complex_lem_2 (aux_sym_7729.aux_sym_353 o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ mem_of_complex_lem_103 ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (aux_sym_4033.aux_sym_39 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inl (some (c, m))))).mul
        (aux_sym_5746.aux_decl_100 Finset.univ fun o : Option (Fin v) => (aux_sym_5746.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact aux_sym_5746.aux_sym_353 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using aux_sym_10146)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (aux_sym_7729.aux_sym_39 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (aux_sym_7729.aux_sym_353 (Sum.inr (Sum.inl (some (c, m))))).mul
        (aux_sym_7729.aux_decl_100 Finset.univ fun o : Option (Fin v) => of_subfield_complex_lem_2 (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [aux_sym_7729.const (aux_sym_10772 c), aux_sym_7729.aux_sym_353 _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (aux_sym_4033.aux_sym_60 ((aux_sym_5746.aux_sym_353 (Sum.inl (Sum.inr l))).mono (by omega)) (((aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inl none))).mul
        (aux_sym_5746.aux_decl_100 Finset.univ fun i => aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using aux_sym_10046)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => aux_sym_10031 i _)
  rw [← hL] at mem
  have := aux_lem_451 h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end AuxNs5875.aux_sym_6742
