module
public import Proofs.Measure.MeasureEventuallyFilterEq6
import Proofs.Finset.LogFinsetCardLt5
import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.FinsetNs4

theorem finset_eq_lem_107 (I : Finset aux_sym_247) : ∃ (I' : Finset aux_sym_247) (g : aux_sym_4202 aux_sym_247), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (aux_sym_3124 I).move g.1 = aux_sym_3124 I' ∧ (aux_sym_90 I).move g.1 = aux_sym_90 I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := aux_eq_lem_272 I I
  obtain ⟨g, hg, -, hm⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N}

private theorem aux_eq_lem_12531 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (p : auxDef_77 N → Prop) :
    aux_sym_10343.aux_sym_297 (fun a => p (g (aux_sym_383 I a))) = aux_sym_10343.aux_sym_297 fun a => p (aux_sym_383 I a) := by
  classical
  have key : ∀ a, g (aux_sym_383 I a) = aux_sym_383 I fun n => g (aux_sym_383 I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [aux_sym_383, hn]
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 _) n hn]; simp [aux_sym_383, hn]
  have inj : Function.Injective fun a (n : I) => g (aux_sym_383 I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (aux_sym_383 I) e).trans (key b).symm))
    funext n; simpa [aux_sym_383, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (aux_sym_383 I a) = aux_sym_383 I (e a) from key, aux_sym_10343.aux_sym_297]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem aux_eq_lem_5698 {α β : Type} (f : auxDef_77 N → α) (f' : auxDef_77 N → β)
    (h : aux_sym_6188 I (Setoid.ker f ⊓ Setoid.ker f') = aux_sym_6188 I (Setoid.ker f) + aux_sym_6188 I (Setoid.ker f')) (a : α) (b : β) :
    aux_sym_10343.aux_sym_297 (fun c => (f (aux_sym_383 I c), f' (aux_sym_383 I c)) = (a, b)) =
      aux_sym_10343.aux_sym_297 (fun c => f (aux_sym_383 I c) = a) * aux_sym_10343.aux_sym_297 fun c => f' (aux_sym_383 I c) = b := by
  have hH : ∀ {γ : Type} (u : auxDef_77 N → γ), aux_sym_6188 I (Setoid.ker u) = aux_sym_10343.H fun c => u (aux_sym_383 I c) :=
    fun u => (of_finset_lem_19 I _).trans (aux_sym_10343.aux_eq_lem_11571 fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using aux_sym_10343.aux_eq_lem_9071 (by rw [← hp, ← hH, ← hH, h]) a b

theorem aux_eq_lem_5376 {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I) {g : Equiv.Perm (auxDef_77 N)}
    (hg : Renaming g I) (h : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y')
    (h' : aux_sym_6188 I (Y ⊓ Y'.move g) = aux_sym_6188 I Y + aux_sym_6188 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : aux_sym_384 N) (p : Equiv.Perm (auxDef_77 N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := aux_lem_28708 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.aux_eq_lem_6048 hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := aux_eq_lem_5698 (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := aux_eq_lem_5698 (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have aux_sym_7858 := aux_eq_lem_12531 (g := g.symm) hg.aux_decl_130 fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 aux_sym_7858
      rw [← aux_sym_7858, ← e2] at e1
      unfold aux_sym_10343.aux_sym_297 at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem finset_eq_lem_55 {I : Finset aux_sym_247} {Y Y' : aux_sym_384 aux_sym_247} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I)
    (h : aux_sym_6188 I (Y ⊓ Y') = aux_sym_6188 I Y + aux_sym_6188 I Y') :
    ∃ (k : aux_sym_4202 aux_sym_247) (I' : Finset aux_sym_247), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).aux_sym_7508 I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := finset_eq_lem_107 I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have aux_sym_5952 : ∀ {Z : aux_sym_384 aux_sym_247}, Z.aux_sym_7508 I → Z.aux_sym_7508 (I ∪ I') := fun aux_sym_5944 => (AuxNs2836.aux_le_lem_6321 sub).trans aux_sym_5944
  have h_step_18625 : (Y'.move g.1).aux_sym_7508 I' := (hf ▸ (aux_sym_384.aux_iff_lem_1183 g.1).2 hY' : aux_sym_3124 I' ≤ _)
  obtain ⟨k, hk, h_step_51685, h_step_43907⟩ := aux_eq_lem_5376 (aux_sym_5952 hY) (aux_sym_5952 hY') hg
    (by rw [aux_eq_lem_13047 sub (le_inf hY hY'), aux_eq_lem_13047 sub hY, aux_eq_lem_13047 sub hY', h])
    (by rw [aux_eq_lem_1216 hd hY h_step_18625, aux_eq_lem_13047 sub hY,
      aux_eq_lem_13047 Finset.subset_union_right h_step_18625])
  exact ⟨⟨k, _, hk⟩, I', hd, h_step_51685, h_step_43907 ▸ h_step_18625⟩

end aux_sym_4249.FinsetNs4
