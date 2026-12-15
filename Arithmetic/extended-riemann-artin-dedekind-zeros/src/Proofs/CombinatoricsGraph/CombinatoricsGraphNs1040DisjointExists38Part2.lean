module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.ComplexAnalyticNs196CardLt44
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs1040

theorem disjoint_exists_lem_38 (I : Finset CombinatoricsGraphNs16) : ∃ (I' : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400 CombinatoricsGraphNs16), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I' ∧ (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := disjoint_eq_lem_2 I I
  obtain ⟨g, hg, -, hm⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N}

private theorem combinatorics_graph_eq_lem_4750 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (p : ConvexMeasureStruct2 N → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun a => p (g (extend_2 I a))) = ComplexAnalyticNs196.card_abs_prod_le_lem fun a => p (extend_2 I a) := by
  classical
  have key : ∀ a, g (extend_2 I a) = extend_2 I fun n => g (extend_2 I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [extend_2, hn]
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 _) n hn]; simp [extend_2, hn]
  have inj : Function.Injective fun a (n : I) => g (extend_2 I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (extend_2 I) e).trans (key b).symm))
    funext n; simpa [extend_2, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (extend_2 I a) = extend_2 I (e a) from key, ComplexAnalyticNs196.card_abs_prod_le_lem]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem combinatorics_graph_eq_lem_2090 {α β : Type} (f : ConvexMeasureStruct2 N → α) (f' : ConvexMeasureStruct2 N → β)
    (h : artinGaloisDef_934 I (Setoid.ker f ⊓ Setoid.ker f') = artinGaloisDef_934 I (Setoid.ker f) + artinGaloisDef_934 I (Setoid.ker f')) (a : α) (b : β) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun c => (f (extend_2 I c), f' (extend_2 I c)) = (a, b)) =
      ComplexAnalyticNs196.card_abs_prod_le_lem (fun c => f (extend_2 I c) = a) * ComplexAnalyticNs196.card_abs_prod_le_lem fun c => f' (extend_2 I c) = b := by
  have hH : ∀ {γ : Type} (u : ConvexMeasureStruct2 N → γ), artinGaloisDef_934 I (Setoid.ker u) = ComplexAnalyticNs196.H fun c => u (extend_2 I c) :=
    fun u => (combinatorics_graph_eq_lem_270 I _).trans (ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using ComplexAnalyticNs196.combinatorics_graph_eq_lem_3342 (by rw [← hp, ← hH, ← hH, h]) a b

theorem combinatorics_graph_exists_lem_138 {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)}
    (hg : Renaming g I) (h : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y')
    (h' : artinGaloisDef_934 I (Y ⊓ Y'.move g) = artinGaloisDef_934 I Y + artinGaloisDef_934 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : ConvexMeasureNs106 N) (p : Equiv.Perm (ConvexMeasureStruct2 N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := convex_measure_eq_lem_6604 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.combinatorics_graph_eq_lem_2218 hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := combinatorics_graph_eq_lem_2090 (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := combinatorics_graph_eq_lem_2090 (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_lem_4750 (g := g.symm) hg.core_arithmetic_eq_lem_90 fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 matrix_linear_eq_lem_9940
      rw [← matrix_linear_eq_lem_9940, ← e2] at e1
      unfold ComplexAnalyticNs196.card_abs_prod_le_lem at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem disjoint_exists_lem_22 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I)
    (h : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') :
    ∃ (k : SchemesCurvesNs400 CombinatoricsGraphNs16) (I' : Finset CombinatoricsGraphNs16), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).ArtinGaloisNs2186 I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := disjoint_exists_lem_38 I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have matrix_eq_zero_lem_168 : ∀ {Z : ConvexMeasureNs106 CombinatoricsGraphNs16}, Z.ArtinGaloisNs2186 I → Z.ArtinGaloisNs2186 (I ∪ I') := fun IsConvexMeasureExistsPred82 => (CombinatoricsGraphNs422.combinatorics_graph_le_lem_1876 sub).trans IsConvexMeasureExistsPred82
  have h_le_hyp_5198 : (Y'.move g.1).ArtinGaloisNs2186 I' := (hf ▸ (ConvexMeasureNs106.convex_measure_iff_lem_210 g.1).2 hY' : coreArithmeticDef_826 I' ≤ _)
  obtain ⟨k, hk, h_step_hyp_58398, h_step_hyp_49604⟩ := combinatorics_graph_exists_lem_138 (matrix_eq_zero_lem_168 hY) (matrix_eq_zero_lem_168 hY') hg
    (by rw [combinatorics_graph_eq_lem_4932 sub (le_inf hY hY'), combinatorics_graph_eq_lem_4932 sub hY, combinatorics_graph_eq_lem_4932 sub hY', h])
    (by rw [combinatorics_graph_eq_of_disjoint_lem_6 hd hY h_le_hyp_5198, combinatorics_graph_eq_lem_4932 sub hY,
      combinatorics_graph_eq_lem_4932 Finset.subset_union_right h_le_hyp_5198])
  exact ⟨⟨k, _, hk⟩, I', hd, h_step_hyp_58398, h_step_hyp_49604 ▸ h_le_hyp_5198⟩

end PlacedTensorLiouville.CombinatoricsGraphNs1040
