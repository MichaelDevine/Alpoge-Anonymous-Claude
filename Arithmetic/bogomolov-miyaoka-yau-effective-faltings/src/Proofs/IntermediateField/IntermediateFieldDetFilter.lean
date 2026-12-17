import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_879 : auxDef_9779 := by
  intro aux_sym_7413 ce K _ A
  have al := aux_sym_7413.alg K A
  have aux_sym_1403 := aux_sym_7413.mon K A
  have tr := aux_sym_7413.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      aux_sym_87 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    aux_sym_1403.pow _ w (aux_sym_1403.inf _ _ fun l => aux_sym_1403.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427⟩ => ?_⟩
  have sub (f g) (hf : AuxNs3956 A f) (hg : AuxNs3956 A g) : AuxNs3956 A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : AuxNs3956 A f) : AuxNs3956 A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : AuxNs3956 A fun τ => aux_sym_308 τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (aux_sym_1403.sup _ _ fun q => aux_sym_1403.sup _ _ fun σ => aux_sym_1403.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (aux_sym_1112 _ _)) (al.atom _ (aux_sym_1112 _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : AuxNs3956 A fun τ => (z.map τ.φ).aux_sym_118 τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (aux_sym_9427 ν)
      fun w j => h1 _ _ w _ _ m1 aux_sym_9946 j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (aux_sym_1403.atom _ (al.atom _ (aux_sym_9427 ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : AuxNs3956 A fun τ => (z.map τ.φ).aux_sym_4185 τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (aux_sym_7413.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (aux_sym_4723 i j)) (h1 _ _ _ _ _ m1 aux_sym_3185)).1))
    (tr.log _ (aux_sym_7413.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (aux_sym_6905 i j)) (h1 _ _ _ _ _ m1 aux_sym_8362)).1)⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
