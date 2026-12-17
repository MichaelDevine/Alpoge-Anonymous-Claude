import Proofs.MvPolynomial.MvpolyPolyMatrix211

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] aux_sym_2832.co aux_sym_3620.E
variable (aux_sym_1573 : AuxNs4987) (aux_sym_6713 : F.mvpolyIdealComplexDef_41) (p1 : aux_sym_3096.aux_sym_918) {j M M' R v : ℕ} (h_step_33566 : aux_sym_3620.aux_sym_6058 R) (hM : 0 < M') (aux_sym_9404 : DetComplexDerivStruct g r M' (aux_sym_1465 g M'))
  (eq : AuxNs5032 g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → aux_sym_3063 (g * j) (r * j) M' → aux_sym_3063 g r M'}
  (hπ : ∀ p : Fin j → aux_sym_3628 (g + r), (∀ i, p i ∈ aux_sym_10858 g r) →
    aux_sym_3452 j p ∈ aux_sym_10858 (g * j) (r * j) ∧ ∀ k, co M' (aux_sym_3452 j p) k = ∏ i, co M' (p i) (π i k))
  {ι : aux_sym_3063 g r M → aux_sym_3063 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : aux_sym_3063 g r M} {I : Fin v → aux_sym_3063 g r M}
include hπ in
theorem prod_eq_lem_120 {p : Fin j → aux_sym_3628 (g + r)} {c : aux_sym_3063 g r M'} (hp : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M' (p i) c ≠ 0) :
    co M' (aux_sym_3452 j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.aux_sym_138 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem of_mvpoly_lem_75 (p1 : aux_sym_3096.aux_sym_918) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : aux_sym_4958 f Z (2 ^ Z)) : aux_sym_8115 Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include aux_sym_1573 aux_sym_6713 p1 h_step_33566 hM aux_sym_9404 eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (aux_sym_3628 (g + r))} {W : Set (aux_sym_3628 (g * j + r * j))} (aux_sym_3048 : AuxNs6792 (aux_sym_10858 g r) (co M) Set.univ δ V)
    (aux_sym_3954 : AuxNs6792 (aux_sym_10858 (g * j) (r * j)) (co M') Set.univ δ W) (aux_sym_8407 : δ + 1 ≤ R₀) (aux_sym_6691 : (δ + 1) ^ Fintype.card (aux_sym_3063 g r M) ≤ R₀)
    (aux_sym_5404 : (δ + 1) ^ Fintype.card (aux_sym_3063 (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (aux_sym_3063 g r M') + 1 ≤ R) (aux_sym_10146 : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (aux_sym_6568 : ∀ p : Fin j → aux_sym_3628 (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → aux_sym_3452 j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.aux_sym_138 (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (AuxNs217 ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → aux_sym_3628 (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → aux_sym_3452 j p ∈ W → Φ (fun x : Fin j × Fin v => F.aux_sym_138 (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have aux_sym_638 : ∀ T k, F.aux_sym_138 (co M) c₀ T k = F.aux_sym_138 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.aux_sym_138, hι]
  have sV : V ⊆ aux_sym_10858 g r := by obtain ⟨_, -, rfl⟩ := aux_sym_3048; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := mvpoly_complex_iff_of_card_lem aux_sym_3048 aux_sym_8407 aux_sym_6691
  obtain ⟨μ', h_step_11073, n', e', a', 𝒢', aux_sym_5354, h_step_54695⟩ := mvpoly_complex_iff_of_card_lem aux_sym_3954 aux_sym_8407 aux_sym_5404
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := mvpoly_finset_le_lem_7 ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, aux_sym_9368⟩, aux_sym_9616⟩ := prod_of_finset_lem_7 (d := E 2 R)
    (s.filter fun f => aux_sym_8115 (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert aeval_of_mvpoly_complex_lem_10 (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), aux_sym_9368⟩, aux_sym_9616⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ aux_sym_10858 g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have aux_sym_7579 : R₀ ≤ R := le_trans (by nlinarith) aux_sym_10146
  have pr : ∀ {q : Fin j → aux_sym_3628 (g + r)}, (∀ i, q i ∈ aux_sym_10858 g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      aux_sym_5591 (co M' (aux_sym_3452 j q)) fun k => ∏ i, F.aux_sym_138 (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [prod_eq_lem_120 hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases aux_sym_6351 aux_sym_1573 aux_sym_6713 h_step_33566 hM aux_sym_9404 eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.aux_sym_138 (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, aux_sym_2616⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (of_mvpoly_lem_75 p1 f1), of_mvpoly_lem_75 p1 f1, aux_sym_2616⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (aux_sym_6568 p' (fun i => ⟨(g2 _ (h2 i).1 _ (aux_lem_30461 _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((h_step_54695 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (aux_sym_4033.aux_sym_60 ((aux_sym_5746.aux_sym_353 (Sum.inl (Sum.inr x))).mono (by omega))
      ((aux_sym_5746.aux_sym_353 (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (aux_sym_638 _ _)))).trans (aux_sym_638 _ _).symm
  · have := (g2 _ (hp' i).1 _ (aux_lem_30461 _ (hp i).2)).1 (hp i).1 F hF
    simp only [aux_sym_638] at this ⊢
    have key := h3 _ (aux_sym_4033.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact aux_sym_5746.aux_sym_353 _) (by omega) aux_sym_7579)
    simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (aux_sym_4033.comp (d := j + 1) (aux_sym_5354 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(aux_sym_5746.aux_sym_353 _).mono (by omega), (aux_sym_5746.aux_decl_100 _ fun _ => aux_sym_5746.aux_sym_353 _).mono (by simp)]) aux_sym_10146 aux_sym_7579)
    simp only [aux_sym_212, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((h_step_54695 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end aux_sym_2832.aux_sym_604
