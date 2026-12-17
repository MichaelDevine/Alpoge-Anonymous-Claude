import Proofs.MvPolynomial.MvpolyCardCoeff2
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AuxNs3482.B
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47 Z
open aux_sym_5167.V (AuxStruct13)
open Fintype (card)
namespace Z
theorem aux_lem_3994 {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : aux_sym_9536 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), aux_lem_2348 (aux_sym_768 _) (aux_sym_768 _), by simp⟩
theorem of_ring_hom_lem_48 {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : aux_sym_9536 g t a) :
    aux_sym_9536 g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← option_eq_lem_9, ← aux_sym_5461, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : AuxStruct13 K F), AuxNs245 z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have aux_sym_6682 : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := aux_lem_31978 ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, aux_sym_6682, mvpoly_aeval_eq_lem_61]
          exact (congrArg (aeval · (ρ i)) (option_eq_lem_9 (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, aux_sym_6682] at this
          exact aux_lem_316 S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (option_eq_lem_9 (x ∘ .inl) i Subtype.val)).symm.trans this
theorem aux_sym_10488 {x : ι → K} {x₀ : ι → F} {z : AuxStruct13 K F} (lc : AuxNs245 z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (aux_sym_4940 : AuxStruct302 G (x ∘ ε) x) (e : ¬ aux_sym_6190 (T 8 G) (x₀ ∘ ε)) {a} (h : AuxNs6360 G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, aux_sym_9084, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have aux_sym_7235 : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => aux_sym_5461 z.A.subtype x' P
  have aux_sym_2124 : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, aux_sym_9404, aux_sym_5495⟩ := aux_sym_299 K _ _ G _ x (aeval x q) aux_sym_4940 ⟨q, 1, aux_sym_9084, aux_sym_8407, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← aux_sym_7235 p]
  rw [← aux_sym_7235 q] at n aux_sym_5495 ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, aux_sym_3336, aux_sym_8253⟩ := aux_sym_10273 z.φ (t := x' ∘ ε) m0 n aux_sym_5495 ((aux_sym_2124 _).symm.trans h)
  exact ⟨_, aux_sym_3336, coeff_of_mvpoly_option_lem aux_sym_9404 j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (aux_sym_2124 (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : AuxStruct13 K F) : ∃ z' : AuxStruct13 L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold AuxStruct13.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem aux_sym_425 {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, aux_sym_9536 g (fun t : S => x (.inl t)) (x (.inl i))) : AuxStruct302 g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact aux_sym_3986 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact aux_sym_10828 (aux_lem_3994 (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem aux_lem_15969 (aux_sym_947 : mvpolyOptionAevalDef_9) : auxDef_229 := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have aux_sym_1691 := aux_le_lem_4708 2 k
  have aux_sym_1120 : 65536 ≤ T 2 k := aux_lem_30024 2 k
  choose ρ b r d using fun i => aux_sym_947 F S _ (c i) k (fun h => e (aux_sym_3986 Sum.inl_injective h (aux_sym_8093 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, aux_sym_9536 (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    aux_sym_10828 (aux_lem_3994 (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      aux_lem_8377 (b i) (aux_decl_769 1 1 (Le.mul (j := 0) (.aux_decl_256 h2) (.aux_decl_256 (aux_le_lem_4708 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := aux_sym_9845 K
  obtain ⟨z', hz⟩ := push φ z
  have aux_sym_6534 := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => of_ring_hom_lem_48 φ (A i),
    ⟨fun i => aux_sym_6534 (.inl i), fun p => aux_sym_6534 (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact aux_sym_425 (of_ring_hom_lem_136 φ i) (by omega) (by omega) fun i => of_ring_hom_lem_48 φ (A i)
  · rintro a ⟨p, q, bp, aux_sym_9084, n, o⟩
    rw [← aux_sym_5461, ← aux_sym_5461] at o
    rw [← aux_sym_5461] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (aux_sym_10488 lc v (aux_sym_425 i (by omega) (by omega) fun i => aux_sym_10828 (A i) hG)
      (fun h => e (aux_sym_10828 ((E (Sum.elim c y)).symm ▸ h :) (aux_le_lem_5015 (by omega) le_rfl))) ⟨p, q, bp, aux_sym_9084, n, mul_inv_cancel_left₀ n _⟩)).1

end AuxNs3482.B
