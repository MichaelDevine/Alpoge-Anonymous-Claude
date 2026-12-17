import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.MvPolynomial.MvpolyPolyComplex28
import Proofs.General.AuxLeLemmas198
import Proofs.General.AuxLemmas1636
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.MvpolyPolyNs86
open MvPolynomial aux_sym_4729 aux_sym_4729.aux_sym_6412
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] aux_sym_4729.A

theorem aux_decl_274 (h : aux_sym_9507 R η) : aux_sym_1701 R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := AuxNs924.aux_le_lem_5528 d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem aux_sym_11028 {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv auxDef_12410 R () x () x') (h : AuxNs30 R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (aux_lem_27216 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AuxNs924.aux_sym_738 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem aux_sym_238 (b : aux_sym_6058 R) (c : Fintype.card κ ≤ R) (a : aux_sym_1701 R η) {P : MvPolynomial (Option κ) ℤ} (h : aux_sym_1601 R P) :
    ∃ Q, AuxNs30 (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), of_mvpoly_lem_194 (AuxNs924.of_mvpoly_card_lem_2 (R := A (0 + 1) R) (AuxNs4961.aux_sym_151 c)
    (Fintype.card_option.trans_le (AuxNs4961.ad b (AuxNs4961.aux_sym_151 c) (AuxNs4961.aux_sym_2745 b (by decide)))) (AuxNs4961.aux_sym_2745 b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (AuxNs4961.aux_sym_151 h.1), fun m => ?_⟩) ((AuxNs924.aux_le_lem_5047 (AuxNs4961.aux_sym_7269 b)).trans AuxNs4961.aux_eq_lem_6854.le), fun x => ?_⟩
  · cases o
    exacts [AuxNs924.mvpoly_lem_295 (aux_lem_7231 a (AuxNs4961.aux_sym_151 le_rfl)), aux_sym_10128 (AuxNs4961.aux_sym_2745 b (by decide)) _]
  · rw [coeff_map]
    exact aux_lem_7231 (AuxNs924.aux_lem_17504 (h.2 m) (le_trans (by decide) b)) (AuxNs4961.aux_sym_151 le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : aux_sym_7604 R S) : aux_sym_7604 R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (aux_lem_27216 l Sum.inr_injective a) (aux_lem_27216 l Sum.inr_injective b)

theorem aux_sym_7755 : aux_sym_3883 := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_238 b c (aux_decl_274 a) (h P p)
  have l : 1 ≤ A 9 R := AuxNs4961.aux_sym_2745 b (by decide)
  replace aux_sym_1323 : AuxNs30 (A 9 R) Q := of_mvpoly_lem_194 aux_sym_1323 (AuxNs4961.aux_le_lem_8047 (by decide))
  refine (aux_sym_1492 _).symm.trans ((aux_sym_215 Q x').2 (fun n k => (aux_sym_11028 l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans aux_sym_1323.1), fun m => ?_⟩).1 ((aux_sym_215 Q x).1 (fun s s0 => (aux_sym_1492 _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [aux_sym_1323.2 m, AuxNs924.aux_sym_738 l], fun S d => by
  have id := ((K.AuxNs366.aux_sym_407 Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.AuxNs366.aux_sym_4696 (A 9 R) {z | aux_sym_1701 (A 9 R) z} (AuxNs4961.aux_sym_7269 b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := AuxNs4961.aux_eq_lem_6854.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | AuxNs30 (A 9 R) f} => aux_sym_1009 K.AuxNs366.aux_sym_1298 a3 (R := A 20 R)
    (AuxNs4961.up (AuxNs4961.ad b e (AuxNs4961.aux_le_lem_8047 (by decide)))) (AuxNs4961.up (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_3081 b e) (AuxNs4961.up e))) g.2.2
  refine ⟨ζ, aux_sym_8209 (aux_lem_7231 a1 (AuxNs4961.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end AuxNs5875.Q.MvpolyPolyNs86
