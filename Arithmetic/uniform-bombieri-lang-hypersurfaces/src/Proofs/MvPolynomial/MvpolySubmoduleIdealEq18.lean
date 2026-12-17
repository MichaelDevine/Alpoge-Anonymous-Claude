import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.MvPolynomial.MvpolyPolyMatrix109
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open aux_sym_10583 AuxNs AuxNs6474
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs5378.K

namespace AuxNs4648
variable {K ι : Type} [Field K] [Algebra aux_sym_7787 K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, AuxStruct196 g c ∧ algebraMap aux_sym_7787 K c = f.coeff m) :
    ∃ P, AuxNs30 g P ∧ map (algebraMap aux_sym_7787 K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap aux_sym_7787 K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap aux_sym_7787 K).injective]
  · rw [← (algebraMap aux_sym_7787 K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem aux_sym_196 (aux_sym_9900 : aux_sym_9636) (aux_sym_5331 : auxDef_4762) (hK : IsAlgClosed K) {x : K} (h : aux_sym_4729.K.AuxNs3201.AuxNs4648.aux_sym_3135 g x) : ∃ c, AuxStruct196 (U (1 + 1) g) c ∧ algebraMap aux_sym_7787 K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := aux_le_lem_7045 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (aux_le_lem_2112 1 g)) fun m =>
    ((aux_sym_9900 K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, aux_sym_4729.ev ((), y) (map (algebraMap aux_sym_7787 K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic aux_sym_7787 x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one aux_sym_7787 x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← aux_eq_lem_10980 1 1 g]
  refine ⟨c, (aux_sym_5331 aux_sym_7787 Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.aux_sym_9758 (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap aux_sym_7787 K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end AuxNs4648
open AuxNs4648
theorem aux_lem_1023 (aux_sym_9900 : aux_sym_9636) (aux_sym_3597 : aux_sym_1728) (aux_sym_5331 : auxDef_4762) : submoduleIdealAlgHomDef_2 := fun K σ κ _ _ _ _ g hc hK => by
  have b := aux_le_lem_7045 0 g
  refine ⟨fun S a un aux_sym_3724 => ?_, fun V aux_sym_3724 => le_antisymm ((aux_sym_4729.K.AuxNs3201.aux_decl_358 V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, aux_sym_10448⟩ := (aux_sym_3597 aux_sym_7787 σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := aux_sym_3724 c c' (aux_sym_10448.aux_sym_19 (aux_le_lem_2112 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using aux_sym_10448 (X j) (aux_sym_10128 (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (aux_sym_604 le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (aux_sym_5331 K (κ ⊕ σ) Empty g hc').2.2.2.1
  have aux_sym_4494 := Set.finite_of_encard_le_coe n
  rw [aux_sym_4494.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, aux_sym_9368, -, -, aux_sym_9616⟩ := aux_sym_9900 K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, aux_sym_1323, aux_sym_1492⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) aux_sym_7787 → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap aux_sym_7787 K) P), fun P => (aux_sym_4729.K.AuxNs3201.mvpoly_aeval_le_lem_14 (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := aux_le_lem_2112 2 g
  have aux_sym_6691 : 65536 ≤ U 2 g := le_add_self.trans (aux_le_lem_7045 1 g)
  obtain ⟨c1, c2⟩ := aux_sym_4729.K.AuxNs3201.AuxNs4648.aux_sym_216 (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := aux_sym_4494.toFinset.image φ) aux_sym_6691 ((le_self_add.trans hc).trans l)
    (fun x u x' v => aux_sym_3724 _ _ (fun P p => by simpa only [aux_sym_1492] using v _ (Finset.mem_image_of_mem _ (aux_sym_4494.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (aux_sym_1323 P).trans ((aux_sym_4494.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans aux_sym_2393))
  have aux_sym_8421 : aux_sym_4729.A 4 (U 2 g) ≤ U 9 g := (aux_le_lem_4935 (k := 4) (c := 2) le_rfl).trans aux_sym_2393
  have t8 : aux_sym_4729.A 8 (U 2 g) ≤ U 10 g := aux_le_lem_4935 (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans aux_sym_8421, fun q u => ⟨AuxNs547.mono (c2 q u).1 aux_sym_8421, fun em => le_antisymm (((c2 q u).2 x1 (aux_sym_9368 un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans aux_sym_2393)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, aux_lem_28408 (le_trans (by omega) (aux_le_lem_7045 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (aux_sym_196 aux_sym_9900 aux_sym_5331 hK z).imp fun _ y => ⟨y.1.mono (aux_sym_604 t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine aux_sym_4729.K.AuxNs3201.AuxNs4648.aux_sym_7748 (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((aux_sym_9616 S).1 aux_sym_3724) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end AuxNs5378.K
