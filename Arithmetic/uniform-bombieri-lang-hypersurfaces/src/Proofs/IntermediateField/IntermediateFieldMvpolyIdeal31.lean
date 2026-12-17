import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq20
set_option autoImplicit false

open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs5378.K
namespace AuxNs620
variable {σ τ : Type} {g : ℕ}
theorem aux_lem_23129 {P : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g P) (o : 1 ≤ g) (i : σ) : AuxNs30 (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, aux_lem_28408 (by omega)]⟩
theorem aux_sym_373 (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, AuxNs3482.Le j (AuxNs3482.T 0 (U 0 g)) g := .aux_decl_256 ((aux_le_lem_2112 0 g).trans (AuxNs3482.aux_le_lem_4708 0 _))
  aux_le_lem_9081 0 5 (.add (.mul (.add x .aux_sym_373) (.pow (.add x .aux_sym_373) x)) (.add (.add x x) .aux_sym_373))

theorem aux_sym_3817 (aux_sym_5331 : auxDef_4762) (h_step_15251 : submoduleIdealAlgHomDef_2) (aux_sym_7269 : auxDef_10264) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ aux_sym_7787)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ aux_sym_7787)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (aux_sym_3 : ∀ p' : Ideal (MvPolynomial τ aux_sym_7787), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : AuxNs547 (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := aux_sym_7269 aux_sym_7787 aux_sym_7787
  obtain ⟨q, hq, aux_sym_1323, aux_sym_1492⟩ := lift K H p hH aux_sym_3
  have n := aux_sym_373 g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((card_le_of_mvpoly_lem_16 (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := aux_le_lem_2112 _ _
  have aux_sym_6886 : ∀ l, AuxNs30 (U 1 (U 1 g)) (gen H l) := fun l =>
    ((aux_sym_5331 K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (aux_lem_23129 ((aux_lem_8133 (g := g + 2) (by omega) (aux_lem_22122 (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).aux_sym_9758 (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (h_step_15251 K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap aux_sym_7787 K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (aux_sym_6886 l)).1 (h l)
  simp only [Set.mem_setOf_eq, alg_hom_coeff_eq_of_mvpoly_lem_2] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => aux_decl_44 (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨aux_sym_1492 f h.1 μ, ?_⟩)
    (e.le (aux_sym_1323 P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((mvpoly_le_lem_41 μ f).trans h.2).trans (aux_sym_604 (aux_sym_604 (c := 2) le_rfl))
end AuxNs620
open AuxNs620
theorem aux_lem_28303 (aux_sym_5331 : auxDef_4762) (cmp : auxDef_10406) (h_step_15251 : submoduleIdealAlgHomDef_2) (h_step_40174 : mvpolyIdealOptionDef) (aux_sym_7269 : auxDef_10264) : auxDef_7507 := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (aux_sym_373 g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (aux_sym_407 aux_sym_7787 (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 aux_sym_5258 aux_sym_9913 using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := aux_sym_7269 aux_sym_7787 K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) aux_sym_7787 => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have aux_sym_6886 : ∀ l, AuxNs30 (U 1 g) (rename (aux_sym l) (map (algebraMap ℤ aux_sym_7787) (H l))) := fun l =>
      (((aux_sym_5331 K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (aux_lem_804 g.le_succ (aux_sym_5258 l))).mono (by omega)).aux_sym_9758 (by omega) (aux_injective_lem_272 l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (aux_sym l) (map (algebraMap ℤ aux_sym_7787) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (aux_sym_6886 l)).1 (h l)) fun l => (ev _).2 ((option_aeval_eq_of_mvpoly_lem_5 _ l _).trans ((aeval_map_algebraMap aux_sym_7787 _ _).trans (aux_sym_9913 l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : aux_sym_407 aux_sym_7787 z = aux_sym_407 aux_sym_7787 (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (AuxNs620.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ aux_sym_7787) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ aux_sym_7787).injective_int (e.trans (map_zero _).symm))) (aux_sym_407 aux_sym_7787 z) (hp z (aux_sym_11009.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := aux_le_lem_2112 _ _
    exact ((h_step_40174 K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => aux_lem_23044 (Sum.elim y a) (by omega) (.inr l)).mono (aux_sym_604 (aux_sym_604 (c := 21) le_rfl))
  · choose H H0 aux_sym_8701 aux_sym_9913 using h
    have u : U 1 g ≤ U 11 g := aux_sym_2393
    exact ((h_step_40174 K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (aux_sym_3817 aux_sym_5331 h_step_15251 aux_sym_7269 (by omega) c' (fun l => rename (aux_sym l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (aux_sym_8701 l)) _ (fun l => (option_aeval_eq_of_mvpoly_lem_5 _ l _).trans (aux_sym_9913 l))
        fun p _ hH le => AuxNs620.min (z := Sum.elim y a) i H0 p hH le)).mono (aux_sym_604 le_rfl)
  · have s := (h_step_40174 K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact aux_lem_23044 a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := aux_lem_23044 a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans aux_sym_2393, aux_lem_9357 (g := U 1 (U 35 (U 1 g))) (aux_sym_604 (aux_sym_604 (c := 36) le_rfl))
      ((aux_sym_5331 K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (aux_iff_lem_589.1 m))
    exact s.2.le (J := ⊥) (fun P e aux_sym_6886 => by_contra fun n => z ⟨P, n, aux_sym_6886, e⟩) e

end AuxNs5378.K
