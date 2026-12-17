import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
set_option autoImplicit false
open MvPolynomial aux_sym_10583 AuxNs AuxNs6474
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs5378.K

namespace aux_sym_9993
variable {σ τ K : Type} [Field K] [Algebra aux_sym_7787 K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ aux_sym_7787}
theorem sum_of_card_lem_2 (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : AuxNs30 g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact aux_lem_14828 ((Finset.card_le_univ _).trans_lt c)
theorem mvpoly_lem_272 (h : 3 ≤ g) (i : σ) : AuxNs30 g (X i + 1 : MvPolynomial σ aux_sym_7787) := by
  have := sum_of_card_lem_2 (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(aux_lem_32190 (by omega)).1, (aux_sym_10128 (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem aux_sym_3724 (aux_sym_3597 : aux_sym_1728) {a : σ → K} (s : AuxNs620 g (aux_sym_407 aux_sym_7787 a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : aux_sym_7622 (U 9 g) {c : τ → aux_sym_7787 | aeval a (∑ i, c i • M i) = 0} := fun c c' aux_sym_10448 m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := aux_sym_7787) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (aux_sym_3597 aux_sym_7787 τ σ g l.le inferInstance).1 aux_sym_7787 c' c z aux_sym_10448.symm
  have e : ∀ (c : τ → aux_sym_7787) (z : σ → aux_sym_7787), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : AuxNs30 g (∑ i, X (.inl i) * rename Sum.inr (M i)) := sum_of_card_lem_2 (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : aux_sym_407 aux_sym_7787 a ≤ aux_sym_407 aux_sym_7787 w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.aux_sym_9758 (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem aux_sym_373 (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, AuxNs3482.Le j (AuxNs3482.T 0 (U 0 g)) g := fun _ => .aux_decl_256 ((aux_le_lem_2112 0 g).trans (AuxNs3482.aux_le_lem_4708 0 _))
  aux_le_lem_9081 0 4 ((((x 0).add .aux_sym_373).pow (x 1)).add (((x 1).add (x 1)).add .aux_sym_373))
theorem aux_decl_429 {P : MvPolynomial σ aux_sym_7787} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end aux_sym_9993
open aux_sym_9993
theorem aux_lem_3363 (h_step_15251 : submoduleIdealAlgHomDef_2) (aux_sym_3597 : aux_sym_1728) : aux_sym_556 := fun K σ κ _ _ _ _ g l a => by
  have n := aux_sym_9993.aux_sym_373 g
  have n' := aux_le_lem_2112 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → aux_sym_7787, c ∈ LinearMap.ker (Fintype.linearCombination aux_sym_7787 a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ aux_sym_7787)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := aux_sym_3724 (M := X) aux_sym_3597 (s.2.mono (aux_le_lem_2112 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((h_step_15251 aux_sym_7787 σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination aux_sym_7787 a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (aux_sym_604 (aux_sym_604 (c := 10) le_rfl))⟩
  have sp := aux_decl_429 d (by omega)
  have e : ∀ c : Option P.support → aux_sym_7787, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) aux_sym_7787)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : aux_sym_7787) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := aux_sym_3724 (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) aux_sym_3597 (s.2.mono (aux_le_lem_2112 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (aux_sym_3597 aux_sym_7787 (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have aux_sym_10146 := (c2 _ (mvpoly_lem_272 (by omega) none)).1 (by simp)
  have aux_sym_10046 := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul aux_sym_7787 (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at aux_sym_10146
  rw [aux_sym_10146, neg_one_smul, neg_add_eq_zero] at aux_sym_10046
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have aux_sym_6682 : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset aux_sym_6682).trans (d.trans (aux_le_lem_2112 _ _)), fun n => ?_⟩, aux_sym_6682, aux_sym_10046.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (aux_sym_604 (aux_sym_604 (c := 10) le_rfl)), aux_lem_28408 (le_trans (by omega) (aux_le_lem_7045 69 g))]
end AuxNs5378.K
