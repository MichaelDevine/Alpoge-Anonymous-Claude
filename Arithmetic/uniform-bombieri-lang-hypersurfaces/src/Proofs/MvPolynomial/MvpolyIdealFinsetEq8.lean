import Proofs.General.AuxLemmas1075
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap15
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.IntermediateField.IntermediateFieldMvpolyCardLe
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5879.W
open MvPolynomial Set AuxNs2186.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem aux_decl_4 {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def aux_sym_3790 (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem aux_eq_lem_9305 {ι : Type} (i : ι) : aux_sym_3790 N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem mvpoly_le_lem_269 {ι : Type} (i : ι) : (aux_sym_3790 N σ i).totalDegree ≤ 1 + N * σ := by
  rw [aux_eq_lem_9305]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem coeff_le_lem_7 {ι : Type} (i : ι) (m) : ((aux_sym_3790 N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [aux_sym_3790, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ aux_sym_9017.AuxStruct27.AuxNs200 B Z := by
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k X)
  have s : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, zeroLocus k q ⊆ X := fun q m x p => hX.ge fun A a => p A (m.1.2 fun y r => hX.le r A a)
  refine ⟨zeroLocus k '' (vanishingIdeal k X).minimalPrimes, (encard_image_le _ _).trans (f.cast_ncard_eq.ge.trans (Nat.cast_le.2 h1)),
    (sUnion_subset (forall_mem_image.2 s)).antisymm fun x m => ?_, forall_mem_image.2 fun q m => ?_⟩
  · obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := k) (singleton_subset_iff.2 m))
    exact ⟨_, ⟨q, a, rfl⟩, fun p r => b r x rfl⟩
  have p := m.1.1
  have e := IsPrime.vanishingIdeal_zeroLocus (K := k) q
  refine ⟨⟨⟨q, Set.ext fun x => ⟨fun r => ⟨s q m r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun z => p.ne_top ?_, fun A A' r =>
    (p.mem_or_mem (e.le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩, {P ∈ q | P.totalDegree ≤ B}, fun _ r => r.2, ?_⟩
  · rw [← e, z, vanishingIdeal_empty]
  · exact (congrArg (zeroLocus k) (h2 q m)).trans (zeroLocus_span _)

def aux_decl_53 (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem aux_decl_396 (y : ℕ) : AuxNs6474.A 3 y ≤ aux_sym_2532 7 (20 + 1) y :=
  ((AuxNs6474.IntermediateFieldMvpolyNs7.aux_decl_21 3 y).trans (ack_mono_right 7 (((AuxNs6474.IntermediateFieldMvpolyNs7.aux_sym_378 y).trans_eq (aux_eq_lem_2495 (k := 3) (j := 20)).symm).trans (aux_le_lem_2605 (by omega) le_rfl le_rfl)))).trans_eq aux_eq_lem_10266.symm
theorem aux_sym_9453 (i g : ℕ) : AuxNs5378.U i g ≤ aux_sym_2532 7 ((20 + 1) * i) g := by
  unfold AuxNs5378.U
  exact aux_sym_5701.aux_decl_240 (fun i => (AuxNs6474.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (aux_decl_396 _)) i
theorem aux_lem_27392 (σ : ℕ) : AuxNs5378.U 9 (aux_decl_53 σ) ≤ E (100 ^ 2) σ := by
  have m : aux_sym_5701 7 2 σ ((σ + 1) ^ σ) := .pow (.aux_decl_289 .aux_decl_256) .aux_decl_256
  have g : aux_sym_5701 7 6 σ (aux_decl_53 σ) := .aux_decl_289 (.add (.add (.mul m m) (.mul .aux_decl_256 .aux_decl_256)) .aux_decl_256)
  exact (aux_sym_5701.aux_sym_387 (aux_sym_9453 9 _) g).mono

theorem aux_lem_18279 (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : aux_sym_9017.AuxStruct27.AuxNs200 σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ AuxNs5378.U 9 (aux_decl_53 σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ aux_sym_9017.AuxStruct27.AuxNs200 (AuxNs5378.U 9 (aux_decl_53 σ)) Z := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, aux_sym_7642, hg⟩ := AuxNs2186.MvpolySubmoduleNs2.aux_sym_3750 T d
  choose a ha using fun i => aux_decl_4 (d _ (aux_sym_7642 i))
  have : Algebra.IsAlgebraic ℚ AuxNs.aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra AuxNs.aux_sym_7787 k := (IsAlgClosed.lift (R := ℚ) (S := AuxNs.aux_sym_7787) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have aux_sym_838 := Nat.le_mul_self ((σ + 1) ^ σ)
  have aux_sym_2364 := Nat.mul_le_mul_right σ l
  have aux_sym_6886 : ∀ i : Fin n, AuxNs5378.AuxNs30 (aux_decl_53 σ) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((mvpoly_le_lem_269 i).trans (by unfold aux_decl_53; omega)), fun m => by
      rw [coeff_map]
      exact AuxNs5378.aux_lem_14828 ((coeff_le_lem_7 i m).trans_lt (by unfold aux_decl_53; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = eval x (g i) := fun i x => by
    rw [ha, aux_eq_lem_9305]
    simp
  have h := (h_step_15251 k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (aux_decl_53 σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold aux_decl_53
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (aux_sym_6886 i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (aux_sym_7642 i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end AuxNs2186.AuxNs5879.W
