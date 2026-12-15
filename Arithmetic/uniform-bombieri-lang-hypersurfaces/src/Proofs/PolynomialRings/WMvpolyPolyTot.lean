import Proofs.CoreArithmetic.WSchemesCurvesNs264
import Proofs.ArtinGalois.GeneralPositionCutOutIn
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs196Mem
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.ArtinGalois.ArtinGaloisNs2964AbsLeMono
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs1966.W
open MvPolynomial Set UniformPoints2.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem mvpoly_poly_tot_deg_exists_lem {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def threeSiteGhzOrWittVar (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem card_eq_lem_386 {ι : Type} (i : ι) : threeSiteGhzOrWittVar N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem coeff_tot_deg_le_lem_4 {ι : Type} (i : ι) : (threeSiteGhzOrWittVar N σ i).totalDegree ≤ 1 + N * σ := by
  rw [card_eq_lem_386]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem mvpoly_poly_ideal_eq_zero_lem_2 {ι : Type} (i : ι) (m) : ((threeSiteGhzOrWittVar N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [threeSiteGhzOrWittVar, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z := by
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

def matrix_linear_le_lem_4 (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem polynomial_rings_le_lem_16 (y : ℕ) : ArtinGaloisNs2964.A 3 y ≤ SchemesCurvesNs264 7 (20 + 1) y :=
  ((ArtinGaloisNs2964.ArtinGaloisNs322.ideal_exists_of_prime_lem 3 y).trans (ack_mono_right 7 (((ArtinGaloisNs2964.ArtinGaloisNs322.matrix_linear_prop_of_mvpoly_poly_lem_16 y).trans_eq (core_arithmetic_eq_lem_3654 (k := 3) (j := 20)).symm).trans (core_arithmetic_le_lem_1754 (by omega) le_rfl le_rfl)))).trans_eq core_arithmetic_eq_lem_15894.symm
theorem polynomial_rings_le_lem_1670 (i g : ℕ) : MatrixLinearNs2212.U i g ≤ SchemesCurvesNs264 7 ((20 + 1) * i) g := by
  unfold MatrixLinearNs2212.U
  exact AbelianHeightsNs314.convexMeasureDef_32 (fun i => (ArtinGaloisNs2964.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (polynomial_rings_le_lem_16 _)) i
theorem combinatorics_graph_le_lem_2542 (σ : ℕ) : MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 σ) ≤ E (100 ^ 2) σ := by
  have m : AbelianHeightsNs314 7 2 σ ((σ + 1) ^ σ) := .pow (.computable_eq_lem_30 .coreArithmeticDef_56) .coreArithmeticDef_56
  have g : AbelianHeightsNs314 7 6 σ (matrix_linear_le_lem_4 σ) := .computable_eq_lem_30 (.add (.add (.mul m m) (.mul .coreArithmeticDef_56 .coreArithmeticDef_56)) .coreArithmeticDef_56)
  exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 9 _) g).mono

theorem prime_exists_of_ideal_lem_2 (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight (MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 σ)) Z := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, artinGaloisDef_1138, hg⟩ := UniformPoints2.CombinatoricsGraphNs196.abs_sum_le_of_matrix_det_lem T d
  choose a ha using fun i => mvpoly_poly_tot_deg_exists_lem (d _ (artinGaloisDef_1138 i))
  have : Algebra.IsAlgebraic ℚ PolynomialRingsNs.ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra PolynomialRingsNs.ArtinGaloisStruct462 k := (IsAlgClosed.lift (R := ℚ) (S := PolynomialRingsNs.ArtinGaloisStruct462) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have core_arithmetic_ne_zero_lem_70 := Nat.le_mul_self ((σ + 1) ^ σ)
  have matrix_linear_le_lem_512 := Nat.mul_le_mul_right σ l
  have mvpolyPolyIdealDef_138 : ∀ i : Fin n, MatrixLinearNs2212.PolynomialRingsNs8 (matrix_linear_le_lem_4 σ) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((coeff_tot_deg_le_lem_4 i).trans (by unfold matrix_linear_le_lem_4; omega)), fun m => by
      rw [coeff_map]
      exact MatrixLinearNs2212.artin_galois_le_lem_1626 ((mvpoly_poly_ideal_eq_zero_lem_2 i m).trans_lt (by unfold matrix_linear_le_lem_4; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = eval x (g i) := fun i x => by
    rw [ha, card_eq_lem_386]
    simp
  have h := (h_step_hyp_17284 k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (matrix_linear_le_lem_4 σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold matrix_linear_le_lem_4
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (mvpolyPolyIdealDef_138 i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (artinGaloisDef_1138 i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end UniformPoints2.PolynomialRingsNs1966.W
