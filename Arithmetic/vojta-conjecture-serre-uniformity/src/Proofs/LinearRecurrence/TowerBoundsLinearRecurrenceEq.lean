import Proofs.PolynomialRings.TowerBoundsFinrankSeparableExists
import Proofs.LinearRecurrence.PolynomialRingsNs10PolyMatrixCoeff

noncomputable section
namespace Arithmetic2.TowerBounds
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open scoped Matrix

namespace LinearRecurrenceNs50

private theorem linear_recurrence_eq_of_mvpoly_poly_lem_8 {σ : Type} {g : ℕ} {μ : MvPolynomial Unit ℤ} (h : Bounded2 g μ) :
    Bounded2 g (rename (fun _ : Unit => (none : Option σ)) μ) := by
  classical
  have hinj : Function.Injective (fun _ : Unit => (none : Option σ)) := fun a b _ => Subsingleton.elim a b
  refine ⟨(totalDegree_rename_le _ μ).trans h.1, le_trans (le_of_eq ?_) h.2⟩
  rw [support_rename_of_injective hinj,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hinj hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ hinj]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) (k : ℕ) :
    Bounded2 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_le_lem_182 P k
  unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem coeff_prop_of_mvpoly_poly_lem_14 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) (k : ℕ) : Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ K : Type} [CommRing K] [Algebra ℤ K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (h : ∀ i ∈ s, Bounded2 n (f i)) : Bounded2 (n + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LinearRecurrenceNs88.mvpoly_poly_le_lem_90 n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact LinearRecurrenceNs88.polynomial_rings_prop_of_mvpoly_poly_lem_1126
      (LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem linear_recurrence_prop_of_mvpoly_poly_lem_10 {σ ι : Type} [Fintype ι] {a b : ℕ} (A B : Matrix ι ι (MvPolynomial σ ℤ))
    (hA : ∀ i j, Bounded2 a (A i j)) (hB : ∀ i j, Bounded2 b (B i j)) (i j : ι) :
    Bounded2 (a + b + Fintype.card ι) ((A * B) i j) := by
  have h := card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ (fun l => A i l * B l j) (a + b)
    fun l _ => LinearRecurrenceNs88.polynomial_rings_prop_of_mvpoly_poly_lem_300 (hA i l) (hB l j)
  rw [Finset.card_univ] at h
  rw [Matrix.mul_apply]
  exact h

private theorem linear_recurrence_prop_of_mvpoly_poly_lem_16 {σ ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ}
    (A : Matrix ι ι (MvPolynomial σ ℤ)) (hA : ∀ i j, Bounded2 a (A i j)) (j : ℕ) (i l : ι) :
    Bounded2 (j * (a + Fintype.card ι)) ((A ^ j) i l) := by
  induction j generalizing i l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact LinearRecurrenceNs88.mvpoly_poly_eq_lem_34 _
    · exact LinearRecurrenceNs88.mvpoly_poly_le_lem_90 _
  | succ j ih =>
    rw [pow_succ]
    refine LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 (le_of_eq ?_) (linear_recurrence_prop_of_mvpoly_poly_lem_10 _ _ ih hA i l)
    ring

private theorem nat_deg_eq_of_poly_lem {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (q : Polynomial R)
    (hq : q.Monic) (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (LinearRecurrenceNs88.polyMatrixCoeffDef_2 q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree,
        φ (LinearRecurrenceNs88.polyMatrixCoeffDef_2 q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ k := by omega
      simp only [LinearRecurrenceNs88.polyMatrixCoeffDef_2, coeff_ne_zero_of_val_lem, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [LinearRecurrenceNs88.polyMatrixCoeffDef_2]
    · intro k _ hk
      have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [LinearRecurrenceNs88.polyMatrixCoeffDef_2, coeff_ne_zero_of_val_lem, hd]
    · simp

private theorem linear_recurrence_eq_of_matrix_lem_40 {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (T : Matrix ι ι S)
    (u : ι → S) (α : S) (h : T *ᵥ u = α • u) (j : ℕ) : (T ^ j) *ᵥ u = α ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private theorem sum_mem_of_matrix_lem_20 {S ι κ : Type} [CommRing S] [Fintype ι] (s : Finset κ) (r : κ → S)
    (A : κ → Matrix ι ι S) (u : ι → S) : (∑ j ∈ s, r j • A j) *ᵥ u = ∑ j ∈ s, r j • (A j *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

private theorem coeff_dvd_of_poly_lem {S : Type} [CommRing S] [IsDomain S] (p : Polynomial S) (t : S)
    (ht : t ≠ 0) (hp : p.eval t = 0) (n : ℕ) (hn : ∀ d < n, p.coeff d = 0) : t ∣ p.coeff n := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 hn
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp
  have hq : q.eval t = 0 := (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ ht)
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have h := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add q)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hq] at h
  exact ⟨-(q.divX.eval t), by linear_combination h⟩

end LinearRecurrenceNs50

open LinearRecurrenceNs50 in
theorem linear_recurrence_eq_lem_208 : TowerBounds.LinearRecurrenceNs50 := by
  intro hχ g k σ _ _ θ Φ Ψ hθ hΦ hΨ
  classical
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hθ
  set φ : MvPolynomial σ ℤ →+* MvPolynomial σ k := (aeval (X : σ → MvPolynomial σ k)).toRingHom with h_step_hyp_7710
  have hφ : ∀ p, φ p = map (Int.castRingHom k) p := fun p => by
    rw [h_step_hyp_7710]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp
  have h_inj_hyp_330 : Function.Injective φ := by
    have h : (φ : MvPolynomial σ ℤ → MvPolynomial σ k) = map (Int.castRingHom k) := funext hφ
    rw [h]
    exact map_injective _ (Int.castRingHom k).injective_int
  have hRb := linear_recurrence_eq_of_mvpoly_poly_lem_8 (σ := σ) h_step_hyp_38966
  set P := optionEquivLeft ℤ σ (rename (fun _ : Unit => (none : Option σ)) μ) with h_step_hyp_50862
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2
    ((map_ne_zero_iff _ (rename_injective _ fun a b _ => Subsingleton.elim a b)).2 hμ0)
  have h_eq_hyp_274 : P.eval₂ φ (C θ) = 0 := by
    have h : ∀ q : MvPolynomial Unit ℤ, aeval (fun o : Option σ => o.elim (C θ) (X : σ → MvPolynomial σ k))
        (rename (fun _ : Unit => (none : Option σ)) q) = C (aeval (fun _ : Unit => θ) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h_step_hyp_7710, h_step_hyp_50862, polynomial_rings_eq_of_mvpoly_poly_lem_666, h, h_step_hyp_47262, map_zero]
  have h_eq_hyp_6742 : P.natDegree ≤ g := by
    rw [h_step_hyp_50862, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hRb.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at h_eq_hyp_274
    refine hP0 ?_
    rw [hC, (map_eq_zero_iff φ h_inj_hyp_330).1 h_eq_hyp_274, map_zero]
  set c := P.leadingCoeff
  have hc0 : φ c ≠ 0 := (map_ne_zero_iff φ h_inj_hyp_330).2 (Polynomial.leadingCoeff_ne_zero.2 hP0)
  have hcb : Bounded2 g c := coeff_prop_of_mvpoly_poly_lem_14 hRb _
  set W := P.integralNormalization with h_eq_hyp_5796
  have h_step_hyp_59764 : W.Monic := Polynomial.monic_integralNormalization hP0
  have h_tot_deg_le_hyp : W.natDegree = P.natDegree := Polynomial.natDegree_integralNormalization
  have h_step_hyp_44912 : ∀ j, Bounded2 (g * g) (W.coeff j) := fun j => by
    rw [h_eq_hyp_5796, Polynomial.integralNormalization_coeff]
    split_ifs
    · exact LinearRecurrenceNs88.mvpoly_poly_eq_lem_34 _
    · have h := LinearRecurrenceNs88.polynomial_rings_prop_of_mvpoly_poly_lem_300 (coeff_prop_of_mvpoly_poly_lem_14 hRb j)
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 (coeff_prop_of_mvpoly_poly_lem_14 hRb P.natDegree) (P.natDegree - 1 - j))
      refine LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h
      have ht : (P.natDegree - 1 - j) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - j) * g = ((P.natDegree - 1 - j) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  set α : MvPolynomial σ k := φ c * C θ with h_step_hyp_17980
  have h_step_hyp_53648 : W.eval₂ φ α = 0 := by
    have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd φ (C θ)
    rw [h_eq_hyp_274, mul_zero] at h
    exact h
  set T := LinearRecurrenceNs88.polyMatrixCoeffDef_2 W
  have h_le_hyp_12414 : ∀ a b, Bounded2 (g * g) (T a b) := LinearRecurrenceNs88.linear_recurrence_prop_of_mvpoly_poly_lem_12 W h_step_hyp_44912
  set u : Fin W.natDegree → MvPolynomial σ k := fun i => α ^ (i : ℕ) with h_step_hyp_42056
  have h_step_hyp_98 : (T.map φ) *ᵥ u = α • u := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← pow_succ']
    exact nat_deg_eq_of_poly_lem φ W h_step_hyp_59764 α h_step_hyp_53648 i
  set Q := optionEquivLeft ℤ σ Φ with h_step_hyp_55996
  have h_step_hyp_24324 : Q.natDegree ≤ g := by
    rw [h_step_hyp_55996, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hΦ.1
  set M : Matrix (Fin W.natDegree) (Fin W.natDegree) (MvPolynomial σ ℤ) :=
    ∑ j ∈ Finset.range (g + 1), (c ^ (g - j) * Q.coeff j) • T ^ j with h_step_hyp_22732
  have he : Fintype.card (Fin W.natDegree) ≤ g := by
    rw [Fintype.card_fin, h_tot_deg_le_hyp]
    exact h_eq_hyp_6742
  have hMb : ∀ a b, Bounded2 ((g + 1) ^ 3) (M a b) := by
    intro a b
    rw [h_step_hyp_22732, Matrix.sum_apply]
    refine LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 _ _ (g * g + g + g * (g * g + g)) fun j hj => ?_)
    · rw [Finset.card_range]
      nlinarith
    · have hj : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Matrix.smul_apply, smul_eq_mul]
      refine LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (LinearRecurrenceNs88.polynomial_rings_prop_of_mvpoly_poly_lem_300
        (LinearRecurrenceNs88.polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hcb (g - j)) (coeff_prop_of_mvpoly_poly_lem_14 hΦ j))
        (linear_recurrence_prop_of_mvpoly_poly_lem_16 T h_le_hyp_12414 j a b))
      have h1 : (g - j) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g j)
      have h2 : j * (g * g + Fintype.card (Fin W.natDegree)) ≤ g * (g * g + g) :=
        Nat.mul_le_mul hj (by omega)
      omega
  have h_step_hyp_15050 : M.map φ = ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) • (T.map φ) ^ j := by
    ext a b
    simp only [h_step_hyp_22732, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul,
      ← Matrix.map_pow]
  have hsum : ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) * α ^ j = φ c ^ g * Ψ := by
    have h_le_hyp_12496 : Ψ = Q.eval₂ φ (C θ) := by rw [h_step_hyp_7710, h_step_hyp_55996, polynomial_rings_eq_of_mvpoly_poly_lem_666]
    rw [h_le_hyp_12496, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le h_step_hyp_24324), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_mul, map_pow, h_step_hyp_17980, mul_pow, ← pow_sub_mul_pow (φ c) hj']
    ring
  have h_det_hyp_42 : (M.map φ) *ᵥ u = (φ c ^ g * Ψ) • u := by
    rw [h_step_hyp_15050, sum_mem_of_matrix_lem_20, ← hsum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [linear_recurrence_eq_of_matrix_lem_40 _ u α h_step_hyp_98 j, smul_smul]
  have hu0 : u ≠ 0 := fun h => by
    have h1 := congrFun h ⟨0, by omega⟩
    simp [h_step_hyp_42056] at h1
  have matrix_linear_exists_lem_1318 : φ c ^ g * Ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hΨ
  have h_ne_zero_hyp_686 : (M.charpoly.map φ).eval (φ c ^ g * Ψ) = 0 := by
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
    rw [Matrix.sub_mulVec, h_det_hyp_42]
    funext x
    simp [Matrix.scalar_apply]
  have hdvd : φ c ^ g * Ψ ∣ φ M.charpoly.trailingCoeff := by
    have h := coeff_dvd_of_poly_lem (M.charpoly.map φ) _ matrix_linear_exists_lem_1318 h_ne_zero_hyp_686 M.charpoly.natTrailingDegree
      fun d hd => by rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd, map_zero]
    rw [Polynomial.coeff_map] at h
    exact h
  have hB := hχ M ((g + 1) ^ 3) hMb
  refine ⟨M.charpoly.trailingCoeff, Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (Matrix.charpoly_monic M).ne_zero,
    LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (hB.2 _), ?_⟩
  · have h3 : Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1 ≤ (g + 2) ^ 3 := by nlinarith
    calc (Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1) ^ 2 ≤ ((g + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (g + 2) ^ 6 := by ring
  · rw [← hφ]
    exact (dvd_mul_left Ψ (φ c ^ g)).trans hdvd

end Arithmetic2.TowerBounds
