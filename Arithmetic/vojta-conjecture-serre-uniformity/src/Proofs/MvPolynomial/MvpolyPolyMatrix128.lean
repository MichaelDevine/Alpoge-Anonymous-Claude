import Proofs.MvPolynomial.MvpolyOptionAeval2
import Proofs.MvPolynomial.MvpolyPolyMatrix37

noncomputable section
namespace aux_sym_5167.AuxNs1827
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32
open scoped Matrix

namespace AuxNs2097

private theorem option_of_mvpoly_lem_2 {σ : Type} {g : ℕ} {μ : MvPolynomial Unit ℤ} (h : aux_sym_388 g μ) :
    aux_sym_388 g (rename (fun _ : Unit => (none : Option σ)) μ) := by
  classical
  have hinj : Function.Injective (fun _ : Unit => (none : Option σ)) := fun a b _ => Subsingleton.elim a b
  refine ⟨(totalDegree_rename_le _ μ).trans h.1, le_trans (le_of_eq ?_) h.2⟩
  rw [support_rename_of_injective hinj,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hinj hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ hinj]

private theorem aux_lem_9332 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) (k : ℕ) :
    aux_sym_388 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_84 P k
  unfold aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem coeff_of_mvpoly_option_lem_2 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : aux_sym_388 g H) (k : ℕ) : aux_sym_388 g ((optionEquivLeft ℤ σ H).coeff k) := by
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

private theorem aeval_eval_of_mvpoly_lem_8 {σ K : Type} [CommRing K] [Algebra ℤ K] (y : σ → K) (x : K)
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

private theorem sum_of_mvpoly_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (h : ∀ i ∈ s, aux_sym_388 n (f i)) : aux_sym_388 (n + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs3550.mvpoly_lem_83 n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact AuxNs3550.aux_lem_33424
      (AuxNs3550.aux_sym_6714 (Nat.le_add_right _ _) (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem of_mvpoly_matrix_lem_23 {σ ι : Type} [Fintype ι] {a b : ℕ} (A B : Matrix ι ι (MvPolynomial σ ℤ))
    (hA : ∀ i j, aux_sym_388 a (A i j)) (hB : ∀ i j, aux_sym_388 b (B i j)) (i j : ι) :
    aux_sym_388 (a + b + Fintype.card ι) ((A * B) i j) := by
  have h := sum_of_mvpoly_lem_2 Finset.univ (fun l => A i l * B l j) (a + b)
    fun l _ => AuxNs3550.aux_lem_8754 (hA i l) (hB l j)
  rw [Finset.card_univ] at h
  rw [Matrix.mul_apply]
  exact h

private theorem of_mvpoly_matrix_lem_30 {σ ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ}
    (A : Matrix ι ι (MvPolynomial σ ℤ)) (hA : ∀ i j, aux_sym_388 a (A i j)) (j : ℕ) (i l : ι) :
    aux_sym_388 (j * (a + Fintype.card ι)) ((A ^ j) i l) := by
  induction j generalizing i l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact AuxNs3550.aux_sym_413 _
    · exact AuxNs3550.mvpoly_lem_83 _
  | succ j ih =>
    rw [pow_succ]
    refine AuxNs3550.aux_sym_6714 (le_of_eq ?_) (of_mvpoly_matrix_lem_23 _ _ ih hA i l)
    ring

private theorem aux_lem_1462 {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (q : Polynomial R)
    (hq : q.Monic) (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (AuxNs3550.aux_decl_775 q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree,
        φ (AuxNs3550.aux_decl_775 q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := by omega
      simp only [AuxNs3550.aux_decl_775, aux_sym_8036, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [AuxNs3550.aux_decl_775]
    · intro k _ hk
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [AuxNs3550.aux_decl_775, aux_sym_8036, hd]
    · simp

private theorem eq_of_matrix_lem_923 {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (T : Matrix ι ι S)
    (u : ι → S) (α : S) (h : T *ᵥ u = α • u) (j : ℕ) : (T ^ j) *ᵥ u = α ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private theorem sum_eq_of_matrix_finset_lem_2 {S ι κ : Type} [CommRing S] [Fintype ι] (s : Finset κ) (r : κ → S)
    (A : κ → Matrix ι ι S) (u : ι → S) : (∑ j ∈ s, r j • A j) *ᵥ u = ∑ j ∈ s, r j • (A j *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

private theorem coeff_of_poly_eval_lem {S : Type} [CommRing S] [IsDomain S] (p : Polynomial S) (t : S)
    (ht : t ≠ 0) (hp : p.eval t = 0) (n : ℕ) (hn : ∀ d < n, p.coeff d = 0) : t ∣ p.coeff n := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 hn
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp
  have hq : q.eval t = 0 := (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ ht)
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have h := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add q)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hq] at h
  exact ⟨-(q.divX.eval t), by linear_combination h⟩

end AuxNs2097

open AuxNs2097 in
theorem aux_lem_6992 : AuxNs1827.AuxNs2097 := by
  intro hχ g k σ _ _ θ Φ Ψ hθ hΦ hΨ
  classical
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hθ
  set φ : MvPolynomial σ ℤ →+* MvPolynomial σ k := (aeval (X : σ → MvPolynomial σ k)).toRingHom with h_step_6776
  have hφ : ∀ p, φ p = map (Int.castRingHom k) p := fun p => by
    rw [h_step_6776]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp
  have h_step_53293 : Function.Injective φ := by
    have h : (φ : MvPolynomial σ ℤ → MvPolynomial σ k) = map (Int.castRingHom k) := funext hφ
    rw [h]
    exact map_injective _ (Int.castRingHom k).injective_int
  have hRb := option_of_mvpoly_lem_2 (σ := σ) h_step_34433
  set P := optionEquivLeft ℤ σ (rename (fun _ : Unit => (none : Option σ)) μ) with h_step_45036
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2
    ((map_ne_zero_iff _ (rename_injective _ fun a b _ => Subsingleton.elim a b)).2 hμ0)
  have h_step_1672 : P.eval₂ φ (C θ) = 0 := by
    have h : ∀ q : MvPolynomial Unit ℤ, aeval (fun o : Option σ => o.elim (C θ) (X : σ → MvPolynomial σ k))
        (rename (fun _ : Unit => (none : Option σ)) q) = C (aeval (fun _ : Unit => θ) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h_step_6776, h_step_45036, aeval_eval_of_mvpoly_lem_8, h, h_step_41775, map_zero]
  have h_step_38688 : P.natDegree ≤ g := by
    rw [h_step_45036, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hRb.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at h_step_1672
    refine hP0 ?_
    rw [hC, (map_eq_zero_iff φ h_step_53293).1 h_step_1672, map_zero]
  set c := P.leadingCoeff
  have hc0 : φ c ≠ 0 := (map_ne_zero_iff φ h_step_53293).2 (Polynomial.leadingCoeff_ne_zero.2 hP0)
  have hcb : aux_sym_388 g c := coeff_of_mvpoly_option_lem_2 hRb _
  set W := P.integralNormalization with h_step_33335
  have h_step_52881 : W.Monic := Polynomial.monic_integralNormalization hP0
  have h_step_16 : W.natDegree = P.natDegree := Polynomial.natDegree_integralNormalization
  have h_step_39649 : ∀ j, aux_sym_388 (g * g) (W.coeff j) := fun j => by
    rw [h_step_33335, Polynomial.integralNormalization_coeff]
    split_ifs
    · exact AuxNs3550.aux_sym_413 _
    · have h := AuxNs3550.aux_lem_8754 (coeff_of_mvpoly_option_lem_2 hRb j)
        (aux_lem_9332 (coeff_of_mvpoly_option_lem_2 hRb P.natDegree) (P.natDegree - 1 - j))
      refine AuxNs3550.aux_sym_6714 ?_ h
      have ht : (P.natDegree - 1 - j) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - j) * g = ((P.natDegree - 1 - j) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  set α : MvPolynomial σ k := φ c * C θ with h_step_15877
  have h_step_47483 : W.eval₂ φ α = 0 := by
    have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd φ (C θ)
    rw [h_step_1672, mul_zero] at h
    exact h
  set T := AuxNs3550.aux_decl_775 W
  have h_step_44532 : ∀ a b, aux_sym_388 (g * g) (T a b) := AuxNs3550.of_mvpoly_poly_lem_80 W h_step_39649
  set u : Fin W.natDegree → MvPolynomial σ k := fun i => α ^ (i : ℕ) with h_step_37092
  have h_step_73 : (T.map φ) *ᵥ u = α • u := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← pow_succ']
    exact aux_lem_1462 φ W h_step_52881 α h_step_47483 i
  set Q := optionEquivLeft ℤ σ Φ with h_step_49587
  have h_step_21559 : Q.natDegree ≤ g := by
    rw [h_step_49587, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hΦ.1
  set M : Matrix (Fin W.natDegree) (Fin W.natDegree) (MvPolynomial σ ℤ) :=
    ∑ j ∈ Finset.range (g + 1), (c ^ (g - j) * Q.coeff j) • T ^ j with h_step_20107
  have he : Fintype.card (Fin W.natDegree) ≤ g := by
    rw [Fintype.card_fin, h_step_16]
    exact h_step_38688
  have hMb : ∀ a b, aux_sym_388 ((g + 1) ^ 3) (M a b) := by
    intro a b
    rw [h_step_20107, Matrix.sum_apply]
    refine AuxNs3550.aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 _ _ (g * g + g + g * (g * g + g)) fun j hj => ?_)
    · rw [Finset.card_range]
      nlinarith
    · have hj : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Matrix.smul_apply, smul_eq_mul]
      refine AuxNs3550.aux_sym_6714 ?_ (AuxNs3550.aux_lem_8754
        (AuxNs3550.aux_lem_8754 (aux_lem_9332 hcb (g - j)) (coeff_of_mvpoly_option_lem_2 hΦ j))
        (of_mvpoly_matrix_lem_30 T h_step_44532 j a b))
      have h1 : (g - j) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g j)
      have h2 : j * (g * g + Fintype.card (Fin W.natDegree)) ≤ g * (g * g + g) :=
        Nat.mul_le_mul hj (by omega)
      omega
  have h_step_13287 : M.map φ = ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) • (T.map φ) ^ j := by
    ext a b
    simp only [h_step_20107, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul,
      ← Matrix.map_pow]
  have hsum : ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) * α ^ j = φ c ^ g * Ψ := by
    have h_step_44832 : Ψ = Q.eval₂ φ (C θ) := by rw [h_step_6776, h_step_49587, aeval_eval_of_mvpoly_lem_8]
    rw [h_step_44832, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le h_step_21559), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_mul, map_pow, h_step_15877, mul_pow, ← pow_sub_mul_pow (φ c) hj']
    ring
  have h_step_19339 : (M.map φ) *ᵥ u = (φ c ^ g * Ψ) • u := by
    rw [h_step_13287, sum_eq_of_matrix_finset_lem_2, ← hsum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [eq_of_matrix_lem_923 _ u α h_step_73 j, smul_smul]
  have hu0 : u ≠ 0 := fun h => by
    have h1 := congrFun h ⟨0, by omega⟩
    simp [h_step_37092] at h1
  have aux_sym_9449 : φ c ^ g * Ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hΨ
  have h_step_20209 : (M.charpoly.map φ).eval (φ c ^ g * Ψ) = 0 := by
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
    rw [Matrix.sub_mulVec, h_step_19339]
    funext x
    simp [Matrix.scalar_apply]
  have hdvd : φ c ^ g * Ψ ∣ φ M.charpoly.trailingCoeff := by
    have h := coeff_of_poly_eval_lem (M.charpoly.map φ) _ aux_sym_9449 h_step_20209 M.charpoly.natTrailingDegree
      fun d hd => by rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd, map_zero]
    rw [Polynomial.coeff_map] at h
    exact h
  have hB := hχ M ((g + 1) ^ 3) hMb
  refine ⟨M.charpoly.trailingCoeff, Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (Matrix.charpoly_monic M).ne_zero,
    AuxNs3550.aux_sym_6714 ?_ (hB.2 _), ?_⟩
  · have h3 : Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1 ≤ (g + 2) ^ 3 := by nlinarith
    calc (Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1) ^ 2 ≤ ((g + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (g + 2) ^ 6 := by ring
  · rw [← hφ]
    exact (dvd_mul_left Ψ (φ c ^ g)).trans hdvd

end aux_sym_5167.AuxNs1827
