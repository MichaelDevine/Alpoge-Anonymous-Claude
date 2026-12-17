module
public import Proofs.Derivation.DerivationMvpolyMatrix52
public import Proofs.Polynomial.PolyMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

private theorem aux_lem_12575 : AuxNs6355 0 (1 : aux_sym_765 g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem AuxNs6355.aux_decl_100 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → aux_sym_765 g)
    (hF : ∀ i ∈ t, AuxNs6355 (deg i) (F i)) : AuxNs6355 (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact aux_lem_12575
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem AuxNs6355.aux_sym_39 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → aux_sym_765 g)
    (hF : ∀ i ∈ t, AuxNs6355 d (F i)) : AuxNs6355 d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aux_lem_19906 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem aux_lem_22358 (M : ℕ) (f : Frame g M) : AuxNs6355 (auxDef_4242 g) (auxDef_10476 M f) :=
  ⟨fun τ => auxDef_8630 M τ f, aux_eq_lem_10688 M f⟩

private theorem AuxNs6355.aux_lem_101 {d : ℕ} (n : ℤ) {F : aux_sym_765 g} (hF : AuxNs6355 d F) :
    AuxNs6355 d ((n : aux_sym_765 g) * F) := by
  have h := (alg_hom_complex_lem_23 (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem aux_lem_18561 (M : ℕ) (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    AuxNs6355 (4 ^ g) (sumDef_171 M n) := by
  refine AuxNs6355.aux_sym_39 _ _ fun σ _ => AuxNs6355.aux_lem_101 _ ?_
  have hσ : (prodDef_72 M σ).1 = ∏ s, aux_sym_3115 M (σ s) := by
    rw [prodDef_72]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : aux_sym_10374 g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact AuxNs6355.aux_decl_100 _ _ _ fun s _ => aux_lem_8698 M (σ s)

private theorem eq_zero_of_finset_sum_lem_6 {s : Finset ℕ} (E : ℕ) {F : ℕ → aux_sym_765 g}
    (hF : ∀ d ∈ s, AuxNs6355 (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : AuxNs1421 (matrixDef_67 x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (matrixDef_67 x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, h_step_2287⟩ := eq_of_matrix_complex_lem_290 hτ κ
    have h2 := map_sum (aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_42 y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, h_step_2287, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ aux_sym_8036 => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem AuxNs6355.aux_eq_zero_lem_11 {s : Finset ℕ} {F : ℕ → aux_sym_765 g}
    (hF : ∀ d ∈ s, AuxNs6355 d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  eq_zero_of_finset_sum_lem_6 0 hF h

theorem alg_hom_lem_9 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) :
    AuxNs4854 d (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, aux_lem_12575, by rw [map_one, mul_one]⟩

private theorem aux_lem_6747 (d : ℕ) : AuxNs4854 d (0 : aux_sym_10545 g) :=
  ⟨0, 0, 1, one_ne_zero, aux_lem_19906 _, aux_lem_12575, by rw [zero_mul, map_zero]⟩

private theorem aux_lem_4311 : AuxNs4854 0 (1 : aux_sym_10545 g) := by
  have h := alg_hom_lem_9 (g := g) aux_lem_12575
  rwa [map_one] at h

theorem AuxNs4854.mul {d e : ℕ} {x y : aux_sym_10545 g} (hx : AuxNs4854 d x)
    (hy : AuxNs4854 e y) : AuxNs4854 (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_step_29304, h_step_25185⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_step_29304, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← h_step_25185]
    ring

theorem AuxNs4854.add {d : ℕ} {x y : aux_sym_10545 g} (hx : AuxNs4854 d x)
    (hy : AuxNs4854 d y) : AuxNs4854 d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', h_step_29304, h_step_25185⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul h_step_29304, ?_⟩
  · refine AuxNs6355.add ?_ ?_
    · convert hP.mul h_step_29304 using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← h_step_25185]
    ring

theorem AuxNs4854.aux_lem_101 {d : ℕ} (n : ℤ) {x : aux_sym_10545 g} (hx : AuxNs4854 d x) :
    AuxNs4854 d ((n : aux_sym_10545 g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : aux_sym_765 g) * P, Q, hQ, hP.aux_lem_101 n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem AuxNs4854.aux_decl_100 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → aux_sym_10545 g)
    (hx : ∀ i ∈ t, AuxNs4854 (deg i) (x i)) :
    AuxNs4854 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact aux_lem_4311
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem AuxNs4854.aux_sym_39 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → aux_sym_10545 g)
    (hx : ∀ i ∈ t, AuxNs4854 d (x i)) : AuxNs4854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aux_lem_6747 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem AuxNs4854.pow {w : ℕ} {x : aux_sym_10545 g} (hx : AuxNs4854 w x) (n : ℕ) :
    AuxNs4854 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact aux_lem_4311
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem aeval_of_mvpoly_lem_45 {σ : Type*} {w : σ → ℕ} {x : σ → aux_sym_10545 g}
    (hx : ∀ s, AuxNs4854 (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : AuxNs4854 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine AuxNs4854.aux_sym_39 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine AuxNs4854.aux_lem_101 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact AuxNs4854.aux_decl_100 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem AuxNs4854.aux_eq_zero_lem_11 {s : Finset ℕ} {x : ℕ → aux_sym_10545 g}
    (hx : ∀ d ∈ s, AuxNs4854 d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, AuxNs6355 (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (AuxNs6355.aux_decl_100 (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (∏ d' ∈ s, Q d') =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have h_step_17208 : algebraMap (aux_sym_765 g) (aux_sym_10545 g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [eq_zero_of_finset_sum_lem_6 _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right h_step_17208

theorem aeval_eq_zero_of_mvpoly_lem_25 {σ : Type*} {w : σ → ℕ} {x : σ → aux_sym_10545 g}
    (hx : ∀ s, AuxNs4854 (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact AuxNs4854.aux_eq_zero_lem_11
      (fun n _ => aeval_of_mvpoly_lem_45 hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end aux_sym_5167.aux_sym_6953
