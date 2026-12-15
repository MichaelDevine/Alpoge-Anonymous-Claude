import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly
import Proofs.WittSubspace.DCarryWittMvpolyPoly

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem coeff_eq_zero_of_witt_lem_4 (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (Arithmetic2.D.wittMvpolyPolyDef_12 p) = 0 := by
  have h := Arithmetic2.D.coeff_eq_of_witt_prime_lem_2 p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem witt_teichmuller_poly_eq_lem_8 [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have infPlaceFinPlaceDiscrDef : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have h_step_hyp_26740 : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := Arithmetic2.D.coeff_eq_of_witt_prime_lem_2 p e (θ - e)
    rw [add_sub_cancel, infPlaceFinPlaceDiscrDef, coeff_eq_zero_of_witt_lem_4, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have polynomial_rings_eq_lem_496 : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, infPlaceFinPlaceDiscrDef, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [Arithmetic2.D.coeff_eq_lem_14, infPlaceFinPlaceDiscrDef, h_step_hyp_26740, hd, zero_pow hp0, zero_mul, add_zero]
  have core_arithmetic_exists_lem_758 : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, infPlaceFinPlaceDiscrDef, zero_mul, mul_zero]
  have schemes_curves_mem_lem_272 : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [Arithmetic2.D.coeff_eq_lem_14, pow_two, Arithmetic2.D.coeff_eq_lem_14, WittVector.mul_coeff_zero, infPlaceFinPlaceDiscrDef]
    simp [hp0]
  rw [hk, Arithmetic2.D.coeff_eq_of_witt_prime_lem_2, schemes_curves_mem_lem_272, core_arithmetic_exists_lem_758, coeff_eq_zero_of_witt_lem_4, Arithmetic2.D.coeff_eq_of_witt_prime_lem_2, polynomial_rings_eq_lem_496,
    coeff_eq_zero_of_witt_lem_4, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem witt_subspace_mem_of_mvpoly_poly_lem_80 {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem coeff_mem_of_witt_mvpoly_lem_8 {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem witt_teichmuller_coeff_mem_lem_2 {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem coeff_eq_of_mvpoly_poly_lem_302 (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section ComplexAnalyticNs64
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def IsPrimeCoeffAbsEqZeroPred (T : Finset ι) : Set (ConvexMeasureNs106 fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem witt_coeff_le_lem_6 (l : ι) (j : ℕ) (hj : j < 2) :
    (threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem supp_coeff_mem_lem_4 {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (IsPrimeCoeffAbsEqZeroPred T) := by
  rw [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_738 {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (mvpolyPolyMvpolyDef_76 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [mvpolyPolyMvpolyDef_76, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem supp_mem_of_mvpoly_poly_lem_12 (T : Finset ι) (f : MvPolynomial ι ℤ) :
    mvpolyPolySubmoduleDef_26 p K f ∈ supported K (IsPrimeCoeffAbsEqZeroPred T) := by
  rw [mvpolyPolySubmoduleDef_26, wittMvpolyPolyDef_30, coeff_eq_of_mvpoly_poly_lem_302]
  refine Subalgebra.pow_mem _ (witt_subspace_mem_of_mvpoly_poly_lem_80 (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [witt_coeff_le_lem_6 p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem poly_deriv_supp_mem_lem [CharP K p] (𝒟 : PlaquetteModels ι)
    (v : ConvexMeasureNs106 fun _ : ι ↦ 2) (core_arithmetic_eq_lem_15176 : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (wittMvpolyPolyDef_30 p K (𝒟.rel ⟨v.1.1, core_arithmetic_eq_lem_15176⟩)).coeff 1 - mvpolyPolySubmoduleDef_26 p K (mvpolyPolyMvpolyDef_76
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, core_arithmetic_eq_lem_15176⟩))) * X v ∈
      supported K (IsPrimeCoeffAbsEqZeroPred 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at core_arithmetic_eq_lem_15176 h1 ⊢
  subst h1
  have hrel : wittMvpolyPolyDef_30 p K (𝒟.rel ⟨l, core_arithmetic_eq_lem_15176⟩) = ((𝒟.ν ⟨l, core_arithmetic_eq_lem_15176⟩).map
      (aeval fun i : 𝒟.T ↦ threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K l) := polynomial_rings_eq_of_mvpoly_poly_lem_738 _ _ _
  rw [hrel, mvpolyPolySubmoduleDef_26, wittMvpolyPolyDef_30, polynomial_rings_eq_of_mvpoly_poly_lem_738, ← Polynomial.derivative_map,
    ← witt_coeff_le_lem_6 p K l 1 one_lt_two, witt_teichmuller_poly_eq_lem_8, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (MatrixLinearNs166 K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 core_arithmetic_eq_lem_15176, i.2]
  have hy : ((𝒟.ν ⟨l, core_arithmetic_eq_lem_15176⟩).map (aeval fun i : 𝒟.T ↦ threeSiteGhzOrWittVar p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, core_arithmetic_eq_lem_15176⟩) := by
    rw [PlaquetteModels.rel, polynomial_rings_eq_of_mvpoly_poly_lem_738, hT]
    simp [y]
  rw [hy]
  refine coeff_mem_of_witt_mvpoly_lem_8 (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine witt_teichmuller_coeff_mem_lem_2 _ ?_ k
    rw [witt_coeff_le_lem_6 p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact supp_coeff_mem_lem_4 p K hT' k
  · simp

end ComplexAnalyticNs64


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem mvpoly_poly_tot_deg_le_lem_104 {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (mvpolyPolyMvpolyDef_76 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [mvpolyPolyMvpolyDef_76, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem poly_deriv_le_of_mvpoly_lem {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem coeff_mem_of_mvpoly_poly_lem_76 [CharP K p] (hC : IsMvpolyPolyPrimeLePred46) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    mvpolyPolySubmoduleDef_26 p K f ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 c ∧
      (wittMvpolyPolyDef_30 p K f).coeff 1 ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := abs_mem_lem_232 h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem witt_subspace_mem_lem_394 {Q : MatrixLinearNs166 K 2 ι} {a b : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 b :=
  supp_iff_lem_50.2 fun m hm ↦ (supp_iff_lem_50.1 h m hm).trans hab

private theorem witt_subspace_mem_lem_28 (m : CombinatoricsGraphNs4 fun _ : ι ↦ 2) :
    (monomial m 1 : MatrixLinearNs166 K 2 ι) ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (deg_ne_lem p 1 m) :=
  supp_iff_lem_50.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem sum_prod_mem_lem_224 {β : Type} (s : Finset β) (f : β → MatrixLinearNs166 K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [deg_ne_lem] using witt_subspace_mem_lem_28 (p := p) (K := K) (0 : CombinatoricsGraphNs4 fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert witt_subspace_mem_lem_190 (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem witt_subspace_mem_of_submodule_lem_2 (H : Submodule K (MatrixLinearNs166 K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 r ≤ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ witt_subspace_mem_lem_394 hx h

private theorem matrix_linear_mem_of_submodule_lem_122 {H : Submodule K (MatrixLinearNs166 K 2 ι)} {x y : MatrixLinearNs166 K 2 ι} {r k : ℝ}
    (hx : x ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 r * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 k ≤
      H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ witt_subspace_mem_lem_190 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def wittSubspaceDef_806 (D : ConvexMeasureNs106 (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : CombinatoricsGraphNs4 fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def IsSubmodulePropPred10 (H : Submodule K (MatrixLinearNs166 K 2 ι)) (D : ConvexMeasureNs106 (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : MatrixLinearNs166 K 2 ι) (s : ConvexMeasureNs106 (fun _ : ι ↦ 2) → MatrixLinearNs166 K 2 ι) (β : ℝ)
    (m : CombinatoricsGraphNs4 fun _ : ι ↦ 2) : Prop :=
  (wittSubspaceDef_806 D m : ℝ) ≤ deg_ne_lem p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ wittSubspaceDef_806 D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (deg_ne_lem p 1 m + β * wittSubspaceDef_806 D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (deg_ne_lem p 1 m + β * wittSubspaceDef_806 D m)

variable {H : Submodule K (MatrixLinearNs166 K 2 ι)} {D : ConvexMeasureNs106 (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : MatrixLinearNs166 K 2 ι} {s : ConvexMeasureNs106 (fun _ : ι ↦ 2) → MatrixLinearNs166 K 2 ι} {β : ℝ}

private theorem witt_subspace_eq_lem_740 : IsSubmodulePropPred10 p H D b s β 0 := by
  refine ⟨by simp [wittSubspaceDef_806, deg_ne_lem], by simp [wittSubspaceDef_806], ?_, by simp⟩
  simpa [deg_ne_lem, wittSubspaceDef_806] using witt_subspace_mem_lem_28 (p := p) (K := K) (0 : CombinatoricsGraphNs4 fun _ : ι ↦ 2)

private theorem witt_subspace_prop_lem_688 (hb : b ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : CombinatoricsGraphNs4 fun _ : ι ↦ 2} (h₁ : IsSubmodulePropPred10 p H D b s β m₁)
    (h₂ : IsSubmodulePropPred10 p H D b s β m₂) : IsSubmodulePropPred10 p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : wittSubspaceDef_806 D (m₁ + m₂) = wittSubspaceDef_806 D m₁ + wittSubspaceDef_806 D m₂ := map_add _ _ _
  have hg : deg_ne_lem p 1 (m₁ + m₂) = deg_ne_lem p 1 m₁ + deg_ne_lem p 1 m₂ := map_add _ _ _
  have hr : deg_ne_lem p 1 (m₁ + m₂) + β * (wittSubspaceDef_806 D (m₁ + m₂) : ℝ) =
      deg_ne_lem p 1 m₁ + β * wittSubspaceDef_806 D m₁ + (deg_ne_lem p 1 m₂ + β * wittSubspaceDef_806 D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : MatrixLinearNs166 K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (deg_ne_lem p 1 m₂ + β * wittSubspaceDef_806 D m₂) := by
    rw [e₂]
    exact witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hb _) (witt_subspace_mem_lem_28 m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact witt_subspace_mem_lem_190 d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : MatrixLinearNs166 K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (matrix_linear_mem_of_submodule_lem_122 r₁ hΦ) ?_
    exact witt_subspace_mem_of_submodule_lem_2 H (le_of_eq (by ring)) (matrix_linear_mem_of_submodule_lem_122 r₂ d₁)

private theorem witt_subspace_prop_lem_564 (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : ConvexMeasureNs106 fun _ : ι ↦ 2) : IsSubmodulePropPred10 p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : MatrixLinearNs166 K 2 ι) = X v := rfl
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (Finsupp.single v 1) = val_iff_lem_160 p v := by simp [deg_ne_lem, Finsupp.weight_single]
  have hn : wittSubspaceDef_806 D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [wittSubspaceDef_806, Finsupp.weight_single]
  have hX' := witt_subspace_mem_lem_28 (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, IsPolyCoeffNatDegLePred6] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : val_iff_lem_160 p v = 1 := by simp [val_iff_lem_160, hD v h, hp]
    have hr : 1 + β =
        deg_ne_lem p 1 (Finsupp.single v 1) + β * (wittSubspaceDef_806 D (Finsupp.single v 1) : ℝ) := by
      simp [IsPolyCoeffNatDegLePred6, hn, h, h1]
    refine ⟨by simp [hn, IsPolyCoeffNatDegLePred6, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : deg_ne_lem p 1 (Finsupp.single v 1) =
        deg_ne_lem p 1 (Finsupp.single v 1) + β * (wittSubspaceDef_806 D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [IsPolyCoeffNatDegLePred6, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold val_iff_lem_160
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, IsPolyCoeffNatDegLePred6]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem witt_subspace_prop_lem_878 (hb : b ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : CombinatoricsGraphNs4 fun _ : ι ↦ 2) : IsSubmodulePropPred10 p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact witt_subspace_eq_lem_740
  | add m₁ m₂ h₁ h₂ => exact witt_subspace_prop_lem_688 hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact witt_subspace_eq_lem_740
    | succ k ih =>
      rw [Finsupp.single_add]
      exact witt_subspace_prop_lem_688 hb ih (witt_subspace_prop_lem_564 hD hs hd v)

end Substitution


section Bounds

private theorem abs_le_lem_2312 (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem witt_subspace_le_lem_1000 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have core_arithmetic_le_of_exp_norm_lem (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := abs_le_lem_2312 g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := core_arithmetic_le_of_exp_norm_lem 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem deg_eq_zero_of_mvpoly_poly_lem_2 {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (core_arithmetic_eq_lem_15176 : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact core_arithmetic_eq_lem_15176 (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem witt_subspace_ne_zero_lem_42 : IsWittSubspaceEqPred404 := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : MatrixLinearNs166 K 2 ι := mvpolyPolySubmoduleDef_26 p K (mvpolyPolyMvpolyDef_76 (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : MatrixLinearNs166 K 2 ι := (wittMvpolyPolyDef_30 p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : MatrixLinearNs166 K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have h_step_hyp_5298 : mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 = ∏ l, D l := by
    simp only [D, PlaquetteModels.matrix_linear_eq_lem_128, mvpolyPolySubmoduleDef_26, wittMvpolyPolyDef_30, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 = D l * E l := by
    rw [h_step_hyp_5298, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨h_eq_hyp_8490, h2'⟩ := poly_deriv_le_of_mvpoly_lem h1 fun k ↦ (h2 k).1
    exact_mod_cast (coeff_mem_of_mvpoly_poly_lem_76 p K hC (mvpoly_poly_tot_deg_le_lem_104 l.1 h_eq_hyp_8490 h2')).1
  have hR (l) : R l ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (coeff_mem_of_mvpoly_poly_lem_76 p K hC (mvpoly_poly_tot_deg_le_lem_104 l.1 h1 fun k ↦ (h2 k).1)).2
  have mvpoly_poly_tot_deg_le_lem_206 (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine witt_subspace_mem_lem_394 (sum_prod_mem_lem_224 s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have h_step_hyp_42560 : mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 β :=
    witt_subspace_mem_lem_394 (h_step_hyp_5298 ▸ mvpoly_poly_tot_deg_le_lem_206 Finset.univ) (by linarith)
  have hX (v : ConvexMeasureNs106 fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 1 := by
    refine supp_iff_lem_50.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [deg_ne_lem, Finsupp.weight_single, val_iff_lem_160, h, hp]
  let CoreArithmeticNs1746 (v : ConvexMeasureNs106 fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : ConvexMeasureNs106 fun _ : ι ↦ 2) : MatrixLinearNs166 K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (MatrixLinearNs166 K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittMvpolyPolyDef_30 p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : CoreArithmeticNs1746 v) : s v ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 h_step_hyp_42560 (hX v h.2)) (by linarith)) ?_
    exact witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (mvpoly_poly_tot_deg_le_lem_206 _) (hR _)) (by linarith)
  have hd (v) (h : CoreArithmeticNs1746 v) :
      mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 * X v - s v ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (wittMvpolyPolyDef_30 p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      witt_subspace_mem_lem_394 (mvpoly_poly_tot_deg_le_lem_206 _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := witt_subspace_prop_lem_878 h_step_hyp_42560 (fun v h ↦ h.2) hs' hd
  let ψ : MatrixLinearNs166 K 2 ι →ₐ[K] MatrixLinearNs166 K 2 ι := aeval (fun v ↦ if CoreArithmeticNs1746 v then s v else X v)
  have hψ (Q : MatrixLinearNs166 K 2 ι) : ψ Q ∈ supported K (IsPrimeCoeffAbsEqZeroPred 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : CoreArithmeticNs1746 v
      · have core_arithmetic_eq_lem_15176 := poly_deriv_supp_mem_lem p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (IsPrimeCoeffAbsEqZeroPred 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ supp_mem_of_mvpoly_poly_lem_12 p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE core_arithmetic_eq_lem_15176)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have matrix_linear_eq_lem_4296 : v.1.2 < 2 := v.2
        simp only [CoreArithmeticNs1746, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := witt_subspace_le_lem_1000 hL g
    rw [hβ]
    exact_mod_cast this
  have h_ne_zero_hyp_1696 : 0 ≤ β := by rw [hβ]; positivity
  have h_step_hyp_18768 (m) (hm : m ∈ A.support) :
      deg_ne_lem p 1 m ≤ g ∧ wittSubspaceDef_806 CoreArithmeticNs1746 m ≤ g := by
    have h := supp_iff_lem_50.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ (g - wittSubspaceDef_806 CoreArithmeticNs1746 m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := h_step_hyp_18768 m hm
    refine witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_42560 _) (key m).2.2.1) ?_
    rw [Nat.cast_sub matrix_linear_eq_zero_lem_508]
    nlinarith
  · refine deg_eq_zero_of_mvpoly_poly_lem_2 (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (supp_mem_of_mvpoly_poly_lem_12 p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * IsSubmoduleAbsLePred p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := h_step_hyp_18768 m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ g * monomial m (A.coeff m) -
        A.coeff m • (mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ (g - wittSubspaceDef_806 CoreArithmeticNs1746 m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if CoreArithmeticNs1746 v then mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ (g - wittSubspaceDef_806 CoreArithmeticNs1746 m) := by
      have matrix_eq_lem_588 : (monomial m (A.coeff m) : MatrixLinearNs166 K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [matrix_eq_lem_588, he, ← pow_sub_mul_pow _ matrix_linear_eq_zero_lem_508]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (witt_subspace_mem_of_submodule_lem_2 H ?_ (matrix_linear_mem_of_submodule_lem_122 hr (abs_mem_lem_232 h_step_hyp_42560 _)))
    rw [Nat.cast_sub matrix_linear_eq_zero_lem_508]
    nlinarith

end Arithmetic2.CurveReduction.EffectiveForm
