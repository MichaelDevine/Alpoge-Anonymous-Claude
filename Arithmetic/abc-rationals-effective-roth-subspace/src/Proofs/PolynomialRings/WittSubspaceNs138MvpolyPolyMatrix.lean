import Proofs.PolynomialRings.WittSubspaceNs138PolynomialRingsNs1506
import Proofs.AbelianHeights.PolynomialRingsNs14MvpolyPolyMvpolyPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace PolynomialRingsNs1758

def mvpolyPolyMatrixDef_122 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem det_eq_of_mvpoly_poly_lem_6 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (mvpolyPolyMatrixDef_122 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (mvpolyPolyMatrixDef_122 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyPolyMatrixDef_122 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyPolyMatrixDef_122 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyPolyMatrixDef_122, mul_comm] using h
  · simpa [mvpolyPolyMatrixDef_122, mul_comm, hkj, Ne.symm hkj] using h

theorem det_ne_zero_of_mvpoly_poly_lem {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : IsMvpolyPolyPropPred238 T q x) :
    aeval x (mvpolyPolyMatrixDef_122 T q).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  set M := (mvpolyPolyMatrixDef_122 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← diff_det_eq_of_matrix_lem_6, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.abelian_heights_prop_of_sum_lem_8 T _ fun l hl => by simp [w, hl]]
    have h_eq_hyp_7176 := congrFun core_arithmetic_eq_lem_15176 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyPolyMatrixDef_122, Matrix.of_apply,
      Pi.zero_apply] at h_eq_hyp_7176
    rw [← h_eq_hyp_7176]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine abs_sum_le_lem_246 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def abs_exists_lem_108 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def mvpolyPolyMvpolyDef_244 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, abs_exists_lem_108 T ρ h j ^ (β j : ℕ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_742 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded2 g (ρ i)) (hh : Bounded2 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvpolyPolyMvpolyDef_244 T ρ h β) := by
  have hgen : ∀ j, Bounded2 g (abs_exists_lem_108 T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8
        _)
  have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 Finset.univ
      (fun j => abs_exists_lem_108 T ρ h j ^ (β j : ℕ)) fun j _ =>
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (hgen j) (β j : ℕ))
  simpa [mvpolyPolyMvpolyDef_244] using this

theorem prod_eq_of_mvpoly_poly_lem_4 {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyMvpolyDef_244 T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => MatrixLinearNs1236.PolynomialRingsNs14.subst p (ρ i))
      (fun o : Option T => o.elim (MatrixLinearNs1236.PolynomialRingsNs14.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, mvpolyPolyMvpolyDef_244, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [abs_exists_lem_108]

def mvpolyPolyAbsDef_2 {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1060 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded2 b (y β)) :
    Bounded2 (b + card J * D + card (J → Fin (D + 1))) (mvpolyPolyAbsDef_2 y) := by
  have h_step_hyp_18768 : ∀ β : J → Fin (D + 1), Bounded2 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hy β) _) (h_step_hyp_18768 β)
  simpa [mvpolyPolyAbsDef_2] using this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_708 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyAbsDef_2 y) =
        MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.mvpolyPolyDef_372 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.mvpolyPolyDef_372 _),
      MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.sum_prod_eq_lem_84]
  simp only [mvpolyPolyAbsDef_2, map_sum, map_mul, map_prod, map_pow, MatrixLinearNs1236.PolynomialRingsNs14.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def IsMvpolyPolyEqPred34 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def mvpolyPolyMvpolyDef_26 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename IsMvpolyPolyEqPred34 V)).coeff β

theorem mvpoly_poly_eq_lem_1704 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename IsMvpolyPolyEqPred34 V)) = sumAlgEquiv κ N O (MatrixLinearNs1236.PolynomialRingsNs14.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add P Q hP hQ =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [IsMvpolyPolyEqPred34]

theorem coeff_eq_of_mvpoly_poly_lem_28 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyMvpolyDef_26 V β) = (sumAlgEquiv κ N O
        (MatrixLinearNs1236.PolynomialRingsNs14.subst p V)).coeff β := by
  rw [← mvpoly_poly_eq_lem_1704, coeff_map]
  rfl

theorem abelian_heights_eq_of_mvpoly_poly_lem_6 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem coeff_exists_of_mvpoly_poly_lem_24 {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : IsMvpolyPolyPropPred238 T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (h_prod_ne_zero_hyp_6 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have coeff_ne_zero_of_val_lem : W' ≠ 0 := fun h => h_prod_ne_zero_hyp_6 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, artin_galois_exists_of_submodule_matrix_lem⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 coeff_ne_zero_of_val_lem)
  obtain ⟨MatrixLinearRingNs4, h_le_hyp_5952⟩ := det_eq_of_mvpoly_poly_lem_6 T q
  have key := MatrixLinearNs1236.PolynomialRingsNs54.PolynomialRingsNs10.supp_eq_lem_20 (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (mvpolyPolyMatrixDef_122 T q).det MatrixLinearRingNs4 (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (det_ne_zero_of_mvpoly_poly_lem T q x hx) h_le_hyp_5952
    (by rw [hW', abelian_heights_eq_of_mvpoly_poly_lem_6]; exact hW)
        (fun β' hβ' => artin_galois_exists_of_submodule_matrix_lem β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem matrix_linear_le_lem_2 {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hS
  have deriv_coeff_nat_deg_le_lem_6 : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (h_le_hyp_5482 b)
  have ideal_mem_lem_130 : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := deriv_coeff_nat_deg_le_lem_6 b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_step_hyp_44440 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := deriv_coeff_nat_deg_le_lem_6 g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using deriv_coeff_nat_deg_le_lem_6 g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (deriv_coeff_nat_deg_le_lem_6 M L _ le_rfl (by nlinarith))
  have h_finrank_le_hyp_18 : G M ≤ G (G M) := by have := ideal_mem_lem_130 (G M); omega
  have h_step_hyp_47216 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have val_fld_4718 := hmono hg₁
    have := ideal_mem_lem_130 (G (G M))
    change _ ≤ G (G (G M))
    omega
  have coreArithmeticDef_2274 : id ≤ G := fun b => by have := ideal_mem_lem_130 b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 4 ≤ 9 by norm_num) g).trans (core_arithmetic_le_of_exp_norm_lem g))

end PolynomialRingsNs1758

open PolynomialRingsNs1758 in
theorem polynomial_rings_eq_lem_5896 : IsPolynomialRingsEqPred690 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have h_le_hyp_2296 : ∀ i, Bounded2 (g + 1) (ρ i) :=
      fun i => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded2 (g + 1) h := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ g) hh
  have matrix_eq_zero_lem_168 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (mvpolyPolyMvpolyDef_244 T ρ h β) :=
      fun β => by
    simpa [matrix_eq_zero_lem_168] using polynomial_rings_prop_of_mvpoly_poly_lem_742 T ρ h (Nat.le_add_left 1 g) h_le_hyp_2296 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.mvpolyPolyMvpolyDef_90 (mvpolyPolyMvpolyDef_244 T ρ h β)).coeff
        m with hA
  have h_step_hyp_25858 : ∀ m β, aeval p (A m β) = (MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyMvpolyDef_244 T ρ h β)).coeff
      m :=
    fun m β => (MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.coeff_eq_of_mvpoly_poly_lem_12 _ _ _).symm
  have h_card_hyp_132 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, matrix_eq_zero_lem_168]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, h_sum_hyp_138⟩ := MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.sum_ne_zero_of_mvpoly_poly_lem_10
      (fun β => MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyMvpolyDef_244 T ρ h β)) n
    (fun β m i
        hi => by
          rw [MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.coeff_eq_of_mvpoly_poly_lem_12,
              MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.coeff_eq_zero_of_mvpoly_poly_lem_26 _ m i
                  ((supp_coeff_le_of_mvpoly_poly_lem_80 β).1.trans_lt hi),
                          map_zero])
    h_card_hyp_132
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) h_sum_hyp_138
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_hyp_25858, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, h_step_hyp_20072⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_left _ _)
          (MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.coeff_prop_of_mvpoly_poly_lem_40 (supp_coeff_le_of_mvpoly_poly_lem_80 β) m)) hex
  have hsum : ∑ β, aeval p (y β) • MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyMvpolyDef_244 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← h_step_hyp_20072 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_hyp_25858, mul_comm]
  have h_prod_ne_zero_hyp_6 : MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyAbsDef_2 y) ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_708]
    exact MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.abelian_heights_ne_zero_lem_380
        fun h0 => hβ₀ (congrFun h0 β₀)
  have h_step_hyp_59964 : aeval (Sum.elim (fun j : {i // i ∉ T} => MatrixLinearNs1236.PolynomialRingsNs14.subst p (ρ j))
      fun o : Option T => o.elim (MatrixLinearNs1236.PolynomialRingsNs14.subst p h) fun t =>
          X (t : ι)) (MatrixLinearNs1236.PolynomialRingsNs14.subst p (mvpolyPolyAbsDef_2 y)) = 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_708, MatrixLinearNs1236.PolynomialRingsNs14.AbelianHeightsNs124.sum_prod_eq_lem_84, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [prod_eq_of_mvpoly_poly_lem_4]
  obtain ⟨β, h_ne_zero_hyp_280, h_step_hyp_12052⟩ := coeff_exists_of_mvpoly_poly_lem_24 T
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst p (ρ i)) x _ hx _ h_prod_ne_zero_hyp_6 h_step_hyp_59964
  refine ⟨mvpolyPolyMvpolyDef_26 (mvpolyPolyAbsDef_2 y) β, ?_, ?_, ?_⟩
  · have log_height_finrank_log_le_lem_8 := matrix_linear_le_lem_2 hS hcard hD
    have hb := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.coeff_prop_of_mvpoly_poly_lem_66
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_1060 y hyb) IsMvpolyPolyEqPred34) β
    refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, matrix_eq_zero_lem_168] at log_height_finrank_log_le_lem_8 ⊢
    exact log_height_finrank_log_le_lem_8
  · rw [coeff_eq_of_mvpoly_poly_lem_28]
    exact h_ne_zero_hyp_280
  · have matrix_linear_exists_lem_288 :
      (fun o : Option T => o.elim (aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (MatrixLinearNs1236.PolynomialRingsNs14.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [coeff_eq_of_mvpoly_poly_lem_28, matrix_linear_exists_lem_288]
    exact h_step_hyp_12052

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
