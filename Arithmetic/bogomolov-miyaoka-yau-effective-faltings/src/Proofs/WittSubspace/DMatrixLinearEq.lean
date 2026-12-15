import Proofs.WittSubspace.DWittSubspace716

noncomputable section
namespace Arithmetic2.D
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem matrix_linear_eq_lem_7436 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem mvpoly_poly_weighted_homog_prop_lem_2 {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (complexAnalyticDef_128 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : complexAnalyticDef_128 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [matrix_linear_eq_lem_7436, ← hq hu, hw]

theorem weighted_homog_prop_of_mvpoly_poly_lem_90 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) : (mvpolyPolyMvpolyDef_416 G).IsWeightedHomogeneous (complexAnalyticDef_128 a) (a * N) := by
  rw [mvpolyPolyMvpolyDef_416, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvpoly_poly_weighted_homog_prop_lem_2 a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (complexAnalyticDef_128 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • complexAnalyticDef_128 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem mvpoly_poly_eq_lem_2126 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyPolyMvpolyDef_416]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem mvpoly_poly_eq_lem_342 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename wittSubspaceDef_716 (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyMvpolyDef_60 G := by
  simp only [mvpolyPolyMvpolyDef_416, mvpolyPolyMvpolyDef_60]
  change (MvPolynomial.rename wittSubspaceDef_716).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : wittSubspaceDef_716 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [wittSubspaceDef_716]

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_eq_lem_178 (j : Fin 3) :
    WittVector.map (wittMvpolyPolyDef_58 K).toRingHom (wittMvpolyPolyDef_84 p K j) = threeSiteGhzOrWittVar p wittPrimeDef_4 K (wittSubspaceDef_716 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [wittMvpolyPolyDef_84, threeSiteGhzOrWittVar, wittMvpolyPolyDef_58, mvpolyPolySuppDef_10]; exact MvPolynomial.rename_X _ _
  | 1 => simp [wittMvpolyPolyDef_84, threeSiteGhzOrWittVar, wittMvpolyPolyDef_58, mvpolyPolySuppDef_10]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [wittMvpolyPolyDef_84, threeSiteGhzOrWittVar]

theorem witt_mvpoly_poly_eq_lem_4 :
    (WittVector.map (wittMvpolyPolyDef_58 K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* CoreArithmeticNs626 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* CoreArithmeticNs16 K wittPrimeDef_4) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, wittMvpolyPolyDef_58]

theorem coeff_eq_of_witt_mvpoly_lem_34 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    wittMvpolyPolyDef_58 K (wittMvpolyDef_14 p K G i) = (wittWittMvpolyDef_8 p K G m0 0).coeff i := by
  have h : wittMvpolyPolyDef_58 K (wittMvpolyDef_14 p K G i) = (WittVector.map (wittMvpolyPolyDef_58 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (wittMvpolyPolyDef_58 K).toRingHom ∘ wittMvpolyPolyDef_84 p K = threeSiteGhzOrWittVar p wittPrimeDef_4 K ∘ wittSubspaceDef_716 :=
    funext fun j => witt_eq_lem_178 j
  rw [h, MvPolynomial.eval₂_comp_left, witt_mvpoly_poly_eq_lem_4, hu, wittWittMvpolyDef_8, ← MvPolynomial.eval₂_rename,
    mvpoly_poly_eq_lem_342]
  rfl

theorem mvpoly_poly_eq_of_witt_lem_12 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (wittWittMvpolyDef_8 p K G m0 1).coeff 0 = MvPolynomial.C (wittPrimeDef_28 m0) -
      (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) := by
  have hc : ∀ x : WittVector p (CoreArithmeticNs16 K wittPrimeDef_4), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : rho G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittWittMvpolyDef_8, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_of_witt_lem_14 (ζ : Fin 5 → WittVector p K) (P : CoreArithmeticNs626 K) :
    ev K wittPrimeDef_4 ζ (wittMvpolyPolyDef_58 K P) = MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) P := by
  rw [ev, wittMvpolyPolyDef_58, MvPolynomial.aeval_rename]
  rfl

theorem witt_mvpoly_poly_eq_lem_26 {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem mvpoly_poly_eq_zero_of_witt_lem_6 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (rho G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyDef_14 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* CoreArithmeticNs626 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyDef_14 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ)) (wittMvpolyPolyDef_84 p K j)) (mvpolyPolyMvpolyDef_416 G)).coeff i := by
    rw [wittMvpolyDef_14, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ wittSubspaceDef_716) (mvpolyPolyMvpolyDef_416 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvpoly_poly_eq_lem_342]
    exact hζ
  have matrix_linear_eq_lem_9940 := witt_mvpoly_poly_eq_lem_26 2 (mvpolyPolyMvpolyDef_416 G)
    (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ)) (wittMvpolyPolyDef_84 p K j)) (ζ ∘ wittSubspaceDef_716) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [wittMvpolyPolyDef_84, wittMvpolyPolyDef_18]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, matrix_linear_eq_lem_9940, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end primeDef_188

theorem witt_subspace_eq_lem_3080 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (wittSubspaceDef_716 v.1) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) = (mvpolyPolyDef_388 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, complexAnalyticDef_128, mvpolyPolyDef_388, wittSubspaceDef_716, mvpolyPolySuppDef_10, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160] <;>
    field_simp

theorem witt_subspace_le_lem_602 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (wittSubspaceDef_716 v.1) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) ≤
      (mvpolyPolyDef_388 a p v : ℝ) / p := by
  rw [← witt_subspace_eq_lem_3080 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, wittSubspaceDef_716, ha']

theorem witt_subspace_mem_of_weighted_homog_prime_lem_2 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (wittSubspaceDef_716 v.1) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) ≤ (mvpolyPolyDef_388 a p v : ℝ) / p)
    {e : ℕ} {P : CoreArithmeticNs626 K} (hP : P.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) e) :
    wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K ω ((e : ℝ) / p) := by
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.deg_ne_lem, matrix_linear_eq_lem_7436, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem mvpoly_poly_eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (MvPolynomial.X 0) = wittMvpolyPolyDef_58 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [IsPolynomialRingsExistsPred102, MvPolynomial.aeval_X, wittMvpolyPolyDef_58, MvPolynomial.rename_X]
  simp [threeSiteGhzOrWittVar]
  rfl

theorem witt_subspace_ne_zero_lem_38 : IsWittMvpolyPolyLtPred10 := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨weighted_homog_prop_of_mvpoly_poly_lem_90 hG, mvpoly_poly_eq_lem_2126 wittPrimeDef_28 G, fun i _ => coeff_eq_of_witt_mvpoly_lem_34 G m0 i,
    mvpoly_poly_eq_of_witt_lem_12 G m0, mvpoly_poly_eq_of_witt_lem_14 ζ, fun h i hi => mvpoly_poly_eq_zero_of_witt_lem_6 G m0 ζ h i hi,
    fun ha _ _ hP => ⟨witt_subspace_mem_of_weighted_homog_prime_lem_2 _ (fun v => (witt_subspace_eq_lem_3080 a p hp v).le) hP,
      witt_subspace_mem_of_weighted_homog_prime_lem_2 _ (witt_subspace_le_lem_602 a p hp ha) hP⟩, mvpoly_poly_eq_of_prime_lem_18⟩

end Arithmetic2.D
