import Proofs.WittSubspace.CurvesWittSubspace290

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem matrix_linear_eq_lem_7436 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem mvpoly_poly_weighted_homog_prop_lem_20 {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (wittSubspaceDef_870 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : wittSubspaceDef_870 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [matrix_linear_eq_lem_7436, ← hq hu, hw]

theorem weighted_homog_prop_of_mvpoly_poly_lem_6 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : MvpolyPolyStruct242 a N G) : (mvpolyPolyMvpolyDef_146 G).IsWeightedHomogeneous (wittSubspaceDef_870 a)
      (a * N) := by
  rw [mvpolyPolyMvpolyDef_146, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvpoly_poly_weighted_homog_prop_lem_20 a _ (hG.prop_fld_1454 i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (wittSubspaceDef_870 a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem mvpoly_poly_eq_lem_452 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_146 G) = mvpolyPolyMvpolyDef_146 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyPolyMvpolyDef_146, mvpolyPolyMvpolyDef_146, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem mvpoly_poly_eq_lem_1772 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename wittSubspaceDef_290 (mvpolyPolyMvpolyDef_146 G) = mvpolyPolyMvpolyDef_114 G := by
  change (MvPolynomial.rename wittSubspaceDef_290).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : wittSubspaceDef_290 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [wittSubspaceDef_290]

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_mvpoly_poly_eq_lem_44 :
    (WittVector.map (wittMvpolyPolyDef_16 K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* wittMvpolyDef_18 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* CoreArithmeticNs16 K wittPrimeDef_14) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, wittMvpolyPolyDef_16]

private theorem witt_mvpoly_poly_eq_lem_26 {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem witt_eq_lem_208 (j : Fin 3) :
    WittVector.map (wittMvpolyPolyDef_16 K).toRingHom (wittMvpolyPolyDef_50 p K j) = threeSiteGhzOrWittVar p wittPrimeDef_14 K
      (wittSubspaceDef_290 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [wittMvpolyPolyDef_50, threeSiteGhzOrWittVar, wittMvpolyPolyDef_16, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [wittMvpolyPolyDef_50, threeSiteGhzOrWittVar, wittMvpolyPolyDef_16, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [wittMvpolyPolyDef_50, threeSiteGhzOrWittVar]

theorem coeff_eq_of_witt_mvpoly_lem_28 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    wittMvpolyPolyDef_16 K (wittMvpolyDef_42 p K G i) = (wittWittMvpolyDef_2 p K G m0 0).coeff i := by
  have hu : WittVector.map (wittMvpolyPolyDef_16 K).toRingHom ∘ wittMvpolyPolyDef_50 p K =
      threeSiteGhzOrWittVar p wittPrimeDef_14 K ∘ wittSubspaceDef_290 :=
    funext witt_eq_lem_208
  have h : wittMvpolyPolyDef_16 K (wittMvpolyDef_42 p K G i) = (WittVector.map (wittMvpolyPolyDef_16 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K)
        (mvpolyPolyMvpolyDef_146 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, witt_mvpoly_poly_eq_lem_44, hu, wittWittMvpolyDef_2,
    ← MvPolynomial.eval₂_rename, mvpoly_poly_eq_lem_1772]
  rfl

theorem mvpoly_poly_eq_of_witt_lem_6 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (wittWittMvpolyDef_2 p K G m0 1).coeff 0 = MvPolynomial.C (wittPrimeDef_8 m0) -
      (MvPolynomial.X (wittSubspaceDef_144 3 0) * MvPolynomial.X (wittSubspaceDef_144 0 0) + MvPolynomial.X
        (wittSubspaceDef_144 4 0) * MvPolynomial.X (wittSubspaceDef_144 2 0)) := by
  have hc : ∀ x : WittVector p (CoreArithmeticNs16 K wittPrimeDef_14), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : mvpolyPolyMvpolyDef_274 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittWittMvpolyDef_2, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_of_witt_lem_4 (ζ : Fin 5 → WittVector p K) (P : wittMvpolyDef_18 K) :
    ev K wittPrimeDef_14 ζ (wittMvpolyPolyDef_16 K P) = MvPolynomial.eval (wittMvpolyPolyDef_38 ζ) P := by
  rw [ev, wittMvpolyPolyDef_16, MvPolynomial.aeval_rename]
  rfl

theorem mvpoly_poly_eq_zero_of_witt_lem (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (mvpolyPolyMvpolyDef_274 G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (wittMvpolyPolyDef_38 ζ) (wittMvpolyDef_42 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_38 ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* wittMvpolyDef_18 K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittMvpolyPolyDef_38 ζ) (wittMvpolyDef_42 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_38 ζ)) (wittMvpolyPolyDef_50 p K j))
      (mvpolyPolyMvpolyDef_146 G)).coeff i := by
    rw [wittMvpolyDef_42, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ wittSubspaceDef_290) (mvpolyPolyMvpolyDef_146 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvpoly_poly_eq_lem_1772]
    exact hζ
  have matrix_linear_eq_lem_9940 := witt_mvpoly_poly_eq_lem_26 2 (mvpolyPolyMvpolyDef_146 G)
    (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_38 ζ)) (wittMvpolyPolyDef_50 p K j))
    (ζ ∘ wittSubspaceDef_290) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [wittMvpolyPolyDef_50, wittMvpolyPolyDef_38]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, matrix_linear_eq_lem_9940, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end primeDef_188

private theorem witt_subspace_eq_lem_1354 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    polynomialRingsDef_428 a (wittSubspaceDef_290 v.1) * val_iff_lem_160 p (wittSubspaceDef_144 (wittSubspaceDef_290 v.1) v.2) =
      (mvpolyPolyDef_1180 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [polynomialRingsDef_428, wittSubspaceDef_870, mvpolyPolyDef_1180, wittSubspaceDef_290, wittSubspaceDef_144, val_iff_lem_160] <;>
    field_simp

private theorem witt_subspace_le_lem_536 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (wittSubspaceDef_290 v.1) * val_iff_lem_160 p (wittSubspaceDef_144 (wittSubspaceDef_290 v.1) v.2) ≤
      (mvpolyPolyDef_1180 a p v : ℝ) / p := by
  rw [← witt_subspace_eq_lem_1354 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold val_iff_lem_160; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [polynomialRingsDef_428, wittSubspaceDef_290, ha']

theorem witt_subspace_mem_of_weighted_homog_prime_lem {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (wittSubspaceDef_290 v.1) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.val_iff_lem_160 p (wittSubspaceDef_144
        (wittSubspaceDef_290 v.1) v.2) ≤ (mvpolyPolyDef_1180 a p v : ℝ) / p)
    {e : ℕ} {P : wittMvpolyDef_18 K} (hP : P.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) e) :
    wittMvpolyPolyDef_16 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K ω ((e : ℝ) / p) := by
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, deg_ne_lem, matrix_linear_eq_lem_7436, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem witt_subspace_mem_of_weighted_homog_prime_lem_4 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : wittMvpolyDef_18 K} (hP : P.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) e) :
    wittMvpolyPolyDef_16 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K (polynomialRingsDef_428 a) ((e : ℝ) / p) ∧
      wittMvpolyPolyDef_16 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨witt_subspace_mem_of_weighted_homog_prime_lem _ (fun v => (witt_subspace_eq_lem_1354 a p hp v).le) hP,
    witt_subspace_mem_of_weighted_homog_prime_lem _ (witt_subspace_le_lem_536 a p hp ha) hP⟩

theorem mvpoly_poly_eq_of_prime_lem_18 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (MvPolynomial.X 0) = wittMvpolyPolyDef_16 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [IsPolynomialRingsExistsPred102, MvPolynomial.aeval_X, wittMvpolyPolyDef_16, MvPolynomial.rename_X]
  simp [threeSiteGhzOrWittVar]
  rfl

end ExplicitBounds.Curves

