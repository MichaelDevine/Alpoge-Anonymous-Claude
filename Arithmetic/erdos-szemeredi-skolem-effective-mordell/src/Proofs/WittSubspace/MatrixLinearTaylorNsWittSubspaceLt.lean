module
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceNs72
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearTaylorNs

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section ConvexMeasureNs280

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def IsWittSubspaceLtPred (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def IsMvpolyPolyWeightedHomogEqPred2 (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvpolyPolyDef_1260 : MvPolynomial ι ℤ →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (IsWittSubspaceLtPred l)

def wittSubspaceDef_932 (l : ι) :
    Derivation (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
      (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :=
  pderiv (IsWittSubspaceLtPred l) - (X (IsWittSubspaceLtPred l) ^ (p - 1) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) •
    pderiv (IsMvpolyPolyWeightedHomogEqPred2 l)

theorem coeff_eq_lem_920 (V : WittSubspaceNs72 ι) (i : V.dependent) :
    (V.primePrimeDef p i).coeff 0 = mvpolyPolyDef_1260 p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))).comp
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p))).toRingHom = mvpolyPolyDef_1260 p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvpolyPolyDef_1260, IsWittSubspaceLtPred, threeSiteGhzOrWittVar]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem witt_subspace_iff_lem_16 {l m : ι} : IsWittSubspaceLtPred m = IsWittSubspaceLtPred l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.1) h
    simpa [IsWittSubspaceLtPred] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem witt_subspace_iff_lem_12 {l m : ι} : IsMvpolyPolyWeightedHomogEqPred2 m = IsMvpolyPolyWeightedHomogEqPred2 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.1) h
    simpa [IsMvpolyPolyWeightedHomogEqPred2] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem witt_subspace_ne_lem_26 (l m : ι) : IsMvpolyPolyWeightedHomogEqPred2 m ≠ IsWittSubspaceLtPred l := by
  intro h
  have := congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.2) h
  simp [IsWittSubspaceLtPred, IsMvpolyPolyWeightedHomogEqPred2] at this

def wittSubspaceDef_710 (l : ι) :
    Derivation ℤ (CoreArithmeticNs16 ℤ (fun _ : ι => 2)) (CoreArithmeticNs16 ℤ (fun _ : ι => 2)) :=
  pderiv (IsWittSubspaceLtPred l) - (X (IsWittSubspaceLtPred l) ^ (p - 1) : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) • pderiv (IsMvpolyPolyWeightedHomogEqPred2 l)

omit [DecidableEq ι] in
theorem witt_mvpoly_poly_eq_lem_8 (l : ι) :
    threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)))
        (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold threeSiteGhzOrWittVar
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem witt_mvpoly_poly_eq_lem_54 (V : WittSubspaceNs72 ι) (i : V.dependent) :
    V.primePrimeDef p i = WittVector.map (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)))
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold WittSubspaceNs72.primePrimeDef
  rw [witt_subspace_eq_of_mvpoly_poly_lem_132]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (witt_mvpoly_poly_eq_lem_8 p))

theorem witt_coeff_eq_lem_20 {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_252 (l m : ι) :
    wittSubspaceDef_710 p l (X (IsWittSubspaceLtPred m) ^ p + (p : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) * X (IsMvpolyPolyWeightedHomogEqPred2 m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [wittSubspaceDef_710, Derivation.leibniz_pow, pderiv_X, witt_subspace_ne_lem_26]
    ring
  · simp [wittSubspaceDef_710, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, witt_subspace_iff_lem_16, h,
      witt_subspace_ne_lem_26]
    intro hmn
    exact absurd (witt_subspace_iff_lem_12.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_66 (l : ι) (f : MvPolynomial ι ℤ) :
    wittSubspaceDef_710 p l (aeval (fun m => X (IsWittSubspaceLtPred m) ^ p +
      (p : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) * X (IsMvpolyPolyWeightedHomogEqPred2 m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, witt_subspace_eq_zero_lem_252]
    simp

omit [DecidableEq ι] in
theorem coeff_eq_of_mvpoly_poly_lem_88 (l : ι) (f : MvPolynomial ι ℤ) :
    wittSubspaceDef_710 p l ((aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        wittSubspaceDef_710 p l ((aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (IsWittSubspaceLtPred m) ^ p +
      (p : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) * X (IsMvpolyPolyWeightedHomogEqPred2 m)) f := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_132]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [witt_coeff_eq_lem_20]
    unfold threeSiteGhzOrWittVar
    rw [WittVector.coeff_mk]
    simp [IsWittSubspaceLtPred, IsMvpolyPolyWeightedHomogEqPred2]
  rw [witt_coeff_eq_lem_20] at hg
  have h0 := congrArg (wittSubspaceDef_710 p l) hg
  rw [witt_subspace_eq_zero_of_mvpoly_poly_lem_66, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * wittSubspaceDef_710 p l (w.coeff 0) +
      wittSubspaceDef_710 p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem mvpoly_poly_eq_lem_2220 (l : ι) (c : CoreArithmeticNs16 ℤ (fun _ : ι => 2)) :
    wittSubspaceDef_932 p l (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) c) =
      MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) (wittSubspaceDef_710 p l c) := by
  simp [wittSubspaceDef_932, wittSubspaceDef_710, pderiv_map]

theorem coeff_eq_lem_92 (V : WittSubspaceNs72 ι) (i : V.dependent) (l : ι) :
    wittSubspaceDef_932 p l ((V.primePrimeDef p i).coeff 1) =
      -((V.primePrimeDef p i).coeff 0 ^ (p - 1) * wittSubspaceDef_932 p l ((V.primePrimeDef p i).coeff 0)) := by
  rw [witt_mvpoly_poly_eq_lem_54, WittVector.map_coeff, WittVector.map_coeff, mvpoly_poly_eq_lem_2220, mvpoly_poly_eq_lem_2220,
    coeff_eq_of_mvpoly_poly_lem_88]
  simp

omit [DecidableEq ι] in
theorem inj_exists_lem_46 : Function.Injective (IsWittSubspaceLtPred (ι := ι)) := by
  intro a b h
  simpa [IsWittSubspaceLtPred] using congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_302 (f : MvPolynomial ι ℤ) :
    mvpolyPolyDef_1260 p f = rename IsWittSubspaceLtPred (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) f) := by
  have h : (mvpolyPolyDef_1260 p : MvPolynomial ι ℤ →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) =
      (rename IsWittSubspaceLtPred : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p]
        CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_1260]
    · intro i
      simp [mvpolyPolyDef_1260]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem deriv_eq_of_mvpoly_poly_lem_226 (l : ι) (f : MvPolynomial ι ℤ) :
    wittSubspaceDef_932 p l (mvpolyPolyDef_1260 p f) = mvpolyPolyDef_1260 p (pderiv l f) := by
  classical
  rw [witt_subspace_eq_of_mvpoly_poly_lem_302, witt_subspace_eq_of_mvpoly_poly_lem_302]
  simp only [wittSubspaceDef_932, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename inj_exists_lem_46, pderiv_map]
  have h : pderiv (IsMvpolyPolyWeightedHomogEqPred2 l)
      (rename IsWittSubspaceLtPred (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro core_arithmetic_eq_lem_15176
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ core_arithmetic_eq_lem_15176)
    have := congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.2) hm
    simp [IsWittSubspaceLtPred, IsMvpolyPolyWeightedHomogEqPred2] at this
  rw [h, mul_zero, sub_zero]

theorem witt_subspace_eq_lem_1400 (V : WittSubspaceNs72 ι) : V.primeDef_178 p = mvpolyPolyDef_1260 p V.Δ ^ p := by
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p))) =
      (frobenius (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) p).comp (mvpolyPolyDef_1260 p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvpolyPolyDef_1260, IsWittSubspaceLtPred, IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem witt_subspace_eq_lem_2702 (u : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) = X (IsWittSubspaceLtPred u) ^ p := by
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, IsWittSubspaceLtPred]

omit [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_406 (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) (mvpolyPolyDef_1260 p f) =
      (eval z f : MatrixLinearNs370.AlgClosureLoc6 p) := by
  have h : (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z)).toRingHom.comp
      (mvpolyPolyDef_1260 p) = (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, mvpolyPolyDef_1260, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem matrix_linear_eq_of_prime_lem_94 (l : ι) : val_iff_lem_160 p (IsWittSubspaceLtPred l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, IsWittSubspaceLtPred]
  field_simp
  ring

omit [DecidableEq ι] in
theorem witt_subspace_ne_zero_lem_108 (l : ι) : val_iff_lem_160 p (IsMvpolyPolyWeightedHomogEqPred2 l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, IsMvpolyPolyWeightedHomogEqPred2]
  field_simp

omit [DecidableEq ι] in
theorem tot_deg_mem_of_mvpoly_poly_lem_6 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    mvpolyPolyDef_1260 p f ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [witt_subspace_eq_of_mvpoly_poly_lem_302, supp_iff_lem_50]
  intro a ha
  rw [support_rename_of_injective inj_exists_lem_46] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have h_le_hyp_7034 := le_totalDegree (support_map_subset _ _ hm)
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (IsWittSubspaceLtPred l).1.1 * val_iff_lem_160 p (IsWittSubspaceLtPred l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [matrix_linear_eq_of_prime_lem_94, nsmul_eq_mul]
        have h1 : ω (IsWittSubspaceLtPred l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (IsWittSubspaceLtPred l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h_le_hyp_7034) hp.le

omit [DecidableEq ι] in
theorem witt_subspace_mem_lem_182 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ) :
    F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem witt_subspace_mem_lem_600 {ω : ι → ℝ} {γ : ℝ} (s : CombinatoricsGraphNs4 (fun _ : ι => 2))
    (c : MatrixLinearNs370.AlgClosureLoc6 p) (h : deg_ne_lem p ω s ≤ γ) :
    monomial s c ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem supp_coeff_le_lem_12 {ω : ι → ℝ} (v : ConvexMeasureNs106 (fun _ : ι => 2)) :
    (X v : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (ω v.1.1 * val_iff_lem_160 p v) :=
  witt_subspace_mem_lem_600 p _ _ (by simp [deg_ne_lem, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem deriv_mem_lem_46 {ω : ι → ℝ} (v : ConvexMeasureNs106 (fun _ : ι => 2))
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d) :
    pderiv v F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (d - ω v.1.1 * val_iff_lem_160 p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases artin_galois_eq_lem_4258 : s v = 0
  · simp [artin_galois_eq_lem_4258]
  · apply witt_subspace_mem_lem_600
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 artin_galois_eq_lem_4258
    have h2 := witt_subspace_le_lem_1044 (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : deg_ne_lem p ω (Finsupp.single v 1) = ω v.1.1 * val_iff_lem_160 p v := by
      simp [deg_ne_lem, Finsupp.weight_single]
    have h4 := supp_iff_lem_50.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem witt_subspace_mem_lem_222 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d) :
    wittSubspaceDef_932 p l F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [wittSubspaceDef_932, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine witt_subspace_mem_lem_182 p ?_ (deriv_mem_lem_46 p (IsWittSubspaceLtPred l) hF)
    have : 0 ≤ ω (IsWittSubspaceLtPred l).1.1 * val_iff_lem_160 p (IsWittSubspaceLtPred l) :=
      mul_nonneg (hω l) (witt_subspace_le_lem_354 (p := p) _).le
    linarith
  · have h := witt_subspace_mem_lem_190 (abs_mem_lem_232 (supp_coeff_le_lem_12 p (ω := ω) (IsWittSubspaceLtPred l)) (p - 1))
      (deriv_mem_lem_46 p (IsMvpolyPolyWeightedHomogEqPred2 l) hF)
    refine witt_subspace_mem_lem_182 p ?_ h
    rw [matrix_linear_eq_of_prime_lem_94, witt_subspace_ne_zero_lem_108, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (IsWittSubspaceLtPred l).1.1 = ω l := rfl
    have h_deriv_hyp_28 : ω (IsMvpolyPolyWeightedHomogEqPred2 l).1.1 = ω l := rfl
    rw [h0, h_deriv_hyp_28]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem witt_subspace_mem_lem_376 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (IsWittSubspaceLtPred u) ^ p) ^ a ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine witt_subspace_mem_lem_182 p ?_ (abs_mem_lem_232 (abs_mem_lem_232 (supp_coeff_le_lem_12 p (ω := ω) (IsWittSubspaceLtPred u)) p) a)
  rw [matrix_linear_eq_of_prime_lem_94]
  have h0 : ω (IsWittSubspaceLtPred u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end ConvexMeasureNs280

section MatrixLinearNs724

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : WittSubspaceNs72 ι)

def matrixDetDerivDef : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def mvpolyPolyDef_178 : MvPolynomial ι ℤ := Classical.choose V.matrix_det_dvd_fld

def mvpolyPolyDerivDef_22 (l i : V.dependent) : MvPolynomial ι ℤ :=
  mvpolyPolyDef_178 V * (matrixDetDerivDef V).adjugate l i

theorem deriv_sum_eq_lem_64 (i j : V.dependent) :
    ∑ l, mvpolyPolyDerivDef_22 V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.matrix_det_dvd_fld
  have hm : ∑ l, (matrixDetDerivDef V).adjugate l i * matrixDetDerivDef V j l =
      ((matrixDetDerivDef V) * (matrixDetDerivDef V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, mvpolyPolyDerivDef_22 V l i * pderiv (l : ι) (V.eqn j) =
      mvpolyPolyDef_178 V * ∑ l, (matrixDetDerivDef V).adjugate l i * matrixDetDerivDef V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mvpolyPolyDerivDef_22, matrixDetDerivDef, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def wittSubspaceDef_1016 [Fintype V.dependent] (i : V.dependent) :
    Derivation (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
      (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :=
  ∑ l, mvpolyPolyDef_1260 p (mvpolyPolyDerivDef_22 V l i) • wittSubspaceDef_932 p (l : ι)

theorem sum_mem_lem_2000 {s : Finset V.dependent}
    (f : V.dependent → Derivation (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
      (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))) (x : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem coeff_eq_lem_198 [Fintype V.dependent] (i j : V.dependent) :
    wittSubspaceDef_1016 p V i ((V.primePrimeDef p j).coeff 0) = if i = j then mvpolyPolyDef_1260 p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [wittSubspaceDef_1016, sum_mem_lem_2000, coeff_eq_lem_920]
  simp_rw [Derivation.smul_apply, deriv_eq_of_mvpoly_poly_lem_226, smul_eq_mul, ← map_mul, ← map_sum,
    deriv_sum_eq_lem_64, apply_ite (mvpolyPolyDef_1260 p), map_zero]

theorem coeff_eq_lem_610 [Fintype V.dependent] (i j : V.dependent) :
    wittSubspaceDef_1016 p V i ((V.primePrimeDef p j).coeff 1) =
      if i = j then -((V.primePrimeDef p j).coeff 0 ^ (p - 1) * mvpolyPolyDef_1260 p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := coeff_eq_lem_198 p V i j
  rw [wittSubspaceDef_1016, sum_mem_lem_2000] at h0 ⊢
  simp_rw [Derivation.smul_apply, coeff_eq_lem_92, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.primePrimeDef p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem witt_subspace_mem_of_tot_deg_lem_6 [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (mvpolyPolyDerivDef_22 V l i).totalDegree ≤ e) {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω d) :
    wittSubspaceDef_1016 p V i F ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [wittSubspaceDef_1016, sum_mem_lem_2000]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine witt_subspace_mem_lem_182 p ?_ (witt_subspace_mem_lem_190 (tot_deg_mem_of_mvpoly_poly_lem_6 p hω (mvpolyPolyDerivDef_22 V l i))
    (witt_subspace_mem_lem_222 p (fun l => (hω l).1) (l : ι) hF))
  have : ((mvpolyPolyDerivDef_22 V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end MatrixLinearNs724

end Arithmetic2.AbelianHeights.MatrixLinearTaylorNs
