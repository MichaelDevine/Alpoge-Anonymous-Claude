module
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceNs72

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

namespace MatrixLinearNs2460

variable {ι : Type}

def polyDef_94 (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def mvpolyPolyDef_1226 (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvpolyPolyDef_314 (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] CoreArithmeticNs16 K (fun _ : ι => 2) :=
  aeval fun l => X (polyDef_94 l)

def mvpolyPolyDef_474 (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* CoreArithmeticNs16 K (fun _ : ι => 2) :=
  eval₂Hom (mvpolyPolyDef_314 K).toRingHom fun l => X (mvpolyPolyDef_1226 l)

def IsMvpolyPolyPrimeLePred48 (K : Type) [CommRing K] (m : ι →₀ ℕ) : CoreArithmeticNs16 K (fun _ : ι => 2) :=
  m.prod fun l e => X (mvpolyPolyDef_1226 l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem tot_deg_le_of_mvpoly_poly_lem_326 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem witt_subspace_mem_lem_182 {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : CoreArithmeticNs16 K (fun _ : ι => 2)} (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_eq_of_mvpoly_poly_lem_360 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvpolyPolyDef_314 K f = rename polyDef_94 f := by
  have h : mvpolyPolyDef_314 K = (rename polyDef_94 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [mvpolyPolyDef_314]
  rw [h]

theorem inj_eq_lem_542 :
    Function.Injective (polyDef_94 : ι → ConvexMeasureNs106 (fun _ : ι => 2)) := fun l l' h => by
  simpa [polyDef_94] using congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => 2) => v.1.1) h

theorem tot_deg_mem_of_mvpoly_poly_lem_22 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvpolyPolyDef_314 K f ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [supp_iff_lem_50]
  intro a ha
  rw [witt_subspace_eq_of_mvpoly_poly_lem_360, support_rename_of_injective inj_eq_lem_542] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (Finsupp.mapDomain polyDef_94 b) = (b.degree : ℝ) / p := by
    simp only [deg_ne_lem, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [polyDef_94, val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [IsPolyCoeffNatDegLePred6]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem witt_subspace_mem_lem_346 (K : Type) [CommRing K] (l : ι) :
    (X (mvpolyPolyDef_1226 l) : CoreArithmeticNs16 K (fun _ : ι => 2)) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 1 := by
  rw [supp_iff_lem_50]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [deg_ne_lem, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [val_iff_lem_160, mvpolyPolyDef_1226, hp0]

theorem witt_subspace_mem_lem_580 (K : Type) [CommRing K] :
    (1 : CoreArithmeticNs16 K (fun _ : ι => 2)) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 0 := by
  rw [supp_iff_lem_50]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [deg_ne_lem]

theorem deg_mem_lem_6 (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    IsMvpolyPolyPrimeLePred48 K m ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (mvpolyPolyDef_1226 l) : CoreArithmeticNs16 K (fun _ : ι => 2)) ^ m l ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using witt_subspace_mem_lem_580 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := abs_mem_lem_232 (witt_subspace_mem_lem_346 p K l) (m l)
      rw [mul_one] at h
      exact witt_subspace_mem_lem_190 h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem supp_coeff_mem_of_mvpoly_poly_lem_136 (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    mvpolyPolyDef_474 K Q = ∑ m ∈ Q.support, mvpolyPolyDef_314 K (Q.coeff m) * IsMvpolyPolyPrimeLePred48 K m := by
  rw [mvpolyPolyDef_474, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι)

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_362 {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_438 (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    mvpolyPolyDef_314 K (map (Int.castRingHom K) G) = aeval (fun l => X (polyDef_94 l)) G := by
  rw [mvpolyPolyDef_314, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_eq_lem_426 (K : Type) [CommRing K] (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => 2) K l).coeff 0 = X (polyDef_94 l) := by
  simp [threeSiteGhzOrWittVar, polyDef_94]

omit [Fintype ι] in
theorem witt_subspace_eq_lem_1400 :
    V.primeDef_178 p = mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have deriv_coeff_nat_deg_le_lem_6 := witt_subspace_eq_of_mvpoly_poly_lem_362 p (R := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2))
    (fun l => X (polyDef_94 l)) V.Δ
  rw [witt_subspace_eq_of_mvpoly_poly_lem_438]
  refine Eq.trans ?_ deriv_coeff_nat_deg_le_lem_6.symm
  rw [WittSubspaceNs72.primeDef_178, IsPolynomialRingsExistsPred102, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [coeff_eq_lem_426, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem coeff_eq_lem_920 (i : V.dependent) :
    (V.primePrimeDef p i).coeff 0 =
      mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_438, WittSubspaceNs72.primePrimeDef, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def wittMvpolyPolyDef_46 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem witt_mvpoly_poly_ne_zero_lem_4 (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem witt_mvpoly_poly_eq_lem_40 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem mvpoly_poly_eq_lem_2076 :
    (p : MvPolynomial (Fin 2) ℤ) * wittMvpolyPolyDef_46 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_mvpoly_poly_eq_lem_40 p)
  simpa [wittMvpolyPolyDef_46] using h

theorem witt_mvpoly_poly_eq_lem_20 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittMvpolyPolyDef_46 p) := by
  apply mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_4 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (mvpoly_poly_eq_lem_2076 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [witt_mvpoly_poly_eq_lem_40]
  linear_combination -h1

theorem witt_mvpoly_poly_eq_lem_14 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mvpoly_poly_eq_lem_16 :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_4 p _) (witt_mvpoly_poly_eq_lem_14 p)

theorem coeff_eq_of_witt_prime_lem_2 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittMvpolyPolyDef_46 p) := by
  rw [WittVector.add_coeff, witt_mvpoly_poly_eq_lem_20]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem coeff_eq_lem_14 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mvpoly_poly_eq_lem_16]
  simp [WittVector.peval, Function.uncurry]

theorem tot_deg_eq_zero_lem : (wittMvpolyPolyDef_46 p).totalDegree ≤ p := by
  by_cases h0 : wittMvpolyPolyDef_46 p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := mvpoly_poly_eq_lem_2076 p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * wittMvpolyPolyDef_46 p).totalDegree = (wittMvpolyPolyDef_46 p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem tot_deg_le_of_mvpoly_poly_lem_126 {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (core_arithmetic_eq_lem_15176 : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (core_arithmetic_eq_lem_15176 s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_288 {R : Type} [CommRing R] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_204 (f : MvPolynomial ι ℤ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) f) =
      mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (polyDef_94 l) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, polyDef_94]
  have hf : ∀ y : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
      y ^ p = frobenius (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [IsPolynomialRingsExistsPred102, mvpolyPolyDef_314, witt_subspace_eq_of_mvpoly_poly_lem_288, witt_subspace_eq_of_mvpoly_poly_lem_288, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def WittSubspaceNs776 (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) G).coeff 0 =
      mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p), h.totalDegree ≤ p * D ∧
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) G).coeff 1 =
        ∑ j : ι, IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (pderiv j G)) *
          X (mvpolyPolyDef_1226 j) + mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) h

omit [DecidableEq ι] in
theorem WittSubspaceNs776.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : WittSubspaceNs776 p D G)
    (h : D ≤ D') : WittSubspaceNs776 p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem witt_mvpoly_poly_eq_lem_48 (c : ℤ) : WittSubspaceNs776 p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)))
        (c : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, mvpolyPolyDef_314, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, mvpolyPolyDef_314, aeval_C]
    simp

omit [DecidableEq ι] in
theorem witt_mvpoly_poly_eq_lem_30 (l : ι) : WittSubspaceNs776 p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, mvpolyPolyDef_314, polyDef_94]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, mvpolyPolyDef_1226]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_266 {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (v s)) q := by
  change (mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem WittSubspaceNs776.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : WittSubspaceNs776 p D G)
    (hH : WittSubspaceNs776 p D H) : WittSubspaceNs776 p D (G + H) := by
  obtain ⟨h_ne_zero_hyp_1506, h_eq_hyp_7670, h_le_hyp_976, h_mem_hyp_362, val_fld_2938⟩ := hG
  obtain ⟨h_ne_zero_hyp_280, h_step_hyp_52890, h_le_hyp_10562, h_ne_zero_hyp_4, h_le_hyp_1782⟩ := hH
  have core_arithmetic_eq_lem_15176 : (fun s => mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p)
      (![map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) G, map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) H] s)) =
      ![(aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) G).coeff 0,
        (aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact h_ne_zero_hyp_1506.symm
    · exact h_ne_zero_hyp_280.symm
  refine ⟨?_, ?_, h_le_hyp_976 + h_le_hyp_10562 + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) G, map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) H]
    (wittMvpolyPolyDef_46 p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, h_ne_zero_hyp_1506, h_ne_zero_hyp_280, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le h_eq_hyp_7670 h_step_hyp_52890)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le h_mem_hyp_362 h_ne_zero_hyp_4)) ?_)
    refine (tot_deg_le_of_mvpoly_poly_lem_126 _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (tot_deg_eq_zero_lem p))
    intro s; fin_cases s
    · exact h_eq_hyp_7670
    · exact h_step_hyp_52890
  · rw [map_add, coeff_eq_of_witt_prime_lem_2, val_fld_2938, h_le_hyp_1782, map_add, map_add, witt_subspace_eq_of_mvpoly_poly_lem_266, core_arithmetic_eq_lem_15176]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem WittSubspaceNs776.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : WittSubspaceNs776 p D G)
    (hH : WittSubspaceNs776 p E H) : WittSubspaceNs776 p (D + E) (G * H) := by
  obtain ⟨h_ne_zero_hyp_1506, h_eq_hyp_7670, h_le_hyp_976, h_mem_hyp_362, val_fld_2938⟩ := hG
  obtain ⟨h_ne_zero_hyp_280, h_step_hyp_52890, h_le_hyp_10562, h_ne_zero_hyp_4, h_le_hyp_1782⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) G ^ p * h_le_hyp_10562 +
    map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) H ^ p * h_le_hyp_976, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, h_ne_zero_hyp_1506, h_ne_zero_hyp_280, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h_eq_hyp_7670 h_step_hyp_52890)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) G) p).trans
        (Nat.mul_le_mul_left p h_eq_hyp_7670)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) H) p).trans
        (Nat.mul_le_mul_left p h_step_hyp_52890)
      nlinarith
  · rw [map_mul, coeff_eq_lem_14, h_ne_zero_hyp_1506, h_ne_zero_hyp_280, val_fld_2938, h_le_hyp_1782, ← witt_subspace_eq_of_mvpoly_poly_lem_204,
      ← witt_subspace_eq_of_mvpoly_poly_lem_204]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, witt_subspace_eq_of_mvpoly_poly_lem_204]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem mvpoly_poly_prop_lem_54 (l : ι) (e : ℕ) :
    WittSubspaceNs776 p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact witt_mvpoly_poly_eq_lem_48 p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (witt_mvpoly_poly_eq_lem_30 p l)

omit [DecidableEq ι] in
theorem deg_prop_lem (m : ι →₀ ℕ) (c : ℤ) :
    WittSubspaceNs776 p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset ι, WittSubspaceNs776 p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact witt_mvpoly_poly_eq_lem_48 p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (mvpoly_poly_prop_lem_54 p a (m a)).mul p ih
  have := (witt_mvpoly_poly_eq_lem_48 p c).mul p (mvpoly_poly_tot_deg_le_lem_206 m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem tot_deg_prop_of_mvpoly_poly_lem_16 (G : MvPolynomial ι ℤ) :
    WittSubspaceNs776 p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (witt_mvpoly_poly_eq_lem_48 (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (WittSubspaceNs776 p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (deg_prop_lem p m _).mono p (le_totalDegree hm)

theorem mvpoly_poly_deriv_le_lem_22 (i : V.dependent) :
    ∃ h : MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.primePrimeDef p i).coeff 1 = ∑ j, IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (mvpolyPolyDef_1226 j) +
        mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) h := by
  obtain ⟨-, -, h, hh, he⟩ := tot_deg_prop_of_mvpoly_poly_lem_16 p (V.eqn i)
  exact ⟨h, hh, he⟩

end MatrixLinearNs2460

end Arithmetic2.AbelianHeights
