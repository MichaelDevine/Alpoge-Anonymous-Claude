import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspaceWitt

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceDegreesNs8
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_mem_lem_32 {x y : ℝ} (h : x ≤ y) {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 x) :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem supp_coeff_sum_mem_lem_50 (r : K) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 :=
  supp_iff_lem_50.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [deg_ne_lem]

theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  simpa using supp_coeff_sum_mem_lem_50 (p := p) (dep := dep) (1 : K)

theorem supp_coeff_le_lem_12 (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_50.2 fun a ha => by
    have e : (X v : CoreArithmeticNs16 K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [deg_ne_lem, Finsupp.weight_apply]

theorem sum_prod_mem_lem_72 {κ : Type} (s : Finset κ) (x : κ → CoreArithmeticNs16 K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ IsSubmoduleAbsLePred p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ IsSubmoduleAbsLePred p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (x : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540)
    (hx : ∀ v, x v ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 (val_iff_lem_160 p v)) {β : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 β) :
    aeval x Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 (p := p) (dep := h_step_hyp_6540) (Q.coeff a))
    (sum_prod_mem_lem_72 a.support x (fun v => a v) (fun v => val_iff_lem_160 p v) fun v _ => hx v)
  refine witt_subspace_mem_lem_32 ?_ h1
  have h2 := supp_iff_lem_50.1 hQ a ha
  simpa [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum] using h2

theorem tot_deg_mem_of_mvpoly_poly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → CoreArithmeticNs16 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ IsSubmoduleAbsLePred p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ IsSubmoduleAbsLePred p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (CoreArithmeticNs16 K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := witt_subspace_mem_lem_190 (supp_coeff_sum_mem_lem_50 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (sum_prod_mem_lem_72 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine witt_subspace_mem_lem_32 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem coeff_mem_of_poly_lem_10 {c c' : ℝ} {f g : Polynomial (CoreArithmeticNs16 K dep)}
    (hf : ∀ k, f.coeff k ∈ IsSubmoduleAbsLePred p dep K 1 c) (hg : ∀ k, g.coeff k ∈ IsSubmoduleAbsLePred p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ IsSubmoduleAbsLePred p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => witt_subspace_mem_lem_190 (hf _) (hg _)

theorem card_coeff_mem_of_poly_lem {κ : Type} (s : Finset κ) (f : κ → Polynomial (CoreArithmeticNs16 K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ IsSubmoduleAbsLePred p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ IsSubmoduleAbsLePred p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact witt_subspace_mem_lem_580
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine witt_subspace_mem_lem_32 (le_of_eq (by push_cast; ring)) (coeff_mem_of_poly_lem_10 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem det_coeff_mem_of_poly_matrix_lem {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (CoreArithmeticNs16 K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ IsSubmoduleAbsLePred p dep K 1 c) : ∀ k, A.det.coeff k ∈ IsSubmoduleAbsLePred p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := card_coeff_mem_of_poly_lem Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem coeff_mem_of_matrix_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) (CoreArithmeticNs16 K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ IsSubmoduleAbsLePred p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ IsSubmoduleAbsLePred p dep K 1 (m * c) :=
  det_coeff_mem_of_poly_matrix_lem M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact witt_subspace_mem_lem_32 hc witt_subspace_mem_lem_580
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def polyDef_94 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(i, 0), hn⟩

def IsWittSubspaceLtPred60 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : ConvexMeasureNs106 fun _ : ι => n) : ConvexMeasureNs106 fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem witt_subspace_eq_lem_1442 {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    val_iff_lem_160 p (polyDef_94 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [val_iff_lem_160, polyDef_94]

theorem witt_subspace_eq_lem_3074 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : ConvexMeasureNs106 fun _ : ι => n) :
    val_iff_lem_160 p (IsWittSubspaceLtPred60 f u) = val_iff_lem_160 p u := by
  simp [val_iff_lem_160, IsWittSubspaceLtPred60]

theorem poly_eq_of_matrix_lem_2 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)

theorem coeff_eq_of_witt_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyDef_56 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (mvpolyPolyDef_56 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [mvpolyPolyDef_56, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem witt_subspace_eq_of_mvpoly_poly_lem_246 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDef_56
        (fun g => f (c g)) (fun i => f (x i)) P = f (mvpolyPolyDef_56 c x
        P) := by
  rw [mvpolyPolyDef_56, mvpolyPolyDef_56, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_458 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1012
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (mvpolyPolyDef_1012 c x Θ a) := by
  rw [mvpolyPolyDef_1012, mvpolyPolyDef_1012, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (witt_subspace_eq_of_mvpoly_poly_lem_246 f c x)

theorem witt_subspace_eq_of_mvpoly_poly_lem_222 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : IsMvpolyPolyPropPred66 I c) : IsMvpolyPolyPropPred66 I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_subspace_eq_lem_2578 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v) :
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [witt_subspace_eq_of_mvpoly_poly_lem_246]; exact h1.map f, by rw [witt_subspace_eq_of_mvpoly_poly_lem_458, h2, map_zero],
    fun g => by rw [witt_subspace_eq_of_mvpoly_poly_lem_246, witt_subspace_eq_of_mvpoly_poly_lem_458, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (AlgClosureLoc6 p))

def IsWittSubspaceLtPred : MvPolynomial (γ ⊕ Fin s) ℤ →+* CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (polyDef_94 hn
      i))

variable {p n hn c}

theorem witt_coeff_eq_of_mvpoly_poly_lem_2 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T (IsWittSubspaceLtPred p n hn c P) =
      (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T P).coeff 0 := by
  rw [coeff_eq_of_witt_mvpoly_lem_2]
  have h : (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T).toRingHom.comp (IsWittSubspaceLtPred p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [IsWittSubspaceLtPred, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact ideal_eq_lem_354 T _
  exact DFunLike.congr_fun h P

theorem witt_coeff_eq_lem_24 {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (IsWittSubspaceLtPred p n hn c)).map (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (mvpolyPolyDef_1012
          (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T).toRingHom.comp (IsWittSubspaceLtPred p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact witt_coeff_eq_of_mvpoly_poly_lem_2 T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, mvpolyPolyDef_1012, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (AlgClosureLoc6 p))

def polyDef_98 : Polynomial (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) :=
  (𝓜.W.map (IsWittSubspaceLtPred p n hn c)).map (algebraMap _ _)

theorem witt_mvpoly_poly_exists_lem_2 : (polyDef_98 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem witt_exists_of_mvpoly_poly_lem {I : Ideal (MvPolynomial γ ℤ)} (hM : IsMvpolyPolyPropPred122 𝓜 I) (hc :
    IsMvpolyPolyPropPred66
    I c) :
    ∃ (IsCoreArithmeticEqPred1610 : ArtinGaloisNs1088 p (Fin s) (AdjoinRoot (polyDef_98 𝓜 hn c)))
      (h_witt_hyp_24 : WittVector p (AdjoinRoot (polyDef_98 𝓜 hn c))) (val_iff_lem_340 : ArtinGaloisNs1088 p Φ (AdjoinRoot
               (polyDef_98 𝓜 hn c))),
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜
          (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) _) (c g)) IsCoreArithmeticEqPred1610 h_witt_hyp_24 val_iff_lem_340 ∧
      (∀ P, ev (AlgClosureLoc6 p) (fun _ : Fin s => n) IsCoreArithmeticEqPred1610 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) P)) ∧
      h_witt_hyp_24.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (polyDef_98 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (polyDef_98 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (polyDef_98 𝓜 hn c)
  set δ := IsWittSubspaceLtPred p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) A).injective p
  let ι : (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let IsCoreArithmeticEqPred1610 : ArtinGaloisNs1088 p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have h_step_hyp_98 : ∀ P, ev (AlgClosureLoc6 p) (fun _ : Fin s => n) IsCoreArithmeticEqPred1610 P =
      algebraMap _ A (algebraMap (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (AlgClosureLoc6 p) (fun _ : Fin s => n) IsCoreArithmeticEqPred1610 = (IsScalarTower.toAlgHom (AlgClosureLoc6 p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (AlgClosureLoc6 p) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [ideal_eq_lem_354]
      simp [IsCoreArithmeticEqPred1610, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) A) (c g)
  have hc' : IsMvpolyPolyPropPred66 I c' := witt_subspace_eq_of_mvpoly_poly_lem_222 (WittVector.map (algebraMap (AlgClosureLoc6 p) A)) hc
  have hc0 : IsMvpolyPolyPropPred66 I fun g => cc (c' g) := witt_subspace_eq_of_mvpoly_poly_lem_222 cc hc'
  set D := mvpolyPolyDef_56 c' IsCoreArithmeticEqPred1610 𝓜.dl with hD
  have h_step_hyp_36800 : IsUnit (cc D) := by
    have h := witt_coeff_eq_of_mvpoly_poly_lem_2 (hn := hn) (c := c) IsCoreArithmeticEqPred1610 𝓜.dl
    rw [h_step_hyp_98] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have h_ne_zero_hyp_2022 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have h_step_hyp_61292 : cc (mvpolyPolyDef_1012 c' IsCoreArithmeticEqPred1610 θ 𝓜.W) = 0 := by
    have h := witt_coeff_eq_lem_24 𝓜 (hn := hn) (c := c) IsCoreArithmeticEqPred1610 θ
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) IsCoreArithmeticEqPred1610).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext h_step_hyp_98
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← Polynomial.map_map, h_ne_zero_hyp_2022] at h
    rw [show cc (mvpolyPolyDef_1012 c' IsCoreArithmeticEqPred1610 θ 𝓜.W) = (mvpolyPolyDef_1012 c' IsCoreArithmeticEqPred1610 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (polyDef_98 𝓜 hn c)
  have hW' : IsUnit (cc (mvpolyPolyDef_1012 c' IsCoreArithmeticEqPred1610 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := h_step_hyp_36800
    have matrix_linear_exists_lem_288 := hM A (fun g => cc (c' g)) (fun i => cc (IsCoreArithmeticEqPred1610 i)) (cc θ)
      (fun f => mvpolyPolyDef_1012 (fun g => cc (c' g)) (fun i => cc (IsCoreArithmeticEqPred1610 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [witt_subspace_eq_of_mvpoly_poly_lem_246, ← hu]; exact u.isUnit) (by rw [witt_subspace_eq_of_mvpoly_poly_lem_458, h_step_hyp_61292])
      (fun f => by rw [witt_subspace_eq_of_mvpoly_poly_lem_246, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_458]
    exact matrix_linear_exists_lem_288.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (mvpolyPolyDef_56 c' IsCoreArithmeticEqPred1610)
  obtain ⟨h_witt_hyp_24, h_step_hyp_36694, h_step_hyp_43326⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact h_step_hyp_61292)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have h_step_hyp_59710 : IsUnit (D.coeff 0) := h_step_hyp_36800
  obtain ⟨u, hu⟩ := h_step_hyp_36800
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := WittSubspaceWeightsNs12.witt_eq_lem_212 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using h_step_hyp_59710)
  have h_step_hyp_13630 : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨IsCoreArithmeticEqPred1610, h_witt_hyp_24, fun f => y * mvpolyPolyDef_1012 c' IsCoreArithmeticEqPred1610 h_witt_hyp_24 (𝓜.el f),
    ⟨⟨⟨D, y, h_step_hyp_13630, by rw [mul_comm]; exact h_step_hyp_13630⟩, rfl⟩,
      (by rw [mvpolyPolyDef_1012, ← Polynomial.eval_map]; exact h_step_hyp_36694),
      fun f => by rw [← mul_assoc, h_step_hyp_13630, one_mul]⟩, h_step_hyp_98, ?_⟩
  rw [h_step_hyp_43326 0 one_pos, h_ne_zero_hyp_2022]

theorem witt_subspace_prop_of_inj_lem_4 (hδ : IsWittSubspaceLtPred p n hn c 𝓜.dl ≠ 0)
    (IsCoreArithmeticEqPred1610 : ArtinGaloisNs1088 p (Fin s) (AdjoinRoot (polyDef_98 𝓜 hn c)))
    (h_step_hyp_98 : ∀ P, ev (AlgClosureLoc6 p) (fun _ : Fin s => n) IsCoreArithmeticEqPred1610 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (polyDef_98 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (AlgClosureLoc6 p) Ω] (ψ : AdjoinRoot (polyDef_98 𝓜 hn c) →ₐ[AlgClosureLoc6 p]
        Ω),
      Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (IsCoreArithmeticEqPred1610
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (witt_mvpoly_poly_exists_lem_2 𝓜 hn c)
  have : Module.Free (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) (AdjoinRoot (polyDef_98 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) (AdjoinRoot (polyDef_98 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)))
  let CoreArithmeticNs3798 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (polyDef_98 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := CoreArithmeticNs3798) y
  rw [hN, map_zero] at hL
  have h_eq_hyp_2426 : ¬ IsUnit (algebraMap (AdjoinRoot (polyDef_98 𝓜 hn c)) CoreArithmeticNs3798 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (polyDef_98
      𝓜 hn c)) CoreArithmeticNs3798 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (CoreArithmeticNs3798 ⧸ m)
  let ψ : AdjoinRoot (polyDef_98 𝓜 hn c) →+* Ω := (algebraMap (CoreArithmeticNs3798 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (polyDef_98 𝓜 hn c)) CoreArithmeticNs3798))
  have h_step_hyp_46412 : ψ y = 0 := by
    change algebraMap (CoreArithmeticNs3798 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (polyDef_98 𝓜 hn
        c)) CoreArithmeticNs3798 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (AlgClosureLoc6 p) Ω := (ψ.comp (algebraMap (AlgClosureLoc6 p) (AdjoinRoot (polyDef_98 𝓜 hn
      c)))).toAlgebra
  let h_step_hyp_19380 : AdjoinRoot (polyDef_98 𝓜 hn c) →ₐ[AlgClosureLoc6 p] Ω := { ψ with commutes' := fun r => rfl }
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P, ev (AlgClosureLoc6 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (IsCoreArithmeticEqPred1610 i)) P =
      ψ (algebraMap _ (AdjoinRoot (polyDef_98 𝓜 hn c)) (algebraMap _ (Localization.Away
          (IsWittSubspaceLtPred p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← h_step_hyp_98]
    exact (witt_eq_lem_238 h_step_hyp_19380 IsCoreArithmeticEqPred1610 P).symm
  have hinj : Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) fun i => WittVector.map ψ (IsCoreArithmeticEqPred1610 i))
      := by
    have h1 : Function.Injective (algebraMap (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) (Localization.Away
        (IsWittSubspaceLtPred p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (CoreArithmeticNs3798 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L CoreArithmeticNs3798))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (polyDef_98 𝓜 hn c)) r) = ((algebraMap (CoreArithmeticNs3798 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L CoreArithmeticNs3798))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl))
          (AdjoinRoot (polyDef_98 𝓜 hn c)) CoreArithmeticNs3798,
        ← IsScalarTower.algebraMap_apply (Localization.Away (IsWittSubspaceLtPred p n hn c 𝓜.dl)) L CoreArithmeticNs3798]
    intro P P' h_eq_hyp_7050
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, h4, h4] at h_eq_hyp_7050
    exact h1 (h2 (h3 h_eq_hyp_7050))
  exact hy Ω h_step_hyp_19380 hinj h_step_hyp_46412

end Universal

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceDegreesNs8
