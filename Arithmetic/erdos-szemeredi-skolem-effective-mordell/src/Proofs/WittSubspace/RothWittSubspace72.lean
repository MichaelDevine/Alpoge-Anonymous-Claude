module
public import Proofs.PolynomialRings.RothMvpolyPolyPrime
public import Proofs.WittSubspace.WittSubspaceStructureNs2StructurePolyWeightedHomog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def wittSubspaceDef_72 (n : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : Option (Fin 3) => n))

def wittDef_40 (n : ℕ) : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n)) :=
  threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (some 2) - threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) none

def wittSubspaceDef_502 (R d : ℕ) : PolynomialRingsStruct234 R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def IsCoeffLtPred8 : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem coeff_eq_lem_394 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (threeSiteGhzOrWittVar p dep K l).coeff j = X (⟨(l, j), h⟩ : ConvexMeasureNs106 dep) := by
  rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos h]
  rfl

theorem coeff_eq_zero_lem_276 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (threeSiteGhzOrWittVar p dep K l).coeff j = 0 := by
  simp [threeSiteGhzOrWittVar, h]

theorem mvpoly_poly_supp_mem_lem_18 {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [supp_iff_lem_32]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_mem_lem_56 {ι ι' : Type} {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} {K : Type} [Field K]
    (φ : CoreArithmeticNs16 K dep →ₐ[K] CoreArithmeticNs16 K h_step_hyp_6540) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : ConvexMeasureNs106 dep, φ (X v) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' (ω v.1.1 * val_iff_lem_160 p v)) (a : CombinatoricsGraphNs4 dep) (c : K) :
    φ (monomial a c) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' (deg_ne_lem p ω a) := by
  classical
  have hC : φ (C c) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, supp_iff_lem_32]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [deg_ne_lem]
    · exact absurd rfl hb
  have h1 : (1 : CoreArithmeticNs16 K h_step_hyp_6540) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' 0 := by
    simpa using supp_abs_exists_lem_4 (Submodule.zero_mem _ : (0 : CoreArithmeticNs16 K h_step_hyp_6540) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' 0) 0
  have key : ∀ s : Finset (ConvexMeasureNs106 dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      submoduleAbsDef_16 p h_step_hyp_6540 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s core_arithmetic_eq_lem_15176 ih
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_150 (by rw [map_pow]; exact supp_abs_exists_lem_4 (h v) _) ih
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * val_iff_lem_160 p v) := by
    simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, IsPolyCoeffNatDegLePred6, ← zero_add (∑ v ∈ a.support, _)]
  exact witt_subspace_mem_lem_150 hC (key _)

theorem witt_subspace_mem_lem_292 {ι ι' : Type} {dep : ι → ℕ} {h_step_hyp_6540 : ι' → ℕ} {K : Type} [Field K]
    (φ : CoreArithmeticNs16 K dep →ₐ[K] CoreArithmeticNs16 K h_step_hyp_6540) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : ConvexMeasureNs106 dep, φ (X v) ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' (ω v.1.1 * val_iff_lem_160 p v)) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleAbsDef_16 p dep K ω γ) : φ Q ∈ submoduleAbsDef_16 p h_step_hyp_6540 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← supp_iff_lem_32.1 hQ a ha]
  exact witt_subspace_mem_lem_56 p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_poly_eq_lem_764 {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem weighted_homog_prop_of_mvpoly_poly_lem_34 (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (wittSubspaceDef_502 R d) (mvpolyPolyAbsDef_42 F R (Sum.inl 0)) d := by
  simp only [mvpolyPolyAbsDef_42, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [wittSubspaceDef_502] using isWeightedHomogeneous_X ℤ (wittSubspaceDef_502 R d) (Sum.inl 2 : PolynomialRingsStruct234 R)
  · rw [mvpoly_poly_eq_lem_764]
    refine WittSubspaceStructureNs2.poly_weighted_homog_prop_of_mvpoly_lem hF fun i => ?_
    have hi : mvpolyPolyDef_292 R i ≠ Sum.inl 2 := by fin_cases i <;> simp [mvpolyPolyDef_292, Fin.ext_iff]
    simpa [wittSubspaceDef_502, hi] using isWeightedHomogeneous_X ℤ (wittSubspaceDef_502 R d) (mvpolyPolyDef_292 R i)

theorem witt_subspace_mem_of_mvpoly_poly_lem_18 (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : ConvexMeasureNs106 (fun _ : Option (Fin 3) => n)) :
    mvpolyPolyDef_790 p n R F (X v) ∈ submoduleAbsDef_16 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (wittSubspaceDef_502 R d l : ℝ))
      (polynomialRingsDef_650 d v.1.1 * val_iff_lem_160 p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := witt_subspace_eq_lem_3418 p (PolynomialRingsStruct234 R) (wittSubspaceDef_502 R d) n d j (mvpolyPolyAbsDef_42 F R (Sum.inl 0))
      (weighted_homog_prop_of_mvpoly_poly_lem_34 R d F hF) hj
    have e : polynomialRingsDef_650 d (none : Option (Fin 3)) * val_iff_lem_160 p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [polynomialRingsDef_650, val_iff_lem_160]
      simp
      ring
    have hx : mvpolyPolyDef_790 p n R F (X ⟨(none, j), hj⟩) = (mvpolyPolyDef_1302 p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : polynomialRingsDef_650 d (some i) * val_iff_lem_160 p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (wittSubspaceDef_502 R d (mvpolyPolyPrimeDef_30 R i) : ℝ) *
          val_iff_lem_160 p (dep := fun _ : PolynomialRingsStruct234 R => n) ⟨(mvpolyPolyPrimeDef_30 R i, j), hj⟩ := by
      have hw : polynomialRingsDef_650 d (some i) = (wittSubspaceDef_502 R d (mvpolyPolyPrimeDef_30 R i) : ℝ) := by
        fin_cases i <;> simp [polynomialRingsDef_650, wittSubspaceDef_502, mvpolyPolyPrimeDef_30, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : mvpolyPolyDef_790 p n R F (X ⟨(some i, j), hj⟩) =
        X (R := MatrixLinearNs370.AlgClosureLoc6 p) (σ := ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n)) ⟨(mvpolyPolyPrimeDef_30 R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact mvpoly_poly_supp_mem_lem_18 p (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (wittSubspaceDef_502 R d l : ℝ))
      (dep := fun _ : PolynomialRingsStruct234 R => n) ⟨(mvpolyPolyPrimeDef_30 R i, j), hj⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_226 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (mvpolyPolyDef_790 p n R F).comp (wittSubspaceDef_72 p n) = primeDef_244 p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem witt_eq_of_mvpoly_lem_2 {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_eq_lem_106 (n R : ℕ) (i : Fin 2) :
    WittVector.map (primeDef_244 p n R).toRingHom (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) i) =
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyDef_292 R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_eq_lem_394 p (wittPrimeDef_20 n) _ i h, coeff_eq_lem_394 p (fun _ : PolynomialRingsStruct234 R => n) _ (mvpolyPolyDef_292 R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := MatrixLinearNs370.AlgClosureLoc6 p) _ _
  · rw [coeff_eq_zero_lem_276 p (wittPrimeDef_20 n) _ i h,
      coeff_eq_zero_lem_276 p (fun _ : PolynomialRingsStruct234 R => n) _ (mvpolyPolyDef_292 R i) h, map_zero]

theorem witt_eq_of_mvpoly_poly_lem_6 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (mvpolyPolyDef_790 p n R F).toRingHom (threeSiteGhzOrWittVar p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (some 2)) =
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_eq_lem_394 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_eq_lem_394 p (fun _ : PolynomialRingsStruct234 R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [coeff_eq_zero_lem_276 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_eq_zero_lem_276 p (fun _ : PolynomialRingsStruct234 R => n) _ (Sum.inl 2) h, map_zero]

theorem coeff_eq_of_mvpoly_poly_lem_36 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    mvpolyPolyDef_790 p n R F ((wittDef_40 p n).coeff j) = primeDef_244 p n R ((wittIdealPrimeDef p n F).coeff j) := by
  set U := threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)
  have hg : WittVector.truncate n (WittVector.map (mvpolyPolyDef_790 p n R F).toRingHom
      (threeSiteGhzOrWittVar p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) none)) =
      WittVector.truncate n (mvpolyPolyDef_1302 p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      coeff_eq_lem_394 p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : mvpolyPolyDef_1302 p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (mvpolyPolyDef_292 R i)) F := by
    simp only [mvpolyPolyDef_1302, mvpolyPolyAbsDef_42, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have sumDef_264 : WittVector.map (primeDef_244 p n R).toRingHom (wittIdealPrimeDef p n F) = aeval (fun i => U (mvpolyPolyDef_292 R i)) F := by
    rw [wittIdealPrimeDef, witt_eq_of_mvpoly_lem_2]
    simp only [witt_eq_lem_106, U]
  calc mvpolyPolyDef_790 p n R F ((wittDef_40 p n).coeff j)
      = (WittVector.map (mvpolyPolyDef_790 p n R F).toRingHom (wittDef_40 p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (mvpolyPolyDef_790 p n R F).toRingHom (wittDef_40 p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - mvpolyPolyDef_1302 p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [wittDef_40, map_sub, map_sub, map_sub, hg, witt_eq_of_mvpoly_poly_lem_6]
    _ = (U (Sum.inl 2) - mvpolyPolyDef_1302 p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = primeDef_244 p n R ((wittIdealPrimeDef p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← sumDef_264, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_mem_lem_116 (n : ℕ) {j : ℕ} (hj : j < n) :
    (wittDef_40 p n).coeff j ∈
      submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous IsCoeffLtPred8 (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [IsCoeffLtPred8] using isWeightedHomogeneous_X ℤ IsCoeffLtPred8 (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous IsCoeffLtPred8 (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [IsCoeffLtPred8] using isWeightedHomogeneous_X ℤ IsCoeffLtPred8 (none : Option (Fin 3))
  have h := witt_subspace_eq_lem_3418 p (Option (Fin 3)) IsCoeffLtPred8 n 1 j _ (h1.sub h2) hj
  have e1 : aeval (threeSiteGhzOrWittVar p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = wittDef_40 p n := by
    simp [wittDef_40]
  have e2 : (fun l => (IsCoeffLtPred8 l : ℝ)) = polynomialRingsDef_300 := by
    funext l
    simp only [IsCoeffLtPred8, polynomialRingsDef_300]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem convex_measure_prop_lem_20 (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
    (hB : B ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t) :
    ∃ Q ∈ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 t,
      mvpolyPolyDef_790 p n R F Q = primeDef_244 p n R B := by
  have hnn : ∀ l, 0 ≤ polynomialRingsDef_300 l := fun l => by
    simp only [polynomialRingsDef_300]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ArtinGaloisNs2720, h_step_hyp_42156, rfl⟩ := hx
    refine ⟨ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittDef_40 p n) ArtinGaloisNs2720, ?_, ?_⟩
    · rw [ArtinGaloisNs2720.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := witt_subspace_mem_lem_56 p (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittDef_40 p n))
        (ω := 1) (ω' := polynomialRingsDef_300) (fun v => by
          have e : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittDef_40 p n) (X v) =
              (wittDef_40 p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [val_iff_lem_160] using coeff_mem_lem_116 p n v.2) a (ArtinGaloisNs2720.coeff a)
      rw [supp_iff_lem_72]
      intro b hb
      rw [supp_iff_lem_32.1 hm b hb]
      exact supp_iff_lem_72.1 h_step_hyp_42156 a ha
    · have hc : (mvpolyPolyDef_790 p n R F).comp (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittDef_40 p n)) =
          (primeDef_244 p n R).comp (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittIdealPrimeDef p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact coeff_eq_of_mvpoly_poly_lem_36 p n R F v.2
      exact AlgHom.congr_fun hc ArtinGaloisNs2720
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', h_step_hyp_38968⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, h_step_hyp_38968]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨wittSubspaceDef_72 p n c * Q, ?_, ?_⟩
    · have h0 : wittSubspaceDef_72 p n c ∈ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 0 :=
        supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 hnn b
      simpa using witt_subspace_mem_lem_158 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, witt_subspace_eq_of_mvpoly_poly_lem_226, hQx, smul_eq_mul, map_mul]

end

theorem witt_subspace_eq_lem_2856 : IsMvpolyPolyPrimeExistsPred74 := by
  intro p _ n d t R F A E hF hA h_le_hyp_8720
  classical
  obtain ⟨Q, h_step_hyp_45786, h_le_hyp_8790⟩ := convex_measure_prop_lem_20 p n R t F h_le_hyp_8720
  set IsMvpolyPolyIffPred26 := ∑ a ∈ Q.support.filter (fun a => deg_ne_lem p (polynomialRingsDef_650 d) a = E), monomial a (Q.coeff a) with h_eq_hyp_134
  set h_supp_sum_mem_hyp_2 := ∑ a ∈ Q.support.filter (fun a => ¬ deg_ne_lem p (polynomialRingsDef_650 d) a = E), monomial a (Q.coeff a) with h_eq_hyp_6570
  have hsplit : Q = IsMvpolyPolyIffPred26 + h_supp_sum_mem_hyp_2 := by
    rw [h_eq_hyp_134, h_eq_hyp_6570, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := witt_subspace_mem_of_mvpoly_poly_lem_18 p n R d F hF
  have hsupp : ∀ (a : CombinatoricsGraphNs4 (fun _ : Option (Fin 3) => n)) (c : MatrixLinearNs370.AlgClosureLoc6 p),
      ∀ b ∈ (monomial a c : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have h_mem_hyp_1982 : IsMvpolyPolyIffPred26 ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E := by
    rw [h_eq_hyp_134]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [supp_iff_lem_32]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have h_mem_hyp_700 : IsMvpolyPolyIffPred26 ∈ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 t := by
    rw [h_eq_hyp_134]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [supp_iff_lem_72]
    intro b hb
    rw [hsupp a _ b hb]
    exact supp_iff_lem_72.1 h_step_hyp_45786 a (Finset.mem_filter.1 ha).1
  refine ⟨IsMvpolyPolyIffPred26, Submodule.mem_inf.2 ⟨h_mem_hyp_1982, h_mem_hyp_700⟩, ?_⟩
  have val_fld_2980 : primeDef_244 p n R A ∈
      submoduleAbsDef_16 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (wittSubspaceDef_502 R d l : ℝ)) E := by
    refine witt_subspace_mem_lem_292 p (primeDef_244 p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (wittSubspaceDef_502 R d (mvpolyPolyDef_292 R i) : ℝ) = 1 := by
      fin_cases i <;> simp [wittSubspaceDef_502, mvpolyPolyDef_292, Fin.ext_iff]
    have hx : primeDef_244 p n R (X ⟨(i, j), hj⟩) =
        X (R := MatrixLinearNs370.AlgClosureLoc6 p) (σ := ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n)) ⟨(mvpolyPolyDef_292 R i, j), hj⟩ :=
      rename_X (R := MatrixLinearNs370.AlgClosureLoc6 p) _ _
    have key := mvpoly_poly_supp_mem_lem_18 p (K := MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (wittSubspaceDef_502 R d l : ℝ))
      (dep := fun _ : PolynomialRingsStruct234 R => n) ⟨(mvpolyPolyDef_292 R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (wittSubspaceDef_502 R d (mvpolyPolyDef_292 R i) : ℝ) * _
    rw [hw]
    rfl
  have h_mem_hyp_1434 : mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 ∈
      submoduleAbsDef_16 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (wittSubspaceDef_502 R d l : ℝ)) E :=
    witt_subspace_mem_lem_292 p (mvpolyPolyDef_790 p n R F) hgr h_mem_hyp_1982
  have h_mem_hyp_3074 : mvpolyPolyDef_790 p n R F h_supp_sum_mem_hyp_2 ∈ restrictSupport (MatrixLinearNs370.AlgClosureLoc6 p)
      {b | deg_ne_lem p (fun l => (wittSubspaceDef_502 R d l : ℝ)) b ≠ E} := by
    rw [h_eq_hyp_6570, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := witt_subspace_mem_lem_56 p (mvpolyPolyDef_790 p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, supp_iff_lem_32.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 + mvpolyPolyDef_790 p n R F h_supp_sum_mem_hyp_2 = primeDef_244 p n R A := by
    rw [← map_add, ← hsplit, h_le_hyp_8790]
  have IsConvexMeasureExistsPred82 : mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 - primeDef_244 p n R A = -mvpolyPolyDef_790 p n R F h_supp_sum_mem_hyp_2 := by
    rw [← hsum]
    ring
  have val_fld_588 := sub_mem h_mem_hyp_1434 val_fld_2980
  have hZ2 : mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 - primeDef_244 p n R A ∈ restrictSupport (MatrixLinearNs370.AlgClosureLoc6 p)
      {b | deg_ne_lem p (fun l => (wittSubspaceDef_502 R d l : ℝ)) b ≠ E} := by
    rw [IsConvexMeasureExistsPred82]
    exact neg_mem h_mem_hyp_3074
  have h_diff_hyp : mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 - primeDef_244 p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra coeff_ne_zero_of_val_lem
    have hb : b ∈ (mvpolyPolyDef_790 p n R F IsMvpolyPolyIffPred26 - primeDef_244 p n R A).support := mem_support_iff.2 coeff_ne_zero_of_val_lem
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (supp_iff_lem_32.1 val_fld_588 b hb)
  exact sub_eq_zero.1 h_diff_hyp

end Arithmetic2.Roth
