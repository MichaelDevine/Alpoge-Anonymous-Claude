module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.MatrixLinear.LogCotangentLinIndep88
public import Proofs.MatrixLinear.LogCotangentMatrixLinearLePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

private theorem schemes_curves_prop_lem_710 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem sum_eq_lem_1232 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_step_hyp_60558 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_step_hyp_60558 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_step_hyp_60558 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_step_hyp_60558 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_step_hyp_60558 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v core_arithmetic_eq_lem_15176 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at core_arithmetic_eq_lem_15176
    rw [LinearMap.mem_ker, hK]
    exact h v core_arithmetic_eq_lem_15176
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem schemes_curves_eq_lem_656 (D : Derivation S.E K K) (A B : S.G.CoreArithmeticNs62 K) :
    S.artinGaloisDef_1510 D (A - B) = S.artinGaloisDef_1510 D A - S.artinGaloisDef_1510 D B := by
  funext a
  simp [MatrixLinearNs708.artinGaloisDef_1510, map_sub]

private theorem schemes_curves_prop_of_sum_lem_2 {p : ℕ} {P : S.G.CoreArithmeticNs62 K} {δ : S.G.CoreArithmeticNs62 L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.artinGaloisDef_1510 D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.artinGaloisDef_1510 D δ b = 0) : S.CoreArithmeticNs3258 P δ := by
  intro h_step_hyp_60558 h_norm_lt_hyp_6 D
  obtain ⟨c, hcb⟩ := sum_eq_lem_1232 lam h_step_hyp_60558 fun v core_arithmetic_eq_lem_15176 => h_norm_lt_hyp_6 v ((hc v).1 core_arithmetic_eq_lem_15176)
  calc ∑ b, h_step_hyp_60558 b • S.artinGaloisDef_1510 D δ b = ∑ b, ∑ i, c i • (lam i b • S.artinGaloisDef_1510 D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.artinGaloisDef_1510 D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem schemes_curves_iff_lem_86 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.CoreArithmeticNs62 K₀) (δ : S.G.CoreArithmeticNs62 L) :
    S.CoreArithmeticNs3258 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.CoreArithmeticNs3258 P₀ δ := by
  simp only [MatrixLinearNs708.CoreArithmeticNs3258, S.matrix_linear_eq_lem_11296]

private theorem schemes_curves_eq_lem_2746 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.CoreArithmeticNs62 K₀) :
    S.artinGaloisDef_1462 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.artinGaloisDef_1462 P₀ := by
  rw [MatrixLinearNs708.artinGaloisDef_1462, MatrixLinearNs708.artinGaloisDef_1462, S.matrix_linear_eq_lem_944]

private theorem schemes_curves_prop_lem_292 {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises C p) :
    P.Specialises S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem schemes_curves_mem_lem_72 {P : S.G.CoreArithmeticNs62 K} (h : P.Specialises S.E (0 : S.G.CoreArithmeticNs62 L)) :
    (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 P := by
  have h0 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 (0 : S.G.CoreArithmeticNs62 L) := by
    have := S.matrix_linear_eq_lem_944 (Algebra.ofId S.E L) (0 : S.G.CoreArithmeticNs62 S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact PolynomialRingsNs1216.CoreArithmeticNs62.Specialises.trans h h0

private theorem sum_eq_lem_734 {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.CoreArithmeticNs62 K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.artinGaloisDef_1510 D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.artinGaloisDef_1510 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  have hfo : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, ho.2.2 j, map_zero]⟩
  have core_arithmetic_eq_lem_15176 : ∀ (D : Derivation S.E K K) b, S.artinGaloisDef_1510 D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous b _ hx ho]
    simp [PolynomialRingsNs1216.value_2]
  have hv' : ∀ b, S.artinGaloisDef_1510 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous b _ (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hx) hfo]
    simp only [PolynomialRingsNs1216.value_2, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [core_arithmetic_eq_lem_15176, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have h_step_hyp_27502 : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, h_step_hyp_27502, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem PolynomialRingsNs1844.schemes_curves_prop_of_sum_lem_14 (hsub : MatrixLinearNs1926) (matrix_linear_ne_zero_lem_686 : MatrixLinearNs1694) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.CoreArithmeticNs62 C} {η : Fin (S.r + 1) → C} (hη : S.ω.IsAbelianHeightsEqZeroPred8 o η) (hQ : Q.ConvexMeasureNs74 η)
    (hspec : PolynomialRingsNs808 C ξ η) :
    ∃ H : AddSubgroup (S.G.CoreArithmeticNs62 S.E),
      S.abelianHeightsDef_224 (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.artinGaloisDef_1462 P := by
  classical
  set h_eq_hyp_4344 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - h_eq_hyp_4344 with hδ
  haveI : IsAlgClosed C := schemes_curves_prop_lem_710 _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.core_arithmetic_exists_lem_110 P
  have hstab : S.artinGaloisDef_1462 P = S.artinGaloisDef_1462 P₀ := by rw [← hP₀]; exact S.schemes_curves_eq_lem_2746 _ _
  have h_step_hyp_15906 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.CoreArithmeticNs62 L), S.CoreArithmeticNs3258 P δ' ↔ S.CoreArithmeticNs3258 P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.schemes_curves_iff_lem_86 _ _ _
  have hPQ : P.Specialises C h_eq_hyp_4344 := by
    refine (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 Γ.convex_measure_prop_lem_1812 (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ hQ) Γ.mvpolyPolyCardDef_18.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have h_eq_hyp_7050 : P.Specialises C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with prop_fld_1140
  have h_step_hyp_8898 : S.CoreArithmeticNs3258 P δ' := by
    refine S.schemes_curves_prop_of_sum_lem_2 Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.sum_eq_lem_734 (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.sum_eq_lem_734 (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [prop_fld_1140, schemes_curves_eq_lem_656]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have val_fld_4130 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 δ' := by
    have := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i i' hi h_eq_hyp_7050 h_eq_hyp_7050
    rw [sub_self] at this
    exact S.schemes_curves_mem_lem_72 (S.schemes_curves_prop_lem_292 this)
  have h_step_hyp_56306 : δ'.Specialises S.E δ := S.schemes_curves_prop_lem_292 (S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous i i' hi h_eq_hyp_7050 hPQ)
  have h_step_hyp_32146 : S.abelianHeightsDef_224 δ' ⊆ S.artinGaloisDef_1462 P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((h_step_hyp_15906 δ').1 h_step_hyp_8898) c hc 0 val_fld_4130
    rwa [sub_zero, ← hstab] at this
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P) δ := by
    have := (S.matrix_linear_iff_lem_322 δ' δ).2 h_step_hyp_56306
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (h_step_hyp_32146 hp)
  have h_step_hyp_34504 : S.CoreArithmeticNs3258 P δ := (h_step_hyp_15906 δ).2 (matrix_linear_ne_zero_lem_686 S K₀ Ω P₀ δ hgen (hstab ▸ polynomial_rings_eq_lem_148))
  have h_mem_hyp_2022 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have h_step_hyp_2524 : Q.Specialises C h_eq_hyp_4344 := MatrixLinearNs1926.matrix_linear_prop_lem_1436 S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.polynomial_rings_prop_of_inj_lem_60 S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ h_step_hyp_2524
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = h_eq_hyp_4344 := rfl
    rw [e1, e2, sub_self] at this
    exact S.schemes_curves_mem_lem_72 (S.schemes_curves_prop_lem_292 this)
  have h_subset_hyp_148 : S.abelianHeightsDef_224 δ ⊆ S.artinGaloisDef_1462 P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((h_step_hyp_15906 δ).1 h_step_hyp_34504) c hc 0 h_mem_hyp_2022
    rwa [sub_zero, ← hstab] at this
  have h_step_hyp_20632 : S.CoreArithmeticNs3258 δ δ := by
    intro h_step_hyp_60558 h_norm_lt_hyp_6 D
    refine h_step_hyp_34504 h_step_hyp_60558 (fun v core_arithmetic_eq_lem_15176 => h_norm_lt_hyp_6 v ?_) D
    obtain ⟨D₀, h_eq_hyp_3386⟩ := core_arithmetic_eq_lem_15176
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [h_eq_hyp_3386]
      have := ((Γ.constant v).2 ⟨D₀, h_eq_hyp_3386⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have h_ne_zero_hyp_604 : S.artinGaloisDef_1510 D₀ h_eq_hyp_4344 = 0 := by
      funext a
      have := S.G.abelian_heights_eq_lem_336 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [MatrixLinearNs708.artinGaloisDef_1510, Pi.zero_apply]
      rw [this]
      have h_step_hyp_49946 := congrFun (MatrixLinearNs1694.matrix_linear_eq_zero_lem_1352 S Q) a
      simp only [MatrixLinearNs708.artinGaloisDef_1510, Pi.zero_apply] at h_step_hyp_49946
      rw [h_step_hyp_49946, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, schemes_curves_eq_lem_656, h_eq_hyp_3386, h_ne_zero_hyp_604, sub_zero]
  obtain ⟨K₁, δ₀, h_le_hyp_1642, hδ₀⟩ := S.core_arithmetic_exists_lem_110 δ
  have h_mem_hyp_2222 : ∀ c ∈ S.abelianHeightsDef_224 δ, c ∈ S.artinGaloisDef_1462 δ := fun c hc => by
    have hA : S.CoreArithmeticNs3258 δ₀ δ := (S.schemes_curves_iff_lem_86 K₁.val δ₀ δ).1 (by rw [hδ₀]; exact h_step_hyp_20632)
    have := hsub S K₁ Ω δ₀ δ h_le_hyp_1642 hA c hc 0 h_mem_hyp_2022
    rwa [sub_zero, ← S.schemes_curves_eq_lem_2746 K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.artinGaloisDef_1462 δ → c ∈ S.abelianHeightsDef_224 δ := fun c hc => by
    have := (S.artin_galois_iff_lem_514 δ c).1 hc 0 h_mem_hyp_2022
    rwa [zero_add] at this
  exact ⟨S.artinGaloisDef_1462 δ, Set.ext fun c => ⟨h_mem_hyp_2222 c, hmem c⟩, fun c hc => h_subset_hyp_148 (hmem c hc)⟩

end Corollaries.LogCotangent.MatrixLinearNs708
