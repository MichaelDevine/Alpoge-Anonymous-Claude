module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.SchemesCurves.GeneratedCotangentSchemesCurvesEq
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinearExists

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B σ : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (g : A →+* B) (a : σ → A) (P : MvPolynomial σ ℤ) :
    g (aeval a P) = aeval (fun s => g (a s)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

private theorem deriv_sum_eq_of_mvpoly_poly_lem_18 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℤ A] [Fintype σ] (d : Derivation R A A) (a : σ → A) (P : MvPolynomial σ ℤ) :
    d (aeval a P) = ∑ l, d (a l) * aeval a (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p s hp =>
    have hpd : ∀ j, aeval a (pderiv j (p * X s)) =
        aeval a (pderiv j p) * a s + aeval a p * (if j = s then 1 else 0) := by
      intro j
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pderiv_X,
        aeval_X]
      by_cases h : j = s
      · subst h; simp; ring
      · simp [h]; ring
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, Finset.mul_sum]
    simp_rw [hpd, mul_add, Finset.sum_add_distrib]
    have hs : ∑ j, d (a j) * (aeval a p * if j = s then 1 else 0) = aeval a p * d (a s) := by
      simp [mul_ite, mul_comm]
    rw [hs, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem matrix_det_ne_zero_of_mvpoly_poly_lem_6 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) :
    (Matrix.of fun i l : {l // l ∉ T} =>
      aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l))
        (pderiv l.1 (ρ i.1))).det ≠ 0 := by
  let φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  let A : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun i l => aeval w (pderiv l.1 (ρ i.1))
  have hφ : φ A.det = (Matrix.of fun i l : {l // l ∉ T} =>
      aeval (fun l => φ (w l)) (pderiv l.1 (ρ i.1))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_142 _ w _
  have hc : MvPowerSeries.constantCoeff A.det =
      (Matrix.of fun i l : {l // l ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
    simp only [hw0]
  have h0 : MvPowerSeries.constantCoeff A.det ≠ 0 := by
    rw [hc]
    intro h
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvu : ∀ l : {l // l ∉ T}, v l = u l := fun l => by simp [v, l.2]
    have core_arithmetic_eq_lem_15176 := hx.2 v (fun l hl => by simp [v, hl]) fun i hi => by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
        Finset.sum_eq_zero fun l _ => by simp [v, l.2], zero_add]
      simp only [hvu]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hu ⟨i, hi⟩
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun core_arithmetic_eq_lem_15176 l)
  rw [← hφ]
  exact fun h => h0 (by rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h, map_zero])

private theorem artin_galois_mem_lem_322 {k E R : Type} [Field k] [Field E] [CommRing R] [Algebra k E]
    [Algebra R E] (d : Derivation R E E) (hk : ∀ c : k, d (algebraMap k E c) = 0) (S : Set E)
    (hS : ∀ s ∈ S, d s ∈ IntermediateField.adjoin k S) {y : E}
    (hy : y ∈ IntermediateField.adjoin k S) : d y ∈ IntermediateField.adjoin k S := by
  let K := IntermediateField.adjoin k S
  let L : IntermediateField k E :=
    { carrier := {y | y ∈ K ∧ d y ∈ K}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨one_mem K, by rw [d.map_one_eq_zero]; exact zero_mem K⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem K, by rw [map_zero]; exact zero_mem K⟩
      algebraMap_mem' := fun c => ⟨K.algebraMap_mem c, by rw [hk]; exact zero_mem K⟩
      inv_mem' := fun a ha => ⟨inv_mem ha.1, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem ha.1) 2)) ha.2⟩ }
  have hle : IntermediateField.adjoin k S ≤ L := IntermediateField.adjoin_le_iff.mpr fun s hs =>
    (show s ∈ K ∧ d s ∈ K from ⟨IntermediateField.subset_adjoin k S hs, hS s hs⟩)
  exact (show y ∈ K ∧ d y ∈ K from hle hy).2

private theorem artin_galois_eq_of_inj_lem_22 {L E R : Type} [Field L] [CharZero L] [CommRing E]
    [CommRing R] [Algebra R E] (incl : L →+* E) (hincl : Function.Injective incl)
    (D : Derivation R E E) (hD : ∀ y, ∃ z, D (incl y) = incl z) :
    ∃ δ : Derivation ℚ L L, ∀ y, incl (δ y) = D (incl y) := by
  choose g hg using hD
  let f : L →+ L :=
    { toFun := g
      map_zero' := hincl (by simp only [← hg, map_zero])
      map_add' := fun a b => hincl (by simp only [← hg, map_add]) }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => hincl ?_, fun y => (hg y).symm⟩
  change incl (g (a * b)) = incl (a * g b + b * g a)
  simp only [← hg, map_add, map_mul, D.leibniz, smul_eq_mul]

private theorem artin_galois_prop_of_mvpoly_poly_lem_432 {k L ι : Type} [Field k] [NumberField k] [Field L] [CharZero L]
    [Algebra k L] [Algebra ℤ L] [Fintype ι] [DecidableEq ι] {r : ℕ} (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (W : ι → L) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (hW : ∀ i ∉ T, aeval W (ρ i) = 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i l : {l // l ∉ T} => aeval W (pderiv l.1 (ρ i.1))).det ≠ 0)
    (hadj : IntermediateField.adjoin k (Set.range fun l => W (wittSubspaceDef_1026 l)) = ⊤)
    (δ : T → Derivation ℚ L L) (hδ : ∀ t s : T, δ t (W s) = if s = t then 1 else 0) :
    ∃ b : Basis (Fin (Fintype.card T)) L (Derivation ℚ L L),
      ∀ s, b s = δ ((Fintype.equivFin T).symm s) := by
  have det_exists_lem_30 : ∀ d : Derivation ℚ L L, (∀ s : T, d (W s) = 0) → d = 0 := by
    intro d hd
    have witt_subspace_eq_zero_lem_174 : (fun l : {l // l ∉ T} => d (W l)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      refine diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, coeff_ne_zero_of_val_lem, funext fun i => ?_⟩)
      have h1 := deriv_sum_eq_of_mvpoly_poly_lem_18 d W (ρ i.1)
      rw [hW i.1 i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h1
      simp only [hd, zero_mul, Finset.sum_const_zero, zero_add] at h1
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1.symm
    have core_arithmetic_eq_lem_7230 : ∀ l, d (W l) = 0 := fun l => by
      by_cases hl : l ∈ T
      · exact hd ⟨l, hl⟩
      · exact congrFun witt_subspace_eq_zero_lem_174 ⟨l, hl⟩
    exact matrix_linear_eq_zero_lem_780 _ hadj d fun l => core_arithmetic_eq_lem_7230 (wittSubspaceDef_1026 l)
  let ev : Derivation ℚ L L →ₗ[L] (T → L) :=
    { toFun := fun d s => d (W s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t : T, ev (δ t) = Pi.single t 1 := fun t => funext fun s => by
    rw [Pi.single_apply]
    exact hδ t s
  have hbij : Function.Bijective ev := by
    refine ⟨(injective_iff_map_eq_zero ev).mpr fun d h => det_exists_lem_30 d fun s => congrFun h s,
      fun g => ⟨∑ t, g t • δ t, ?_⟩⟩
    rw [map_sum]
    simp only [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12]
    funext s
    simp [Pi.single_apply, Finset.sum_apply]
  refine ⟨((Pi.basisFun L T).map (LinearEquiv.ofBijective ev hbij).symm).reindex
    (Fintype.equivFin T), fun s => ?_⟩
  rw [Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply, LinearEquiv.symm_apply_eq,
    LinearEquiv.ofBijective_apply, matrix_linear_eq_of_mvpoly_poly_lem_12]

theorem artin_galois_prop_of_mvpoly_poly_lem_352 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι F : Type} [Fintype ι]
    [Field F] [Algebra k F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (o : Fin (r + 1))
    (ho : w (wittSubspaceDef_1026 o) = 1)
    (hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (wittSubspaceDef_1026 l)))) :
    ∃ (Z : PolynomialRingsNs116 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T),
      Z.o = o ∧ (∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l))) ∧
      ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y) := by
  classical
  let φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  let W : ι → FractionRing (MvPowerSeries T F) := fun l => φ (w l)
  let MvpolyPolyStruct378 : IntermediateField k (FractionRing (MvPowerSeries T F)) :=
    IntermediateField.adjoin k (Set.range fun l => W (wittSubspaceDef_1026 l))
  have : CharZero MvpolyPolyStruct378 := charZero_of_injective_algebraMap (algebraMap k MvpolyPolyStruct378).injective
  let incl : MvpolyPolyStruct378 →+* FractionRing (MvPowerSeries T F) := MvpolyPolyStruct378.val
  let MatrixLinearNs360 : ι → MvpolyPolyStruct378 := fun l => ⟨W l, hgen l⟩
  have hcoe : ∀ P : MvPolynomial ι ℤ, incl (aeval MatrixLinearNs360 P) = aeval W P :=
    fun P => polynomial_rings_eq_of_mvpoly_poly_lem_142 incl MatrixLinearNs360 P
  have h_prod_ne_zero_hyp_6 : ∀ i ∉ T, aeval W (ρ i) = 0 := fun i hi => by
    rw [show aeval W (ρ i) = φ (aeval w (ρ i)) from (polynomial_rings_eq_of_mvpoly_poly_lem_142 φ w _).symm, hw i hi, map_zero]
  have h_step_hyp_27156 : ∀ i ∉ T, aeval MatrixLinearNs360 (ρ i) = 0 := fun i hi =>
    (map_eq_zero_iff incl incl.injective).mp ((hcoe _).trans (h_prod_ne_zero_hyp_6 i hi))
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (FractionRing (MvPowerSeries T F)) :=
    Matrix.of fun i l => aeval W (pderiv l.1 (ρ i.1))
  have matrix_eq_zero_lem_168 : ∀ z, J.mulVec z = 0 → z = 0 := fun z hz => by
    by_contra coeff_ne_zero_of_val_lem
    exact matrix_det_ne_zero_of_mvpoly_poly_lem_6 T ρ x hx w hw0
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, coeff_ne_zero_of_val_lem, hz⟩)
  let PolynomialRingsNs526 : Matrix {l // l ∉ T} {l // l ∉ T} MvpolyPolyStruct378 := Matrix.of fun i l => aeval MatrixLinearNs360 (pderiv l.1 (ρ i.1))
  have h_matrix_det_ne_zero_hyp_2 : PolynomialRingsNs526.det ≠ 0 := by
    intro h
    apply matrix_det_ne_zero_of_mvpoly_poly_lem_6 T ρ x hx w hw0
    have h' := congrArg incl h
    rw [RingHom.map_det, map_zero] at h'
    convert h' using 2
    ext i l
    exact (hcoe _).symm
  have : IsDomain (MvPowerSeries T F) := NoZeroDivisors.to_isDomain _
  have hpd : ∀ t : T, ∃ d : Derivation F (FractionRing (MvPowerSeries T F))
      (FractionRing (MvPowerSeries T F)), ∀ Y, d (φ Y) = φ (MvPowerSeries.pderiv t Y) :=
    fun t => schemes_curves_eq_lem_4030 _
  choose d hd using hpd
  have h_step_hyp_60940 : ∀ t s : T, d t (W s) = if s = t then 1 else 0 := fun t s => by
    change d t (φ (w s)) = _
    rw [hd, h_mem_hyp_3222 s, map_add, (MvPowerSeries.pderiv t).map_algebraMap, zero_add,
      MvPowerSeries.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hdk : ∀ t (c : k), d t (algebraMap k _ c) = 0 := fun t c => by
    rw [IsScalarTower.algebraMap_apply k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)), hd,
      IsScalarTower.algebraMap_apply k F (MvPowerSeries T F),
      (MvPowerSeries.pderiv t).map_algebraMap, map_zero]
  have hchain : ∀ (t : T) (i : {l // l ∉ T}),
      J.mulVec (fun l => d t (W l)) i = -aeval W (pderiv t.1 (ρ i.1)) := by
    intro t i
    have h1 := deriv_sum_eq_of_mvpoly_poly_lem_18 (d t) W (ρ i.1)
    rw [h_prod_ne_zero_hyp_6 i.1 i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h1
    have hT : ∑ s : T, d t (W s) * aeval W (pderiv s.1 (ρ i.1)) = aeval W (pderiv t.1 (ρ i.1)) := by
      simp [h_step_hyp_60940]
    have hN : J.mulVec (fun l => d t (W l)) i =
        ∑ l : {l // l ∉ T}, d t (W l) * aeval W (pderiv l.1 (ρ i.1)) :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hN, ← hT]
    convert eq_neg_of_add_eq_zero_right h1.symm using 3
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have h_tot_deg_le_hyp_12 : ∀ (t : T) (l : ι), d t (W l) ∈ MvpolyPolyStruct378 := by
    intro t l
    by_cases hl : l ∈ T
    · rw [show W l = W ((⟨l, hl⟩ : T) : ι) from rfl, h_step_hyp_60940]
      split_ifs
      · exact one_mem MvpolyPolyStruct378
      · exact zero_mem MvpolyPolyStruct378
    let u := (PolynomialRingsNs526⁻¹).mulVec fun i => -aeval MatrixLinearNs360 (pderiv t.1 (ρ i.1))
    have hu : PolynomialRingsNs526.mulVec u = fun i => -aeval MatrixLinearNs360 (pderiv t.1 (ρ i.1)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_matrix_det_ne_zero_hyp_2),
        Matrix.one_mulVec]
    have hR : ∀ i, J.mulVec (fun l => incl (u l)) i = -aeval W (pderiv t.1 (ρ i.1)) := fun i => by
      have h := congrArg incl (congrFun hu i)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_neg, PolynomialRingsNs526, Matrix.of_apply,
        hcoe] at h
      simpa [Matrix.mulVec, dotProduct, J] using h
    have heq := matrix_eq_zero_lem_168 ((fun l : {l // l ∉ T} => d t (W l)) - fun l => incl (u l)) (by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      funext i
      rw [hchain t i, hR i])
    rw [show d t (W l) = incl (u ⟨l, hl⟩) from sub_eq_zero.mp (congrFun heq ⟨l, hl⟩)]
    exact (u _).2
  have h_mem_hyp_2014 : ∀ t, ∀ y ∈ MvpolyPolyStruct378, d t y ∈ MvpolyPolyStruct378 := fun t y hy =>
    artin_galois_mem_lem_322 (d t) (hdk t) _ (by rintro _ ⟨l, rfl⟩; exact h_tot_deg_le_hyp_12 t (wittSubspaceDef_1026 l)) hy
  choose δ hδ using fun t =>
    artin_galois_eq_of_inj_lem_22 incl incl.injective (d t) fun y => ⟨⟨d t y, h_mem_hyp_2014 t y y.2⟩, rfl⟩
  have h_mem_hyp_3950 : ∀ t s : T, δ t (MatrixLinearNs360 s) = if s = t then 1 else 0 := fun t s => incl.injective (by
    rw [hδ]
    change d t (W s) = _
    rw [h_step_hyp_60940]
    split_ifs <;> simp)
  have hadj : IntermediateField.adjoin k (Set.range fun l => MatrixLinearNs360 (wittSubspaceDef_1026 l)) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have mvpoly_poly_coeff_eq_lem_106 := IntermediateField.adjoin_map (F := k) (S := Set.range fun l => MatrixLinearNs360 (wittSubspaceDef_1026 l)) MvpolyPolyStruct378.val
    rw [← Set.range_comp] at mvpoly_poly_coeff_eq_lem_106
    have hy : (y : FractionRing (MvPowerSeries T F)) ∈
        (IntermediateField.adjoin k (Set.range fun l => MatrixLinearNs360 (wittSubspaceDef_1026 l))).map MvpolyPolyStruct378.val := by
      rw [mvpoly_poly_coeff_eq_lem_106]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [show z = y from Subtype.ext hzy] at hz
  obtain ⟨b, hb⟩ := artin_galois_prop_of_mvpoly_poly_lem_432 T ρ MatrixLinearNs360 wittSubspaceDef_1026 h_step_hyp_27156 h_matrix_det_ne_zero_hyp_2 hadj δ h_mem_hyp_3950
  refine
    ⟨{ K := MvpolyPolyStruct378, ξ := fun l => MatrixLinearNs360 (wittSubspaceDef_1026 l), o := o, one := ?_, adjoin := hadj, n := Fintype.card T,
        D := b }, MvpolyPolyStruct378.val, (Fintype.equivFin T).symm, rfl, fun l => rfl, fun s y Y hY => ?_⟩
  · exact Subtype.ext (by change φ (w (wittSubspaceDef_1026 o)) = 1; rw [ho, map_one])
  · change incl (b s y) = _
    rw [hb, hδ]
    change d _ (y : FractionRing (MvPowerSeries T F)) = _
    rw [show (y : FractionRing (MvPowerSeries T F)) = φ Y from hY, hd]

end Corollaries.GeneratedCotangent
