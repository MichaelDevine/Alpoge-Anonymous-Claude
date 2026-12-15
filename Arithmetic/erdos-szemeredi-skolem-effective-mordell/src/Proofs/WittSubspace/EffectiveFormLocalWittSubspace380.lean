module
public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def wittSubspaceDef_380 (l : ι) : ConvexMeasureNs106 (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem witt_subspace_le_lem_300 (l : ι) : (wittSubspaceDef_380 l).1 = (l, 0) := rfl

private theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 γ ≤ IsSubmoduleAbsLePred p _ K 1 γ' := fun _ hQ =>
  (supp_iff_lem_50 (p := p)).2 fun a ha => ((supp_iff_lem_50 (p := p)).1 hQ a ha).trans h

private theorem submodule_mem_lem_146 {S : Set (MatrixLinearNs166 K 2 ι)} {Q A : MatrixLinearNs166 K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * IsSubmoduleAbsLePred p _ K 1 b) :
    Q * A ∈ Submodule.span K S * IsSubmoduleAbsLePred p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem witt_subspace_le_of_mvpoly_poly_lem_34 {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    IsMvpolyPolySubmoduleExistsPred6 p K ρ b ≤ IsMvpolyPolySubmoduleExistsPred6 p K ρ b' :=
  mul_le_mul' le_rfl (witt_subspace_mem_lem_394 (by exact_mod_cast h))

private theorem coeff_eq_of_mvpoly_poly_lem_96 {S : Type} [CommRing S] [Algebra K S]
    (χ : MatrixLinearNs166 K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((wittMvpolyPolyDef_30 p K f).coeff 0) = aeval (fun l => χ (X (wittSubspaceDef_380 l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (threeSiteGhzOrWittVar p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [threeSiteGhzOrWittVar, wittSubspaceDef_380]

private theorem coeff_eq_of_mvpoly_poly_lem_126 (f f' : MvPolynomial ι ℤ) :
    (wittMvpolyPolyDef_30 p K (f * f')).coeff 0 =
      (wittMvpolyPolyDef_30 p K f).coeff 0 * (wittMvpolyPolyDef_30 p K f').coeff 0 := by
  have h := coeff_eq_of_mvpoly_poly_lem_96 (p := p) (AlgHom.id K (MatrixLinearNs166 K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_46 (hComp : IsMvpolyPolyPrimeLePred46) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : ArtinGaloisNs1088 p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : MatrixLinearNs166 K 2 ι} (hA : A ∈ IsMvpolyPolySubmoduleExistsPred6 p K ρ b) : ev K _ x A = 0 := by
  rw [IsMvpolyPolySubmoduleExistsPred6] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem coeff_tot_deg_mem_of_mvpoly_poly_lem (hComp : IsMvpolyPolyPrimeLePred46) [CharP K p] (f : MvPolynomial ι ℤ) :
    (wittMvpolyPolyDef_30 p K f).coeff 0 ∈ IsSubmoduleAbsLePred p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem coeff_mem_of_mvpoly_poly_lem_76 (hComp : IsMvpolyPolyPrimeLePred46) [CharP K p] (f : MvPolynomial ι ℤ) :
    mvpolyPolySubmoduleDef_26 p K f ∈ IsSubmoduleAbsLePred p _ K 1 f.totalDegree := by
  have h := abs_mem_lem_232 (coeff_tot_deg_mem_of_mvpoly_poly_lem hComp (K := K) f) p
  rw [mvpolyPolySubmoduleDef_26]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : PlaquetteModels ι) (ξ : ConvexMeasureNs106 (fun _ : ι => 2) → K)

private def mvpolyPolyDef_570 : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (wittSubspaceDef_380 t.1)).toRingHom

private def polyIdealDef_4 (v : ConvexMeasureNs106 (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (mvpolyPolyDef_570 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def polyIdealDef : Ideal (MatrixLinearNs166 K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (polyIdealDef_4 𝒟 ξ v))

private def mvpolyPolyDef_634 : MatrixLinearNs166 K 2 ι →ₐ[K] MatrixLinearNs166 K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem witt_subspace_eq_zero_lem_136 (v : ConvexMeasureNs106 (fun _ : ι => 2)) :
    mvpolyPolyDef_634 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem ideal_eq_lem_352 (f : MatrixLinearNs166 K 2 ι) :
    Ideal.Quotient.mk (polyIdealDef 𝒟 ξ) (mvpolyPolyDef_634 𝒟 ξ f) = Ideal.Quotient.mk (polyIdealDef 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (polyIdealDef 𝒟 ξ)).comp (mvpolyPolyDef_634 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (polyIdealDef 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [witt_subspace_eq_zero_lem_136, core_arithmetic_eq_lem_15176]
    · simp only [AlgHom.comp_apply, witt_subspace_eq_zero_lem_136, core_arithmetic_eq_lem_15176, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [polyIdealDef_4, core_arithmetic_eq_lem_15176]
  exact AlgHom.congr_fun h f

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_508 (f : MatrixLinearNs166 K 2 ι) : eval ξ (mvpolyPolyDef_634 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (mvpolyPolyDef_634 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [witt_subspace_eq_zero_lem_136, core_arithmetic_eq_lem_15176]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem poly_coeff_eq_of_mvpoly_lem_24 (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    mvpolyPolyDef_634 𝒟 ξ ((wittMvpolyPolyDef_30 p K (mvpolyPolyMvpolyDef_76 (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (wittSubspaceDef_380 l.1)) (q.map (mvpolyPolyDef_570 𝒟 ξ)) := by
  rw [coeff_eq_of_mvpoly_poly_lem_96, mvpolyPolyMvpolyDef_76, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [witt_subspace_eq_zero_lem_136, mvpolyPolyDef_570, witt_subspace_le_lem_300]
  · simp [witt_subspace_eq_zero_lem_136, witt_subspace_le_lem_300, l.2]

private theorem witt_subspace_eq_lem_3464 (l : {l // l ∉ 𝒟.T}) :
    polyIdealDef_4 𝒟 ξ (wittSubspaceDef_380 l.1) = (𝒟.ν l).map (mvpolyPolyDef_570 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem poly_eq_lem_284 {v : ConvexMeasureNs106 (fun _ : ι => 2)} (core_arithmetic_eq_lem_15176 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    polyIdealDef_4 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right core_arithmetic_eq_lem_15176

private theorem poly_deriv_coeff_eq_lem_16 [Fintype ι] :
    mvpolyPolyDef_634 𝒟 ξ ((wittMvpolyPolyDef_30 p K 𝒟.matrix_linear_eq_lem_128).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (polyIdealDef_4 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : mvpolyPolyDef_634 𝒟 ξ ((wittMvpolyPolyDef_30 p K
      (mvpolyPolyMvpolyDef_76 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (wittSubspaceDef_380 l.1))
        (Polynomial.derivative (polyIdealDef_4 𝒟 ξ (wittSubspaceDef_380 l.1))) := by
    rw [poly_coeff_eq_of_mvpoly_lem_24, witt_subspace_eq_lem_3464, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => wittSubspaceDef_380 l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [coeff_eq_of_mvpoly_poly_lem_96, PlaquetteModels.matrix_linear_eq_lem_128, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (coeff_eq_of_mvpoly_poly_lem_96 _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (polyIdealDef_4 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ core_arithmetic_eq_lem_15176 => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine core_arithmetic_eq_lem_15176 (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [poly_eq_lem_284 𝒟 ξ hv']

private def IsWittPolyDerivExistsPred (y : ConvexMeasureNs106 (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem witt_coeff_exists_of_mvpoly_poly_lem (hRoot : IsWittPolyDerivExistsPred6) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, mvpolyPolyDef_570 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : ConvexMeasureNs106 (fun _ : ι => 2) → K)
    (hy : ∀ v, (polyIdealDef_4 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (polyIdealDef_4 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPolyEqZeroPred2 (Set.range 𝒟.rel) x ∧
      ∀ v : ConvexMeasureNs106 (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have h_eq_hyp_3178 (v : ConvexMeasureNs106 (fun _ : ι => 2)) (core_arithmetic_eq_lem_15176 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [poly_eq_lem_284 𝒟 ξ core_arithmetic_eq_lem_15176, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => IsWittPolyDerivExistsPred y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = mvpolyPolyDef_570 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := h_eq_hyp_3178 (wittSubspaceDef_380 t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, mvpolyPolyDef_570, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (mvpolyPolyDef_570 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (wittSubspaceDef_380 l.1) := by
    have core_arithmetic_eq_lem_15176 := hy (wittSubspaceDef_380 l.1)
    rw [witt_subspace_eq_lem_3464] at core_arithmetic_eq_lem_15176
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact core_arithmetic_eq_lem_15176.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact core_arithmetic_eq_lem_15176.2
  choose Y hY h_mem_hyp_2608 using witt_subspace_prop_of_mvpoly_poly_lem_138
  let x : ArtinGaloisNs1088 p ι K := fun l => if h : l ∈ 𝒟.T then IsWittPolyDerivExistsPred y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [PlaquetteModels.rel, mvpolyPolyMvpolyDef_76, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ core_arithmetic_eq_lem_15176
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, IsWittPolyDerivExistsPred, hj']
    · obtain rfl : j = 0 := core_arithmetic_eq_lem_15176.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact h_mem_hyp_2608 ⟨l, hl⟩

end Local

private theorem deg_le_of_mvpoly_poly_lem_22 {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_prop_lem_1226 [Fintype ι] [DecidableEq ι] {𝒟 : PlaquetteModels ι} {g g' : ℕ} (h : g ≤ g')
    (h_step_hyp_27998 : 𝒟.Sized2 g) : 𝒟.Sized2 g' where
  card_le := h_step_hyp_27998.card_le.trans h
  bounded l := ⟨(h_step_hyp_27998.bounded l).1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h ((h_step_hyp_27998.bounded l).2 k)⟩
  pos := h_step_hyp_27998.pos
  val_fld_5412 := witt_subspace_prop_of_mvpoly_poly_lem_190 h h_step_hyp_27998.val_fld_5412
  val_fld_3670 := h_step_hyp_27998.val_fld_3670
  val_fld_4492 := h_step_hyp_27998.val_fld_4492

private theorem abelian_heights_le_lem_248 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, h_eq_hyp_6070⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_eq_hyp_6070 b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have h_eq_hyp_1426 : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (h_eq_hyp_6070 _)
  have h_step_hyp_53004 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := h_step_hyp_53004.trans (core_arithmetic_le_of_exp_norm_lem g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem witt_subspace_prop_of_submodule_deg_lem (hComp : IsMvpolyPolyPrimeLePred46) (hRoot : IsWittPolyDerivExistsPred6)
    (h_step_hyp_55670 : MvpolyPolyIdealStruct162) (h_step_hyp_15110 : MvpolyPolyIdealStruct10) [Fintype ι] [DecidableEq ι] {𝒟 : PlaquetteModels ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (h_step_hyp_5298 : 𝒟.matrix_linear_eq_lem_128 ∣ 𝒟.E)
    {A' r c : MatrixLinearNs166 K 2 ι}
    {N : Submodule K (MatrixLinearNs166 K 2 ι)}
    (matrix_linear_le_lem_796 : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (h_mem_hyp_1406 : ∀ x : ArtinGaloisNs1088 p ι K, IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (IsPolyCoeffNatDegLePred6 : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (wittMvpolyPolyDef_30 p K (𝒟.rel l)).coeff 0) * N) :
    (wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : mvpolyPolyDef_570 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have h_step_hyp_30254 : aeval (R := K) ξ ((wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [coeff_eq_of_mvpoly_poly_lem_96, PlaquetteModels.lead, map_prod] at h_step_hyp_30254
    have h' := Finset.prod_ne_zero_iff.1 h_step_hyp_30254 l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [mvpolyPolyDef_570, aeval_X]
    rfl
  set I := polyIdealDef 𝒟 ξ
  have coeff_ne_zero_of_val_lem (v : ConvexMeasureNs106 (fun _ : ι => 2)) : polyIdealDef_4 𝒟 ξ v ≠ 0 := by
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = wittSubspaceDef_380 l.1 :=
        ⟨⟨v.1.1, core_arithmetic_eq_lem_15176.1⟩, Subtype.ext (Prod.ext rfl core_arithmetic_eq_lem_15176.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [witt_subspace_eq_lem_3464, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [poly_eq_lem_284 𝒟 ξ core_arithmetic_eq_lem_15176]
      exact Polynomial.X_sub_C_ne_zero _
  have h_mem_hyp_3676 (y : ConvexMeasureNs106 (fun _ : ι => 2) → K)
      (hy : ∀ v, (polyIdealDef_4 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (polyIdealDef_4 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (mvpolyPolySubmoduleDef_26 p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := witt_coeff_exists_of_mvpoly_poly_lem 𝒟 ξ hRoot hlead y hy
    have hE : eval y (mvpolyPolySubmoduleDef_26 p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, mvpolyPolySubmoduleDef_26, map_pow]
      congr 1
      have h₁ := coeff_eq_of_mvpoly_poly_lem_96 (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := coeff_eq_of_mvpoly_poly_lem_96 (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} core_arithmetic_eq_lem_15176 hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := matrix_linear_le_lem_796 l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176
      omega
    rw [map_mul, hE, hA]
    by_cases h_step_hyp_4904 : (aeval x 𝒟.E).coeff 0 = 0
    · rw [h_step_hyp_4904, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [h_mem_hyp_1406 x ⟨hx0, h_step_hyp_4904⟩, mul_zero]
  have hSR := h_step_hyp_55670 K _ (polyIdealDef_4 𝒟 ξ) (mvpolyPolySubmoduleDef_26 p K 𝒟.E * A') coeff_ne_zero_of_val_lem h_mem_hyp_3676
  have matrix_eq_zero_lem_168 : Ideal.Quotient.mk I ((wittMvpolyPolyDef_30 p K 𝒟.matrix_linear_eq_lem_128).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (mvpolyPolySubmoduleDef_26 p K 𝒟.E * A') = 0 := by
    rw [← ideal_eq_lem_352, poly_deriv_coeff_eq_lem_16, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := h_step_hyp_5298
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (wittMvpolyPolyDef_30 p K 𝒟.matrix_linear_eq_lem_128).coeff 0
    set b := (wittMvpolyPolyDef_30 p K d).coeff 0
    have h_step_hyp_40868 : mvpolyPolySubmoduleDef_26 p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [mvpolyPolySubmoduleDef_26, hd, coeff_eq_of_mvpoly_poly_lem_126, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_step_hyp_40868, h, map_mul, map_mul, map_pow, ← h_step_hyp_40868, matrix_eq_zero_lem_168, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (wittMvpolyPolyDef_30 p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ideal_eq_lem_352, Ideal.Quotient.eq_zero_iff_mem]
    have h := poly_coeff_eq_of_mvpoly_lem_24 (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← witt_subspace_eq_lem_3464] at h
    change mvpolyPolyDef_634 𝒟 ξ ((wittMvpolyPolyDef_30 p K (mvpolyPolyMvpolyDef_76 _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have h_mem_hyp_2074 : Submodule.span K (Set.range fun l => (wittMvpolyPolyDef_30 p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have h_integral_hyp : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (h_mem_hyp_2074 hr)
    rwa [sub_sub_cancel] at h
  have hfr : mvpolyPolyDef_634 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ideal_eq_lem_352, Ideal.Quotient.eq_zero_iff_mem]
    exact h_integral_hyp
  have h_step_hyp_26672 (v : ConvexMeasureNs106 (fun _ : ι => 2)) :
      (mvpolyPolyDef_634 𝒟 ξ r).degreeOf v < (polyIdealDef_4 𝒟 ξ v).natDegree := by
    have hle := deg_le_of_mvpoly_poly_lem_22 (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases core_arithmetic_eq_lem_15176 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left core_arithmetic_eq_lem_15176, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = wittSubspaceDef_380 l.1 :=
          ⟨⟨v.1.1, core_arithmetic_eq_lem_15176.1⟩, Subtype.ext (Prod.ext rfl core_arithmetic_eq_lem_15176.2)⟩
        rw [witt_subspace_eq_lem_3464, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (IsPolyCoeffNatDegLePred6 l)
      · rw [ite_eq_right core_arithmetic_eq_lem_15176, zero_mul] at hle
        rw [poly_eq_lem_284 𝒟 ξ core_arithmetic_eq_lem_15176, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have witt_subspace_eq_zero_lem_174 := h_step_hyp_15110 K _ (polyIdealDef_4 𝒟 ξ) (mvpolyPolyDef_634 𝒟 ξ r) hfr h_step_hyp_26672
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_508 𝒟 ξ r, witt_subspace_eq_zero_lem_174, map_zero, mul_zero]

theorem witt_subspace_eq_lem_2498 : IsWittSubspaceEqPred1564 := by
  intro hComp hRoot h_step_hyp_55670 h_step_hyp_15110 G G' h_step_hyp_58680 h_step_hyp_32700 h_step_hyp_19804 h_step_hyp_56286 ι _ _ 𝒟 g hg
  obtain ⟨hsize, matrix_linear_eq_lem_5150⟩ := abelian_heights_le_lem_248 h_step_hyp_58680 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, matrix_linear_eq_lem_5150, fun p _ K _ _ _ A hA h_mem_hyp_1406 => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases h_step_hyp_4904 : 𝒟.E = 0
  · have h : mvpolyPolySubmoduleDef_26 p K 𝒟.E = 0 := by simp [h_step_hyp_4904, mvpolyPolySubmoduleDef_26, wittMvpolyPolyDef_30, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, h_step_hyp_14520⟩ := h_step_hyp_32700 ι 𝒟 g hg
  obtain ⟨A', h_step_hyp_22968, h_step_hyp_9282, hA'⟩ := h_step_hyp_19804 ι 𝒟 g hg p K A hA
  have log_height_le_lem_26 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (wittMvpolyPolyDef_30 p K f).coeff 0 ∈ IsSubmoduleAbsLePred p _ K 1 b :=
    witt_subspace_mem_lem_394 ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (coeff_tot_deg_mem_of_mvpoly_poly_lem hComp f)
  have h_step_hyp_40868 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      mvpolyPolySubmoduleDef_26 p K f ∈ IsSubmoduleAbsLePred p _ K 1 b :=
    witt_subspace_mem_lem_394 (by exact_mod_cast hf) (coeff_mem_of_mvpoly_poly_lem_76 hComp f)
  have hE := h_step_hyp_40868 𝒟.E hg.val_fld_5412.1
  have hB : mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 * A' ∈ IsSubmoduleAbsLePred p _ K 1 g₁ :=
    witt_subspace_mem_lem_394 (le_of_eq (by push_cast [g₁]; ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 hE 3) h_step_hyp_22968)
  obtain ⟨r, h_nat_deg_le_hyp_66, hr⟩ := h_step_hyp_56286 ι 𝒟 g₁ (polynomial_rings_prop_lem_1226 (by omega) hg) p K _ hB
  have h_eq_hyp_8878 (x : ArtinGaloisNs1088 p ι K) (hx : IsWittMvpolyPropPred (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := witt_subspace_eq_zero_of_mvpoly_poly_lem_46 hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, h_mem_hyp_1406 x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have h_eq_hyp_322 := witt_subspace_prop_of_submodule_deg_lem hComp hRoot h_step_hyp_55670 h_step_hyp_15110 hg.pos hg.val_fld_3670 h_step_hyp_9282
    h_eq_hyp_8878 h_nat_deg_le_hyp_66 hr
  have h_le_hyp_4022 := log_height_le_lem_26 𝒟.lead h_step_hyp_14520.1
  have h_ne_zero_hyp_1758 := h_step_hyp_40868 𝒟.lead h_step_hyp_14520.1
  have h₁ : (wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 * (mvpolyPolySubmoduleDef_26 p K 𝒟.lead ^ g₁ *
      (mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 * A')) ∈ IsMvpolyPolySubmoduleExistsPred6 p K 𝒟.rel (G g₁ + G g) := by
    have h := submodule_mem_lem_146 (b' := ((G g₁ + G g : ℕ) : ℝ)) h_le_hyp_4022 (by push_cast; rfl) hr
    rw [mul_sub, h_eq_hyp_322, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 * mvpolyPolySubmoduleDef_26 p K 𝒟.lead ^ g₁ * mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 ∈
      IsSubmoduleAbsLePred p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    witt_subspace_mem_lem_394 (le_of_eq (by push_cast; ring)) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 h_le_hyp_4022 (abs_mem_lem_232 h_ne_zero_hyp_1758 g₁)) (abs_mem_lem_232 hE 3))
  have h₂ := submodule_mem_lem_146 (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 * mvpolyPolySubmoduleDef_26 p K 𝒟.lead ^ g₁ * mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 *
      mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ g * A ∈ IsMvpolyPolySubmoduleExistsPred6 p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (witt_subspace_le_of_mvpoly_poly_lem_34 (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (witt_subspace_le_of_mvpoly_poly_lem_34 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.val_fld_4492
  obtain ⟨c₂, hc₂⟩ := hg.val_fld_3670
  have IsPolyCoeffNatDegLePred6 (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ h_step_hyp_4904))
      (right_ne_zero_of_mul (h ▸ h_step_hyp_4904))
    rw [← h] at h'
    have := hg.val_fld_5412.1
    omega
  have deriv_coeff_nat_deg_le_lem_6 : (wittMvpolyPolyDef_30 p K 𝒟.E).coeff 0 ^ (p - 1) ∈ IsSubmoduleAbsLePred p _ K 1 g := by
    refine witt_subspace_mem_lem_394 ?_ (abs_mem_lem_232 (coeff_tot_deg_mem_of_mvpoly_poly_lem hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.val_fld_5412.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (wittMvpolyPolyDef_30 p K c₁).coeff 0 * (wittMvpolyPolyDef_30 p K 𝒟.E).coeff 0 ^ (p - 1) *
      mvpolyPolySubmoduleDef_26 p K c₁ ^ g₁ * mvpolyPolySubmoduleDef_26 p K c₂ ^ g ∈ IsSubmoduleAbsLePred p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    witt_subspace_mem_lem_394 (le_of_eq (by push_cast; ring)) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190
      (log_height_le_lem_26 c₁ (IsPolyCoeffNatDegLePred6 _ _ hc₁)) deriv_coeff_nat_deg_le_lem_6) (abs_mem_lem_232 (h_step_hyp_40868 c₁ (IsPolyCoeffNatDegLePred6 _ _ hc₁)) g₁))
      (abs_mem_lem_232 (h_step_hyp_40868 c₂ (IsPolyCoeffNatDegLePred6 _ _ hc₂)) g))
  have h_step_hyp_23638 : mvpolyPolySubmoduleDef_26 p K 𝒟.E = (wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 *
      ((wittMvpolyPolyDef_30 p K c₁).coeff 0 * (wittMvpolyPolyDef_30 p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← coeff_eq_of_mvpoly_poly_lem_126, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, mvpolyPolySubmoduleDef_26]
  have h_step_hyp_29610 : mvpolyPolySubmoduleDef_26 p K 𝒟.E = mvpolyPolySubmoduleDef_26 p K 𝒟.lead * mvpolyPolySubmoduleDef_26 p K c₁ := by
    simp only [mvpolyPolySubmoduleDef_26]
    rw [hc₁, coeff_eq_of_mvpoly_poly_lem_126, mul_pow]
  have h_eq_hyp_5152 : mvpolyPolySubmoduleDef_26 p K 𝒟.E = mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 * mvpolyPolySubmoduleDef_26 p K c₂ := by
    simp only [mvpolyPolySubmoduleDef_26]
    rw [hc₂, coeff_eq_of_mvpoly_poly_lem_126, mul_pow]
  have hsplit : mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((wittMvpolyPolyDef_30 p K c₁).coeff 0 * (wittMvpolyPolyDef_30 p K 𝒟.E).coeff 0 ^ (p - 1) *
        mvpolyPolySubmoduleDef_26 p K c₁ ^ g₁ * mvpolyPolySubmoduleDef_26 p K c₂ ^ g) *
      ((wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 * mvpolyPolySubmoduleDef_26 p K 𝒟.lead ^ g₁ * mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 *
        mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 ^ g * A) := by
    calc mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((wittMvpolyPolyDef_30 p K 𝒟.lead).coeff 0 *
          ((wittMvpolyPolyDef_30 p K c₁).coeff 0 * (wittMvpolyPolyDef_30 p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (mvpolyPolySubmoduleDef_26 p K 𝒟.lead * mvpolyPolySubmoduleDef_26 p K c₁) ^ g₁ * mvpolyPolySubmoduleDef_26 p K 𝒟.E ^ 3 *
          (mvpolyPolySubmoduleDef_26 p K 𝒟.matrix_linear_eq_lem_128 * mvpolyPolySubmoduleDef_26 p K c₂) ^ g * A := by
          rw [← h_step_hyp_23638, ← h_step_hyp_29610, ← h_eq_hyp_5152]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact witt_subspace_le_of_mvpoly_poly_lem_34 𝒟.rel hsize (submodule_mem_lem_146 hQ (by push_cast; rfl) h₃)

end Arithmetic2.CurveReduction.EffectiveForm
