import Proofs.AbelianHeights.LogarithmicHeightsAbelianHeightsEq
import Proofs.AbelianHeights.BrodySumLe8
import Proofs.WittSubspace.ProjectiveHeightsWittSubspaceMvpoly

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

namespace PolynomialRingsNs1830

theorem polynomial_rings_prop_lem_1858 {N N' : ℕ} (ι : Space2 N' →L[ℂ] Space2 N) {S : Set (Space2 N)} {S' : Set (Space2 N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : Space2 N'} (hc : Chain2 S' L p q) : Chain2 S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX h_mem_hyp_1612 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (h_mem_hyp_1612 z hz)) ha hc0 ih

theorem polynomial_rings_prop_lem_1348 {N N' : ℕ} (ι : Space2 N' →L[ℂ] Space2 N) {S Δ : Set (Space2 N)}
    {S' Δ' : Set (Space2 N')} (h : IsPolynomialRingsExistsPred476 S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : IsPolynomialRingsExistsPred476 S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, polynomial_rings_prop_lem_1858 ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def IsCoreArithmeticExistsPred22 (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def matrixLinearDef_1258 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Space2 (M + 1) →L[ℂ] Space2 (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := IsCoreArithmeticExistsPred22 b w
      map_add' := fun u v => by
        funext i
        simp only [IsCoreArithmeticExistsPred22, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [IsCoreArithmeticExistsPred22, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem polynomial_rings_eq_lem_4292 (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : Space2 (M + 1)) :
    matrixLinearDef_1258 b w v = IsCoreArithmeticExistsPred22 b w v :=
  rfl

open Classical in
def artinGaloisDef_14 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem polynomial_rings_ne_zero_lem_222 (hb : w b = 1) : artinGaloisDef_14 b w 0 = 1 := by
  simp [artinGaloisDef_14, hb]

theorem polynomial_rings_ne_zero_lem_370 (j : Fin (M + 1)) : artinGaloisDef_14 b w j ≠ 0 := by
  unfold artinGaloisDef_14
  split_ifs with h
  exacts [one_ne_zero, h]

theorem polynomial_rings_exists_lem_216 : IsCoreArithmeticExistsPred22 b w (artinGaloisDef_14 b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [IsCoreArithmeticExistsPred22, artinGaloisDef_14, hi]

theorem polynomial_rings_exists_lem_680 (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, artinGaloisDef_14 b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [artinGaloisDef_14, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [artinGaloisDef_14, h]⟩

theorem polynomial_rings_eq_lem_1292 (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    artinGaloisDef_14 b w j = artinGaloisDef_14 b w 0 := by
  simp [artinGaloisDef_14, hj, hb]

theorem polynomial_rings_eq_zero_lem_306 (hb : w b ≠ 0) {v : Space2 (M + 1)} (core_arithmetic_eq_lem_15176 : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : IsCoreArithmeticExistsPred22 b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [IsCoreArithmeticExistsPred22, hj] using this
  have h_step_hyp_49946 : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [core_arithmetic_eq_lem_15176 j hj, h_step_hyp_49946]
    rfl
  · exact key j hj

open Classical in
def sum_eq_lem_32 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem matrix_linear_prop_lem_1362 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (sum_eq_lem_32 b w c P).IsHomogeneous a :=
  ProjectiveHeights.witt_subspace_prop_of_mvpoly_poly_lem_284 hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_116 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (sum_eq_lem_32 b w c P) = value_2 (algebraMap k A c) (IsCoreArithmeticExistsPred22 b w v) P := by
  rw [sum_eq_lem_32, value_2, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [IsCoreArithmeticExistsPred22, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (AbelianHeightsNs506.dim M g + 1) :=
  fun o => o.elim (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) fun i => AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, 0)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_302 {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (AbelianHeightsNs506.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      value_2 (z (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1))) (fun i => z (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, 0))) P := by
  rw [aeval_rename, value_2]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_978 (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : Bounded2 h P) : Bounded2 h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (AbelianHeightsNs506.card_supp_le_of_mvpoly_poly_lem_6 _ _).trans hP.2⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_492 {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (AbelianHeightsNs506.lift M g b θ y) (rename (gen M g b) P) = value_2 θ ((y b)⁻¹ • y) P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_302]
  congr 1
  · rw [AbelianHeightsNs506.abelian_heights_eq_lem_3202]
    simp [hb]
  · funext i
    rw [AbelianHeightsNs506.abelian_heights_eq_lem_3202]
    simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_488 {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, IsForm g e (B j))
    {z : Fin (AbelianHeightsNs506.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, l)) = t ^ (l : ℕ) * w i)
    {matrix_linear_eq_of_cont_lem_18 : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (matrix_linear_eq_of_cont_lem_18 j) = value_2 t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {matrix_det_ne_zero_of_lin_indep_lem_4 : Fin (AbelianHeightsNs506.dim M g + 1)}
    (hO : ∀ i, z i / z matrix_det_ne_zero_of_lin_indep_lem_4 ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z matrix_det_ne_zero_of_lin_indep_lem_4)
      (AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    Log2.OffBoundary matrix_linear_eq_of_cont_lem_18 e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨core_arithmetic_le_lem_4728, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have IsPolyCoeffNatDegLePred6 : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z matrix_det_ne_zero_of_lin_indep_lem_4) = fun i => (z matrix_det_ne_zero_of_lin_indep_lem_4)⁻¹ ^ (1 : Fin (AbelianHeightsNs506.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, ProjectiveHeights.witt_subspace_eq_of_mvpoly_poly_lem_104 (AbelianHeightsNs506.abelian_heights_prop_of_mvpoly_poly_lem_74 M g b c (B j') (hB j').1),
    AbelianHeightsNs506.abelian_heights_eq_of_mvpoly_poly_lem_22 M g b c (B j') IsPolyCoeffNatDegLePred6 z t w hz] at hj
  have key : (z matrix_det_ne_zero_of_lin_indep_lem_4)⁻¹ ^ (e + 1) * (w c * value_2 t w (B j')) =
      w c / z matrix_det_ne_zero_of_lin_indep_lem_4 * ((w core_arithmetic_le_lem_4728 / z matrix_det_ne_zero_of_lin_indep_lem_4) ^ e * (value_2 t w (B j') / w core_arithmetic_le_lem_4728 ^ e)) := by
    have h1 : w core_arithmetic_le_lem_4728 ^ e * (w core_arithmetic_le_lem_4728 ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z matrix_det_ne_zero_of_lin_indep_lem_4)⁻¹ ^ (e + 1) * (w c * value_2 t w (B j'))
        = (z matrix_det_ne_zero_of_lin_indep_lem_4)⁻¹ ^ (e + 1) * (w c * value_2 t w (B j')) * (w core_arithmetic_le_lem_4728 ^ e * (w core_arithmetic_le_lem_4728 ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z matrix_det_ne_zero_of_lin_indep_lem_4) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w core_arithmetic_le_lem_4728 / z matrix_det_ne_zero_of_lin_indep_lem_4) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w core_arithmetic_le_lem_4728 / z matrix_det_ne_zero_of_lin_indep_lem_4)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (value_2 t w (B j') / w core_arithmetic_le_lem_4728 ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_946 {F : Type} [Field F] [NumberField F] (h_step_hyp_37484 : Log2.MvpolyPolyAbsStruct4) (val_fld_6034 : IsMvpolyPolyLtPred8)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, IsForm g (a i) (E i)) (hB : ∀ j, IsForm g e (B j)) (hh : IsForm t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional g ![θ])
    (h_exp_hyp_84 : IsPolynomialRingsExistsPred476 (cone_2 (σ θ) E B) {x | value_2 (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (h_submodule_mem_hyp_62 : ∀ i, value_2 θ y (E i) = 0) (h_mem_hyp_1420 : ∃ j, value_2 θ y (B j) ≠ 0) (hyh : value_2 θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : ConvexMeasureIncNs (AbelianHeightsNs506.dim M g))
    (h_le_hyp_13642 : 0 < X.n) (mvpoly_poly_submodule_exists_lem_6 : Specialises X.x (AbelianHeightsNs506.lift M g b θ y))
    (hrel : ∀ ρ, Bounded2 g' ρ → aeval (AbelianHeightsNs506.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    IsValMvpolyPolyExistsPred X fun j : Fin (r * (M + 1)) =>
      AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (AbelianHeightsNs506.dim M g + 1)) ℤ}, h ≤ g' → Bounded2 h ρ →
      Bounded2 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, AbelianHeightsNs506.lift M g b θ y (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    AbelianHeightsNs506.abelian_heights_eq_lem_3202 M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) with ht'
  have hx0 : X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 0)) = 1 := by rw [AbelianHeightsNs506.abelian_heights_eq_zero_lem_20]; exact X.one
  have hx : ∀ i l, X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, l)) = t' ^ (l : ℕ) * X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, 0)) := by
    intro i l
    have h := hrel (AbelianHeightsNs506.rel M g b i l) (supp_coeff_le_of_mvpoly_poly_lem_80 hg' (AbelianHeightsNs506.polynomial_rings_prop_lem_1824 M g b i l)) (by
      simp only [AbelianHeightsNs506.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [AbelianHeightsNs506.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_15656⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) H)
      (supp_coeff_le_of_mvpoly_poly_lem_80 (by omega) ⟨(totalDegree_rename_le _ _).trans h_step_hyp_60686.1, (AbelianHeightsNs506.card_supp_le_of_mvpoly_poly_lem_6 _ _).trans h_step_hyp_60686.2⟩) (by
        have hc : (AbelianHeightsNs506.lift M g b θ y ∘ fun _ => AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_step_hyp_15656)
    rw [aeval_rename] at h
    exact AbelianHeightsNs506.abelian_heights_prop_of_mvpoly_poly_lem_26 t' H h_ne_zero_hyp_280 h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine AbelianHeightsNs506.abelian_heights_mem_of_poly_lem t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) : MvPolynomial (Fin (AbelianHeightsNs506.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (AbelianHeightsNs506.lift M g b θ y))
      (MvPolynomial.X (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (b, 1)) : MvPolynomial (Fin (AbelianHeightsNs506.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := mvpoly_poly_submodule_exists_lem_6 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have h_le_hyp_15204 : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have h_eq_zero_hyp_128 : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have matrix_linear_mem_lem_1702 : HasTrdeg (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, abs_sum_le_lem_246⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, abs_sum_le_lem_246]
  have hvb : v0 b = 1 := by rw [← abs_sum_le_lem_246, hx0]
  have zmodDef_48 : ∀ P, aeval X.x (rename (gen M g b) P) = value_2 t' v0 P := fun P => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_302]
    congr 1
    funext i
    exact abs_sum_le_lem_246 i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (AbelianHeightsNs506.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * value_2 θ y P :=
    fun hP => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_492 M g θ hb, ProjectiveHeights.combinatorics_graph_eq_of_coeff_lem_6 hP]
  have h_le_hyp_5604 : ∀ i, value_2 t' v0 (E i) = 0 := fun i => by
    rw [← zmodDef_48]
    refine hrel _ (supp_coeff_le_of_mvpoly_poly_lem_80 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_978 M g b (hE i).2)) ?_
    rw [hlift (hE i).1, h_submodule_mem_hyp_62 i, mul_zero]
  have coeff_ne_zero_of_val_lem : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      value_2 θ y P ≠ 0 → value_2 t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := mvpoly_poly_submodule_exists_lem_6 (rename (gen M g b) P) (by rw [zmodDef_48]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (artinGaloisDef_14 b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (AbelianHeightsNs506.IsArtinGaloisLtPred2 M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← h_le_hyp_15204]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [artinGaloisDef_14, hi]
  let Y : ArtinGaloisNs80 (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, artinGaloisDef_14 b v0, polynomial_rings_ne_zero_lem_222 hvb, polynomial_rings_ne_zero_lem_370, hadj⟩
  have sumDef_264 : ∀ P, aeval (artinGaloisDef_14 b v0) (sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value_2 t' v0 P :=
    fun P => by
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_116, h_le_hyp_15204, polynomial_rings_exists_lem_216]
  have h_step_hyp_22334 : ∀ P (u : Space2 (M + 1)),
      aeval u (sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value_2 (σ θ) (matrixLinearDef_1258 b v0 u) P :=
    fun P u => by rw [polynomial_rings_prop_of_mvpoly_poly_lem_116, h_eq_zero_hyp_128, polynomial_rings_eq_lem_4292]
  have matrixLinearDef_1242 : ∀ u : Space2 (M + 1), WittSubspaceNs904.IsArtinGaloisPropPred76 Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (polynomial_rings_eq_lem_1292 hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have h_step_hyp_15618 : IsPolynomialRingsExistsPred476 {u : Space2 (Y.M + 1) | WittSubspaceNs904.IsArtinGaloisPropPred76 Y u ∧
      ∃ l, aeval u (sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine polynomial_rings_prop_lem_1348 (matrixLinearDef_1258 b v0) h_exp_hyp_84 ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (polynomial_rings_eq_zero_lem_306 hb1 (matrixLinearDef_1242 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← h_step_hyp_22334]
        exact hu.2 _ _ (matrix_linear_prop_lem_1362 b v0 _ (hE i).1) ((sumDef_264 _).trans (h_le_hyp_5604 i))
      · rwa [← h_step_hyp_22334]
    · rintro u - hu
      show aeval u _ = 0
      rw [h_step_hyp_22334]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := polynomial_rings_eq_zero_lem_306 (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, matrixLinearDef_1242 q hq j hj, matrixLinearDef_1242 p hp j hj])
        (by rw [← polynomial_rings_eq_lem_4292, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have diff_on_diff_exists_lem_8 := h_step_hyp_37484 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) h_le_hyp_13642 matrix_linear_mem_lem_1702
    (fun l => matrix_linear_prop_lem_1362 b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := h_mem_hyp_1420
      exact ⟨j, fun h0 => coeff_ne_zero_of_val_lem (hB j).1 hj ((sumDef_264 (B j)).symm.trans h0)⟩)
    (matrix_linear_prop_lem_1362 b v0 _ hh.1) (fun h0 => coeff_ne_zero_of_val_lem hh.1 hyh ((sumDef_264 h).symm.trans h0)) h_step_hyp_15618
  exact val_fld_6034 (AbelianHeightsNs506.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => sum_eq_lem_32 b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (artinGaloisDef_14 b v0) h_le_hyp_13642 diff_on_diff_exists_lem_8 fun O matrix_det_ne_zero_of_lin_indep_lem_4 h_le_hyp_2146 zmodZmodDef_144 => polynomial_rings_prop_of_mvpoly_poly_lem_488 b hB hz (fun j => sumDef_264 (B j)) (polynomial_rings_exists_lem_680 hvb)
      h_le_hyp_2146.2.2 zmodZmodDef_144

end PolynomialRingsNs1830

open PolynomialRingsNs1830 in
theorem PolynomialRingsNs1830 : ArtinGaloisNs2346 := by
  intro _ h_step_hyp_37484 val_fld_6034 G G' h_step_hyp_58680 h_step_hyp_48220 g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ h_exp_hyp_84 y hy hyh
  obtain ⟨hy0, h_submodule_mem_hyp_62, h_mem_hyp_1420⟩ := hy
  obtain ⟨b, polynomial_rings_eq_lem_496⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := polynomial_rings_eq_lem_496
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_step_hyp_12456 : Data2 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨AbelianHeightsNs506.matrix_linear_le_lem_2 g M r hMr, fun j => ⟨AbelianHeightsNs506.abelian_heights_prop_of_mvpoly_poly_lem_74 _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (AbelianHeightsNs506.tot_deg_le_of_mvpoly_poly_lem_324 _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (AbelianHeightsNs506.abelian_heights_le_of_mvpoly_poly_lem_6 _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_ne_zero_hyp_1612 : AbelianHeightsNs506.lift M g b (θ : F) y 0 = 1 := by
    rw [← AbelianHeightsNs506.abelian_heights_eq_zero_lem_20 M g b, AbelianHeightsNs506.abelian_heights_eq_lem_3202]; simp [hb]
  have h_exists_hyp_76 : ∃ j, aeval (AbelianHeightsNs506.lift M g b (θ : F) y)
      (AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := h_mem_hyp_1420
    refine ⟨finProdFinEquiv (ideal_zmod_eventually_lem, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [AbelianHeightsNs506.abelian_heights_eq_of_mvpoly_poly_lem_34 M g b b (θ : F) y (B ideal_zmod_eventually_lem) (hB ideal_zmod_eventually_lem)]
    simp [hb, hj0]
  rcases h_step_hyp_48220 ((g + 2) ^ (g + 3)) (AbelianHeightsNs506.dim M g) (r * (M + 1)) _ _ h_step_hyp_12456 F
      (AbelianHeightsNs506.lift M g b (θ : F) y) h_ne_zero_hyp_1612 h_exists_hyp_76 with key | ⟨X, h_le_hyp_13642, -, mvpoly_poly_submodule_exists_lem_6, hrel, hnot⟩
  swap
  · exact absurd (polynomial_rings_prop_of_mvpoly_poly_lem_946 h_step_hyp_37484 val_fld_6034 hE hB hh σ (θ : F) hθ h_exp_hyp_84 h_submodule_mem_hyp_62 h_mem_hyp_1420 hyh hb hg2 X h_le_hyp_13642 mvpoly_poly_submodule_exists_lem_6 hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := AbelianHeightsNs506.polynomial_rings_le_lem_68 G G' h_step_hyp_58680 g (finrank ℚ F) hd
  have h_ne_zero_hyp_1506 : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, h_step_hyp_58940⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h_step_hyp_58680
    have coreArithmeticDef_2274 : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (h_step_hyp_58940 x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := h_step_hyp_58940 (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (h_step_hyp_58940 g))
    have h_step_hyp_18768 := hmono.monotone_iterate_of_le_map (coreArithmeticDef_2274 g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := h_step_hyp_18768 (by norm_num)
      _ ≤ G' g := core_arithmetic_le_of_exp_norm_lem g
  have hc := AbelianHeightsNs506.matrix_linear_prop_of_poly_inj_lem g θ B (fun _ => e) hB y b hb h_mem_hyp_1420
  have h_le_hyp_2066 : 0 ≤ count_2 (fun j : Fin (r * (M + 1)) => AbelianHeightsNs506.mvpoly_poly_eq_lem_4 M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (AbelianHeightsNs506.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (AbelianHeightsNs506.lift M g b (θ : F) y) :=
        AbelianHeightsNs506.log_height_le_lem_152 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast h_ne_zero_hyp_1506) hc h_le_hyp_2066 (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end Arithmetic2.LogarithmicHeights
