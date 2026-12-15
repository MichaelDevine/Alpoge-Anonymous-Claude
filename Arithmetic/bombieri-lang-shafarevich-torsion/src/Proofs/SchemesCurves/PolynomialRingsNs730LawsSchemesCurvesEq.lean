module
public import Proofs.PolynomialRings.MatrixLinearNs2836SumEqPred4

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem schemes_curves_eq_of_mvpoly_poly_lem {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem schemes_curves_eq_lem_1742 (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.derivDef_2 (h ∘ x) a (h ∘ v) e e' = h (𝓗.derivDef_2 x a v e e') := by
  simp [WittSubspaceLawsNs2.derivDef_2, schemes_curves_eq_of_mvpoly_poly_lem, map_sum]

theorem schemes_curves_eq_lem_2234 (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.wittSubspaceDef_16 (h ∘ x) E₀ e j = h (𝓗.wittSubspaceDef_16 x E₀ e j) := schemes_curves_eq_of_mvpoly_poly_lem h x _

theorem sum_mem_lem_934 {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.derivDef_2 x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.derivDef_2 x a (w i) e e' := by
  simp only [WittSubspaceLawsNs2.derivDef_2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem schemes_curves_eq_lem_1322 (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.derivDef_2 x a (fun l => r * v l) e e' = r * 𝓗.derivDef_2 x a v e e' := by
  simp only [WittSubspaceLawsNs2.derivDef_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem schemes_curves_prop_lem_654 (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.IsSumEqPred4 x v) :
    𝓗.IsSumEqPred4 (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [schemes_curves_eq_lem_1742, schemes_curves_eq_lem_1742, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [schemes_curves_eq_lem_1742, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [schemes_curves_eq_lem_1742, schemes_curves_eq_lem_2234, schemes_curves_eq_of_mvpoly_poly_lem]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem schemes_curves_prop_of_inj_lem_30 (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.IsSumEqPred4 (h ∘ x) (h ∘ v)) : 𝓗.IsSumEqPred4 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [schemes_curves_eq_lem_1742, schemes_curves_eq_lem_1742] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [schemes_curves_eq_lem_1742, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [schemes_curves_eq_lem_1742, schemes_curves_eq_lem_2234, schemes_curves_eq_of_mvpoly_poly_lem] using h₃ E₀

theorem sum_mem_lem_164 {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.IsSumEqPred4 x (w i)) : 𝓗.IsSumEqPred4 x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [sum_mem_lem_934]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.derivDef_2 x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.derivDef_2 x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.wittSubspaceDef_16 x E₀ e j * 𝓗.derivDef_2 x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem schemes_curves_prop_lem_1264 {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.IsSumEqPred4 x fun l => r * v l) : 𝓗.IsSumEqPred4 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [schemes_curves_eq_lem_1322] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.wittSubspaceDef_16 x E₀ e j * 𝓗.derivDef_2 x a v (E₀ j) e') =
        ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e j * (r * 𝓗.derivDef_2 x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def mvpolyPolyDef_782 (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem schemes_curves_eq_of_mvpoly_poly_lem_60 (x v : σ → S) (P : MvPolynomial σ ℤ) : (mvpolyPolyDef_782 x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem deriv_sum_eq_of_mvpoly_poly_lem_116 [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (mvpolyPolyDef_782 x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [mvpolyPolyDef_782]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (mvpolyPolyDef_782 x v (X l)).fst = x l := by simp [mvpolyPolyDef_782]
    have h₂ : (mvpolyPolyDef_782 x v (X l)).snd = v l := by simp [mvpolyPolyDef_782]
    rw [map_mul, snd_mul, hp, h₁, h₂, schemes_curves_eq_of_mvpoly_poly_lem_60]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def finrankDef_24 {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem sum_eq_lem_14 {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (MatrixLinearNs718 : MatrixLinearNs24.SchemesCurvesNs160 ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (MatrixLinearNs718.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (MatrixLinearNs718.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem schemes_curves_eq_lem_3208 : WittSubspaceNs1022 := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v core_arithmetic_eq_lem_15176
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have h_step_hyp_15696 : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, h_eq_hyp_7034, -, q, hq⟩ := T.prop_fld_2070 α
  have h_step_hyp_62330 : aeval x (T.ch k) ≠ 0 := fun h => h_step_hyp_15696 (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => h_step_hyp_15696 (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have h_step_hyp_61118 : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.val_fld_3970.ne') h_step_hyp_62330
  let ι := algebraMap T.cone.MvpolyPolyStruct298 (T.cone.MvpolyPolyIdealStruct u)
  let MatrixLinearNs718 : MatrixLinearNs24.SchemesCurvesNs160 ℤ (fun s => ι (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm (T.val_fld_2292 f s))))))
      (ι (T.cone.zmodDef_152 (T.cone.W f))) := T.schemesCurvesDef_726 T.N₀ dvd_rfl k f h_eq_hyp_7034
  have hI : ∀ G ∈ T.cone.I, mvpolyPolyDef_782 x v G = 0 := fun G hG => by
    ext
    · rw [schemes_curves_eq_of_mvpoly_poly_lem_60, hx.1 G hG]
      rfl
    · rw [deriv_sum_eq_of_mvpoly_poly_lem_116]
      exact core_arithmetic_eq_lem_15176 G hG
  let h_eq_hyp_6376 : T.cone.MvpolyPolyStruct298 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (mvpolyPolyDef_782 x v) hI
  have h_integrable_hyp_66 : IsUnit (h_eq_hyp_6376 (T.cone.zmodDef_152 u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [h_eq_hyp_6376, schemes_curves_eq_of_mvpoly_poly_lem_60] using h_step_hyp_61118
  let ψ : T.cone.MvpolyPolyIdealStruct u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.zmodDef_152 u) h_integrable_hyp_66
  have hψ : ∀ P, ψ (ι (T.cone.zmodDef_152 P)) = mvpolyPolyDef_782 x v P := fun P => by
    simp [ψ, h_eq_hyp_6376, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.MvpolyPolyIdealStruct u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.zmodDef_152 P)) = aeval x P := fun P => by
    simp [φ, hψ, schemes_curves_eq_of_mvpoly_poly_lem_60]
  have h_mem_hyp_3626 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.prop_fld_1078]
    exact hG
  let ρ₀ : T.cone.MvpolyPolyStruct298 →+* WittSubspaceStruct322 g := Ideal.Quotient.lift T.cone.I T.ρ h_mem_hyp_3626
  have h_le_hyp_2296 : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.prop_fld_1078]
    exact ha
  have h_step_hyp_51088 : IsUnit (ρ₀ (T.cone.zmodDef_152 u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (h_le_hyp_2296 (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.prop_fld_1976 k (by rw [← T.prop_fld_1078]; exact h')
    have hN : (T.N₀ : WittSubspaceStruct322 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.val_fld_3970.ne')
    have h_eq_hyp_3064 := h_mem_hyp_3626 u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : WittSubspaceStruct322 g) by simp] at h_eq_hyp_3064
    exact mul_ne_zero hN hch h_eq_hyp_3064
  let ρ₁ : T.cone.MvpolyPolyIdealStruct u →+* WittSubspaceStruct322 g := IsLocalization.Away.lift (T.cone.zmodDef_152 u) h_step_hyp_51088
  have h_le_hyp_12318 : ∀ P, ρ₁ (ι (T.cone.zmodDef_152 P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have h_step_hyp_53684 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.MvpolyPolyIdealStruct u) (Submonoid.powers (T.cone.zmodDef_152 u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.MvpolyPolyIdealStruct u) a s)
    rw [map_mul, hy, zero_mul, h_step_hyp_53684, eq_comm, ← map_zero ρ₀] at h
    rw [h_le_hyp_2296 h, IsLocalization.mk'_zero]
  let h_step_hyp_39686 : matrixDef_596 g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.val_fld_4770.symm (T.val_fld_2292 f i))
  let wt : matrixDef_596 g → T.cone.θ ⊕ T.cone.η → WittSubspaceStruct322 g := fun i l => ρ₁ (MatrixLinearNs718.part i (ι (T.cone.zmodDef_152 (X l))))
  let complexAnalyticDef_140 : matrixDef_596 g → T.cone.θ ⊕ T.cone.η → WittSubspaceStruct322 g := fun t l => polynomialRingsDef_1118 g t (T.ρ (X l))
  let MatrixLinearNs1444 : Matrix (matrixDef_596 g) (matrixDef_596 g) (WittSubspaceStruct322 g) := Matrix.of fun i t => complexAnalyticDef_140 t (h_step_hyp_39686 i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * complexAnalyticDef_140 t l = ∑ i, wt i l * MatrixLinearNs1444 i t := by
    intro t l
    have h := sum_eq_lem_14 MatrixLinearNs718 (finrankDef_24 ρ₁ (polynomialRingsDef_1118 g t)) (ι (T.cone.zmodDef_152 (X l)))
    simp only [finrankDef_24, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, h_le_hyp_12318] at h
    exact h
  have matrix_eq_zero_lem_168 : MatrixLinearNs1444.det ≠ 0 := by
    intro h0
    have h_step_hyp_5298 : Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 M (T.val_fld_2292 f s)) = 0 := by
      apply IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
      rw [map_zero, ← h0, Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef, RingHom.map_det]
      congr 1
      ext i t
      simp [MatrixLinearNs1444, complexAnalyticDef_140, h_step_hyp_39686, polynomialRingsDef_1118, T.prop_fld_1262, Arithmetic2.PolynomialRingsNs260.Derivation.core_arithmetic_prop_lem_1504]
    apply h_eq_hyp_7034
    rw [← T.prop_fld_1078, RingHom.mem_ker, T.prop_fld_1040, combinatoricsGraphDef_520, cardDef_72, h_step_hyp_5298]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * MatrixLinearNs1444⁻¹ t i) * complexAnalyticDef_140 t l := by
    intro i
    funext l
    have hinv : MatrixLinearNs1444 * MatrixLinearNs1444⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr matrix_eq_zero_lem_168)
    calc wt i l = ∑ j, wt j l * (MatrixLinearNs1444 * MatrixLinearNs1444⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * MatrixLinearNs1444 j t) * MatrixLinearNs1444⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (mvpolyPolyDef_358 T R U).IsSumEqPred4 (fun l => ι (T.cone.zmodDef_152 (X l)))
      fun l => MatrixLinearNs718.part i (ι (T.cone.zmodDef_152 (X l))) := by
    intro i
    refine schemes_curves_prop_of_inj_lem_30 _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.zmodDef_152 (X l))) = fun l => T.ρ (X l) := funext fun l => h_le_hyp_12318 _
    have e₂ : (ρ₁ ∘ fun l => MatrixLinearNs718.part i (ι (T.cone.zmodDef_152 (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact sum_mem_lem_164 _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.zmodDef_152 (X l))) = x := funext fun l => by simp [hφ]
  have matrix_linear_eq_lem_5150 : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (h_step_hyp_39686 i) * φ (MatrixLinearNs718.part i (ι (T.cone.zmodDef_152 (X l)))) := by
    funext l
    have h := sum_eq_lem_14 MatrixLinearNs718 ψ (ι (T.cone.zmodDef_152 (X l)))
    have h₂ : ∀ l, (mvpolyPolyDef_782 x v (X l)).snd = v l := fun l => by simp [mvpolyPolyDef_782]
    simp only [hψ, schemes_curves_eq_of_mvpoly_poly_lem_60, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine schemes_curves_prop_lem_1264 _ hWx ?_
  rw [matrix_linear_eq_lem_5150]
  refine sum_mem_lem_164 _ _ _ _ fun i _ => ?_
  have := schemes_curves_prop_lem_654 _ φ (hB i)
  rwa [hx'] at this

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs730
