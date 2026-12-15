module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.SchemesCurves.CombinatoricsGraphNs1104DerivSumEq
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceStruct322
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix596
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial TrivSqZeroExt Complex Arithmetic2.PolynomialRingsNs260

namespace CombinatoricsGraphNs1104

variable {g M : ℕ}

def combinatoricsGraphDef_376 (p : absDef_104 g) (t : matrixDef_596 g → ℂ) : combinatoricsGraphDef_64 g →+* DualNumber ℂ where
  toFun F := inl (MatrixLinearNs2920.value_2 p F) + inr (MatrixLinearNs2920.value_2 p (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem combinatorics_graph_eq_lem_6148 (p : absDef_104 g) (t : matrixDef_596 g → ℂ) (F : combinatoricsGraphDef_64 g) :
    (combinatoricsGraphDef_376 p t F).fst = MatrixLinearNs2920.value_2 p F := by
  simp [combinatoricsGraphDef_376]

theorem combinatorics_graph_eq_lem_76 (p : absDef_104 g) (t : matrixDef_596 g → ℂ) (F : combinatoricsGraphDef_64 g) :
    (combinatoricsGraphDef_376 p t F).snd = MatrixLinearNs2920.value_2 p (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) t F) := by
  simp [combinatoricsGraphDef_376]

theorem combinatorics_graph_eq_lem_1782 (p : absDef_104 g) (c : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) :
    MatrixLinearNs2920.value_2 p (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M c)) =
      t.elim (matrixDef_668 M (matrixDef_182 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * matrixDef_900 {q.1.1, q.1.2} M (matrixDef_182 p.1) 0 c := by
  rw [matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608]
  cases t with
  | none =>
    rw [combinatorics_graph_eq_zero_lem_424, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show matrixDef_900 0 M (matrixDef_182 p.1) 0 c = matrixDef_668 M (matrixDef_182 p.1) c
    rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
  | some q =>
    rw [combinatorics_graph_eq_lem_2270, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * matrixDef_900 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_182 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * matrixDef_900 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_182 p.1) 0 c
    ring

end CombinatoricsGraphNs1104

open CombinatoricsGraphNs1104 in
public theorem polynomial_rings_eq_lem_4200 : CombinatoricsGraphNs1104 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, h_step_hyp_40588⟩
  obtain ⟨p₀, h_step_hyp_10210, h_step_hyp_47384⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ κ
  have hθ : ∀ c, MatrixLinearNs2920.value_2 p₀ (matrixSumMatrixDef_10 M c) = κ * matrixDef_668 M τ c := fun c => by
    rw [← h_step_hyp_10210, ← h_step_hyp_47384]
    exact combinatorics_graph_eq_lem_210 M c p₀
  obtain ⟨h_step_hyp_54198, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, h_step_hyp_57070⟩ := T.core_arithmetic_eq_lem_5708 τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.prop_fld_2070 α₀
  have h_step_hyp_41374 : aeval (T.cone.matrixDef_458 T.val_fld_4770 T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.prop_fld_122 k
  have matrix_linear_mem_lem_1702 : ∀ σ, ((IsProdIffPred4 M σ).1 : combinatoricsGraphDef_64 g) = ∏ s, matrixSumMatrixDef_10 M (σ s) := fun σ => by
    simp [IsProdIffPred4]
  obtain ⟨CoreArithmeticNs1482, h_step_hyp_50440⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.val_fld_4770.symm (σ s))) := ⟨_, rfl⟩
  have h_step_hyp_16504 : T.ρ CoreArithmeticNs1482 = T.ρ (T.ch k) := by
    rw [hn, h_step_hyp_50440, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, matrix_linear_mem_lem_1702, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.prop_fld_1262, Equiv.apply_symm_apply]
  have h_mem_hyp_2954 : T.ch k - CoreArithmeticNs1482 ∈ T.cone.I := by
    rw [← T.prop_fld_1078, RingHom.mem_ker, map_sub, h_step_hyp_16504, sub_self]
  have h_mem_hyp_1110 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.val_fld_4770.symm (σ s))) := by
    intro y hy
    have h := hy _ h_mem_hyp_2954
    rw [map_sub, sub_eq_zero] at h
    rw [h, h_step_hyp_50440]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, matrixDef_668 M τ (σ s)) ≠ 0 := by
    rw [h_mem_hyp_1110 _ h_step_hyp_54198] at h_step_hyp_41374
    simpa [Cone.matrixDef_458, Cone.matrixDef_90] using h_step_hyp_41374
  obtain ⟨h, h_step_hyp_46598⟩ : ∃ h : combinatoricsGraphDef_64 g, h = ∑ σ, (n σ : combinatoricsGraphDef_64 g) * ∏ s, matrixSumMatrixDef_10 M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) h = T.ρ (T.ch k) := by
    rw [hn, h_step_hyp_46598, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, matrix_linear_mem_lem_1702]
  have h_step_hyp_46954 : MatrixLinearNs2920.value_2 p₀ h =
      κ ^ Fintype.card (CoreArithmeticNs3768 g 2) * ∑ σ, (n σ : ℂ) * ∏ s, matrixDef_668 M τ (σ s) := by
    rw [h_step_hyp_46598, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have h_ne_zero_hyp_776 : MatrixLinearNs2920.value_2 p₀ h ≠ 0 := by
    rw [h_step_hyp_46954]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), T.ρ G * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) h ^ m =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.artin_galois_mem_of_ideal_prime_lem_22 G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, h_step_hyp_60184⟩ := mvpoly_poly_eq_lem_1950 T.ρ h hρ (MatrixLinearNs2920.value_2 p₀).toRingHom
    (isUnit_iff_ne_zero.2 h_ne_zero_hyp_776)
  have h_step_hyp_28076 : ∀ G F, T.ρ G = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F → Φ₀ G = MatrixLinearNs2920.value_2 p₀ F := by
    intro G F hG
    simpa using h_step_hyp_60184 G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have h_step_hyp_58126 : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [h_step_hyp_58126])
    exact RingHom.congr_fun h1 G
  have h_lt_hyp_894 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.prop_fld_1078]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, h_step_hyp_28076 G 0 (by rw [h_lt_hyp_894 G hG, map_zero]), map_zero]
  have h_step_hyp_17298 : ∀ a, x (Sum.inl a) = κ * matrixDef_668 M τ (T.val_fld_4770 a) := fun a => by
    rw [h_step_hyp_58126, h_step_hyp_28076 _ _ (T.prop_fld_1262 a), hθ]
  have h_step_hyp_33302 : aeval x T.root = matrixLinearDef_1310 M := by
    rw [hx, h_step_hyp_28076 _ (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M))
      (by rw [T.prop_fld_2170, IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ (T.val_fld_2292 f) := by
    intro f
    rw [hx, h_step_hyp_28076 _ ((T.c : combinatoricsGraphDef_64 g) * combinatoricsGraphDef_520 M (T.val_fld_2292 f)) (by rw [T.prop_fld_1040, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show MatrixLinearNs2920.value_2 p₀ (combinatoricsGraphDef_520 M (T.val_fld_2292 f)) =
        p₀.1 none ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M (matrixDef_182 p₀.1) (T.val_fld_2292 f) from
      combinatorics_graph_eq_lem_4014 M (T.val_fld_2292 f) p₀, h_step_hyp_10210, h_step_hyp_47384]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDetMatrixDef_14 M τ E := by
    intro E
    rw [hx, h_step_hyp_28076 _ ((T.c : combinatoricsGraphDef_64 g) * matrixDetDef_70 M E) (by rw [T.prop_fld_230, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show MatrixLinearNs2920.value_2 p₀ (matrixDetDef_70 M E) =
        p₀.1 none ^ (g + 2) * matrixDetMatrixDef_14 M (matrixDef_182 p₀.1) E from combinatorics_graph_eq_lem_3500 M E p₀,
      h_step_hyp_10210, h_step_hyp_47384]
    ring
  have hJ₀ : matrixDetMatrixDef_8 M τ (T.val_fld_2292 f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [h_step_hyp_57070 f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.artin_galois_lt_lem_414.ne'
  have h_step_hyp_49882 : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have h_eq_hyp_3386 : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) h_step_hyp_40588
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, h_step_hyp_28076 _ h hh.symm]
    exact h_ne_zero_hyp_776
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.val_fld_3970.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.matrix_linear_iff_of_submodule_lem_22 k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN h_eq_hyp_3386) h_step_hyp_49882) (by simpa only [map_mul] using h1)
  have h_sum_hyp_218 : ∀ t : matrixDef_596 g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, WittSubspaceLawsNs2.ConvexMeasureConeNs6 T.cone x V ∧
      ∀ a, V (Sum.inl a) = MatrixLinearNs2920.value_2 p₀
        (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (T.val_fld_4770 a))) := by
    intro t
    have hu : IsUnit (combinatoricsGraphDef_376 p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, combinatorics_graph_eq_lem_6148]
      exact isUnit_iff_ne_zero.2 h_ne_zero_hyp_776
    obtain ⟨Φ, hΦ⟩ := mvpoly_poly_eq_lem_1950 T.ρ h hρ (combinatoricsGraphDef_376 p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := h_step_hyp_60184 G m F hF
      rw [fst_mul, fst_pow, combinatorics_graph_eq_lem_6148, combinatorics_graph_eq_lem_6148] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m h_ne_zero_hyp_776) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have h_step_hyp_5536 : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← deriv_sum_eq_of_mvpoly_poly_lem_108]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [h_step_hyp_58126, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [h_lt_hyp_894 G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, h_step_hyp_5536] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.prop_fld_1262 a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, combinatorics_graph_eq_lem_76]
  choose V h_ne_hyp_236 h_step_hyp_39466 using h_sum_hyp_218
  let φ : Option (matrixDef_580 g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.val_fld_4770.symm (T.val_fld_2292 f₀ s))
  let A : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = MatrixLinearNs2920.value_2 p₀ (MatrixLinearNs2920.matrixDetDerivDef fun s => matrixSumMatrixDef_10 M (T.val_fld_2292 f₀ s)) := by
      rw [MatrixLinearNs2920.matrixDetDerivDef, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, h_step_hyp_39466]
    have h2 := combinatorics_graph_eq_lem_4014 M (T.val_fld_2292 f₀) p₀
    change MatrixLinearNs2920.value_2 p₀ (combinatoricsGraphDef_520 M (T.val_fld_2292 f₀)) = _ at h2
    rw [h_step_hyp_10210, h_step_hyp_47384, combinatoricsGraphDef_520, cardDef_72, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have h_step_hyp_44304 : T.cone.W f₀ ∉ T.cone.I := fun hmem => h_step_hyp_49882 (hxI _ hmem)
  let MatrixLinearNs718 := T.schemesCurvesDef_726 T.N₀ dvd_rfl k f₀ h_step_hyp_44304
  refine ⟨x, hxI, h_step_hyp_17298, h_step_hyp_33302, hxW, hxD, hΔ, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  let y : Option (matrixDef_580 g) → ℂ := fun s => v (φ s)
  let cf : Option (matrixDef_580 g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : WittSubspaceLawsNs2.ConvexMeasureConeNs6 T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, core_arithmetic_eq_lem_15176 G hG]
    simp [h_ne_hyp_236 _ G hG]
  have h_step_hyp_34548 : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have h_step_hyp_42620 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun h_step_hyp_34548 s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := schemes_curves_eq_zero_of_mvpoly_poly_lem_14 x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN h_step_hyp_49882 φ MatrixLinearNs718 h_step_hyp_42620
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • matrixDef_632 q,
    sum_prop_lem_98 _, fun a => ?_⟩
  have hsum := sum_eq_lem_1208 (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => matrixDef_900 {j, k} M τ 0 (T.val_fld_4770 a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, h_step_hyp_17298]
  simp only [h_step_hyp_39466, combinatorics_graph_eq_lem_1782, Option.elim_none, Option.elim_some, h_step_hyp_10210, h_step_hyp_47384]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
