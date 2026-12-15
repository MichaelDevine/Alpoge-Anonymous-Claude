import Proofs.WittSubspace.WittSubspaceNs138DefsMatrix470
import Proofs.WittSubspace.WittSubspaceWeightNs4WeightWittSubspaceLePart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.EffectiveForm
open PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceWeightNs4

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def mvpolyPolyWittDef_8 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : ArtinGaloisNs1088 p ι Ω)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) : MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (mvpolyPolyCoeffDef_38 (m := m) x v)
  else mvpolyPolyDef_1300 T x (matrixDef_470 (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem artin_galois_eq_lem_9436 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω) (q : WittSubspaceNs940.WittMvpolyPolyStruct12 K
    (m + 1) ι) :
    eval (mvpolyPolyCoeffDef_38 x) (mvpolyPolyDef_1300 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1300, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvpolyPolyDef_1300, ev, aeval_X]
    split_ifs <;> simp [mvpolyPolyCoeffDef_38]

omit [Fact p.Prime] in
private theorem artin_galois_prop_lem_1382 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω) (u : ConvexMeasureNs106 fun _ : ι => m + 1) :
    mvpolyPolyDef_1300 (K := K) T x (X u) = if u.1.1 ∈ T then C (mvpolyPolyCoeffDef_38 x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem deriv_eq_zero_lem_28 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω)
    (q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) {w : ConvexMeasureNs106 fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvpolyPolyDef_1300 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1300, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, artin_galois_prop_lem_1382]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem deriv_eq_lem_850 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω)
    (q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) {w : ConvexMeasureNs106 fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvpolyPolyDef_1300 T x q) = mvpolyPolyDef_1300 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1300, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, artin_galois_prop_lem_1382]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem coeff_eq_of_witt_mvpoly_lem_16 {S : Type} [CommRing S] [Algebra K S] {y y' : ArtinGaloisNs1088 p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K y F).coeff j = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K y F) =
      WittVector.truncate (j + 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K y' F) := by
    simp only [WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem deriv_prop_of_witt_mvpoly_lem (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : ConvexMeasureNs106 fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (matrixDef_470 (m := m) ρ i j) = 0 := by
  classical
  set ψ : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →ₐ[K] WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (matrixDef_470 (m := m) ρ i j) = matrixDef_470 (m := m) ρ i j := by
    have e1 : ψ (matrixDef_470 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p
        (fun _ : ι => m + 1) K) (ρ i)) =
        WittSubspaceNs940.wittMvpolyPolyDef_6 p K
            (fun l => WittVector.map ψ.toRingHom (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, matrixDef_470]
    refine coeff_eq_of_witt_mvpoly_lem_16 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem matrix_det_ne_zero_of_witt_mvpoly_lem [CharP K p] [Fintype ι] [Fintype (ConvexMeasureNs106 fun _ : ι => m + 1)]
    [DecidableEq (ConvexMeasureNs106 fun _ : ι => m + 1)] (h_step_hyp_4118 : IsWittMvpolyPolyLtPred16)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : ArtinGaloisNs1088 p ι Ω)
    (h_step_hyp_35400 : IsMvpolyPolyPropPred238 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
      eval (mvpolyPolyCoeffDef_38 x) (pderiv w (mvpolyPolyWittDef_8 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (ConvexMeasureNs106 fun _ : ι => m + 1) =>
    eval (mvpolyPolyCoeffDef_38 x) (pderiv w (mvpolyPolyWittDef_8 T ρ x v)) with hM
  have h_card_hyp_78 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (ConvexMeasureNs106 fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w core_arithmetic_eq_lem_15176
    simp [hM, mvpolyPolyWittDef_8, core_arithmetic_eq_lem_15176, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (ConvexMeasureNs106 fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (matrixDef_470 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w core_arithmetic_eq_lem_15176
    simp only [hM, Matrix.of_apply, mvpolyPolyWittDef_8, ite_eq_right core_arithmetic_eq_lem_15176]
    split_ifs with hw
    · rw [deriv_eq_zero_lem_28 T x _ hw, map_zero]
    · rw [deriv_eq_lem_850 T x _ hw, artin_galois_eq_lem_9436]
  let b : (ConvexMeasureNs106 fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have h_step_hyp_24042 : ∀ v : (ConvexMeasureNs106 fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases core_arithmetic_eq_lem_15176 : v.1.1 ∈ T
    · rw [hT v w core_arithmetic_eq_lem_15176, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w core_arithmetic_eq_lem_15176]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right core_arithmetic_eq_lem_15176, ite_eq_right hw] at hvw
          have := h_step_hyp_24042 v; have := h_step_hyp_24042 w
          omega
        rw [deriv_prop_of_witt_mvpoly_lem ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let complexAnalyticDef_28 : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have h_exists_hyp_344 : complexAnalyticDef_28.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := h_step_hyp_35400.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, complexAnalyticDef_28, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v core_arithmetic_eq_lem_15176
    have h1 := h_step_hyp_24042 v
    have h2 := h_step_hyp_24042 v₀
    simp only [b] at core_arithmetic_eq_lem_15176
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at core_arithmetic_eq_lem_15176 ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have core_arithmetic_eq_lem_15176 : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (core_arithmetic_eq_lem_15176 v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (core_arithmetic_eq_lem_15176 v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (complexAnalyticDef_28.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (core_arithmetic_eq_lem_15176 v).1, ite_eq_right (core_arithmetic_eq_lem_15176 w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (core_arithmetic_eq_lem_15176 ⟨_, hvb⟩).2
      obtain rfl : j' = L := (core_arithmetic_eq_lem_15176 ⟨_, hwb⟩).2
      exact h_step_hyp_4118 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show complexAnalyticDef_28.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix complexAnalyticDef_28 from rfl,
      ← RingHom.map_det]
    exact fun h => h_exists_hyp_344 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem artin_galois_exists_of_witt_mvpoly_lem [CharP K p] [Fintype ι] (h_step_hyp_4118 : IsWittMvpolyPolyLtPred16)
    (h_step_hyp_9402 : IsMvpolyPolyIdealExistsPred68) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : ArtinGaloisNs1088 p ι Ω)
    (h_zmod_eq_hyp_14 : ∀ i ∉ T, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i)) 0)
    (h_step_hyp_35400 : IsMvpolyPolyPropPred238 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := ConvexMeasureNs106 fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := ideal_exists_of_mvpoly_poly_lem_6 (mvpolyPolyWittDef_8 (m := m) T ρ x) (mvpolyPolyCoeffDef_38 x)
    (fun v => by
      unfold mvpolyPolyWittDef_8
      split_ifs with h
      · simp
      · rw [artin_galois_eq_lem_9436, matrixDef_470, coeff_eq_of_witt_mvpoly_lem_4 x (ρ v.1.1) v.2]
        simpa using h_zmod_eq_hyp_14 v.1.1 h v.1.2 v.2)
    (matrix_det_ne_zero_of_witt_mvpoly_lem h_step_hyp_4118 T ρ x h_step_hyp_35400)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (mvpolyPolyCoeffDef_38 (m := m) x v) else X v
  have h_step_hyp_14046 : ∀ q : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι, σ (mvpolyPolyDef_1300 T x q) =
      mvpolyPolyDef_1300 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvpolyPolyDef_1300, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvpolyPolyDef_1300, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have h_step_hyp_26736 : ∀ q, eval (mvpolyPolyCoeffDef_38 x) (σ q) = eval (mvpolyPolyCoeffDef_38 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine h_step_hyp_9402 p m K Ω ι T x hInj G f (σ s₀) (by rwa [h_step_hyp_26736]) ?_
  have h1 := hmul (mvpolyPolyDef_1300 T x f) (by rw [artin_galois_eq_lem_9436, hf])
  have h2 : σ (s₀ * mvpolyPolyDef_1300 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (mvpolyPolyWittDef_8 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, h_step_hyp_14046, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold mvpolyPolyWittDef_8
  split_ifs with h
  · simp [σ, h]
  · rw [h_step_hyp_14046]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem artin_galois_eq_lem_5338 : IsWittSubspaceEqPred18 := by
  intro h_step_hyp_4118 h_step_hyp_9402 h_step_hyp_6276 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J h_zmod_eq_hyp_14 h_step_hyp_35400 hInj h_step_hyp_43010 t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with h_le_hyp_10960
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', WittSubspaceNs940.wittMvpolyPolyDef_6, MvPolynomial.eval_map] using h_zmod_eq_hyp_14 i hi
  have h2 : IsMvpolyPolyPropPred238 T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 det_exists_lem_30 => h_step_hyp_35400.2 v core_arithmetic_eq_lem_15176 fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact h_step_hyp_35400.1 i hi
    · have := det_exists_lem_30 i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, WittSubspaceNs940.wittMvpolyPolyDef_6] using h_step_hyp_43010 i hi k
  obtain ⟨x', h_step_hyp_9506, h_log_hyp_526⟩ := h_step_hyp_6276 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', h_step_hyp_9506, fun f hf => ?_⟩
  obtain ⟨s, hs, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := artin_galois_exists_of_witt_mvpoly_lem h_step_hyp_4118 h_step_hyp_9402 T ρ x h_zmod_eq_hyp_14 h_step_hyp_35400 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealDef_272 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change WittSubspaceWeightNs2 p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [coeff_eq_of_witt_mvpoly_lem_4 x' (ρ i) hj]
    have := h_log_hyp_526 i hi j (by omega)
    convert this using 2
    simp only [ρ', WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : WittSubspaceWeightNs2 p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle polynomial_rings_eq_of_mvpoly_poly_lem_1140
  rw [map_mul] at hmem
  refine WittSubspaceWeightNs2.polynomial_rings_eq_lem_18 ?_ hmem
  rw [witt_subspace_eq_lem_2508 h_step_hyp_9506]
  exact hs

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
