import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Cone MatrixLinearNs110 Genus Arithmetic2.Hyperbolic

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev IsArtinGaloisLePred118 {R : Subalgebra ℚ K} (φ : PolynomialRingsNs1702 R) : R →ₐ[ℚ] ℂ := φ

private def core_arithmetic_prop_of_inj_lem {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : PolynomialRingsNs1702 R') : R →+* ℂ :=
  ((IsArtinGaloisLePred118 φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma polynomial_rings_eq_lem_4206 {R : Subalgebra ℚ K} (φ : PolynomialRingsNs1702 R) {a : K} (h : a ∈ R) : φ.val a = IsArtinGaloisLePred118 φ ⟨a, h⟩ := by
  simp only [PolynomialRingsNs1702.val, h, ↓reduceDIte]

private lemma inj_eq_lem_10 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : PolynomialRingsNs1702 R') (a : R) :
    core_arithmetic_prop_of_inj_lem hle φ a = φ.val (a : K) := by
  rw [polynomial_rings_eq_lem_4206 φ (hle a.2)]
  rfl

private lemma polynomial_rings_ne_zero_lem_4 {R : Subalgebra ℚ K} (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (IsArtinGaloisLePred118 φ) e
  rw [map_mul, map_one, ← polynomial_rings_eq_lem_4206 φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma polynomial_rings_mem_lem_6 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => IsArtinGaloisLePred118 φ (y p) := funext fun p => polynomial_rings_eq_lem_4206 φ (hx p)
  have zmodDef_48 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [zmodDef_48 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [zmodDef_48, zmodDef_48]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [polynomial_rings_eq_lem_4206 φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [zmodDef_48])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (IsArtinGaloisLePred118 φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma mvpoly_poly_eq_lem_500 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : PolynomialRingsNs1702 R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [polynomial_rings_mem_lem_6 x hx r s hs, polynomial_rings_mem_lem_6 x hx r s hs, funext h]

end Points

private lemma convex_measure_prop_lem_304 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma core_arithmetic_eq_lem_10510 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {β β' : X → ℝ} (h : U.EffectiveForm β)
    (hle : U.Le β β') : U.EffectiveForm β' := by
  obtain ⟨k, hk, f, ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma witt_subspace_le_lem_176 {Q : System} (hQ : Q.CoreArithmeticNs134) (c : ℕ) : 0 < Q.artinGaloisDef_40 c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma val_eq_lem_108 {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : SchemesCurvesNs12 R g n) (ρ : R →+* R')
    (q : WittSubspaceNs16 n) : (M.map ρ).wittSubspaceDef_20 q = ρ (M.wittSubspaceDef_20 q) := by
  rcases q with q | q <;> rfl

private lemma matrix_linear_prop_lem_74 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct34) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : SchemesCurvesNs12 R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.IsForm S) (ρ : R →+* R') : (M.map ρ).IsForm S := by
  refine ⟨⟨BaseChange.artin_galois_prop_lem_444 ρ h.1.1, fun j w hw => ?_, BaseChange.coeff_eq_zero_lem_128 ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((witt_subspace_eq_of_mvpoly_poly_lem_350 R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma artin_galois_eq_lem_3442 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct34) (table : MatrixLinearNs28) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → WittSubspaceNs16 n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : ArtinGaloisNs138 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.IsWittSubspacePropPred52 x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : SchemesCurvesNs12 R g n, M.IsForm S₀ ∧ M.wittSubspaceDef_20 ∘ co = x' := by
  obtain ⟨M, hM, h_step_hyp_480⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := val_eq_lem_108 R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, h_step_hyp_8892, mvpoly_poly_coeff_eq_lem_106⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.wittSubspaceDef_20 (co p) = (M.wittSubspaceDef_20 ∘ co) p from rfl, h_step_hyp_480, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact matrix_linear_prop_lem_74 witt_subspace_eq_of_mvpoly_poly_lem_350 hg h_step_hyp_8892 e
  · have := congrArg (fun E : SchemesCurvesNs12 K g n => E.wittSubspaceDef_20 (co p)) mvpoly_poly_coeff_eq_lem_106
    simp only [artin_galois_eq_lem_9782] at this
    rw [show M.wittSubspaceDef_20 (co p) = (M.wittSubspaceDef_20 ∘ co) p from rfl, h_step_hyp_480, ← hx' p] at this
    rw [Function.comp_apply, artin_galois_eq_lem_9782]
    exact this

section PolynomialRingsStruct260
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma tensor_liouville_lt_lem_26 (φ : PolynomialRingsNs1702 R) {len : ℕ} (v : Fin len → K) (core_arithmetic_eq_lem_15176 : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (coeff_ne_zero_of_val_lem : ∃ l, v l ≠ 0) : 0 < matrixNormSumDef (φ.suppCoeffDef v) := by
  obtain ⟨l, hl⟩ := coeff_ne_zero_of_val_lem
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (polynomial_rings_ne_zero_lem_4 φ hl (core_arithmetic_eq_lem_15176 l).1 (core_arithmetic_eq_lem_15176 l).2)) 2⟩

private lemma artin_galois_prop_lem_3070 (hU : PolynomialRingsStruct86 U ξ D) (P : ConvexMeasureNs12 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (coeff_ne_zero_of_val_lem : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.MatrixLinearNs220 (P.ncard_supp_eq_zero_of_lin_indep_lem i) :=
  ⟨P.len, fun l => PolynomialRingsNs1702.val (P.w i l), fun l => hU.matrix_linear_prop_of_norm_lem_16 _ (hw i l).1,
    fun φ _ => ⟨tensor_liouville_lt_lem_26 φ (P.w i) (hw i) (coeff_ne_zero_of_val_lem i), rfl⟩⟩

private lemma log_sum_mem_lem_34 (hU : PolynomialRingsStruct86 U ξ D) (P : ConvexMeasureNs12 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (coeff_ne_zero_of_val_lem : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, Dominates ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.polynomial_rings_prop_of_finrank_lem (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := tensor_liouville_lt_lem_26 φ (P.w 2) (hw 2) (coeff_ne_zero_of_val_lem 2)
  have h3 := tensor_liouville_lt_lem_26 φ (P.w 3) (hw 3) (coeff_ne_zero_of_val_lem 3)
  have hle : matrixNormSumDef (φ.suppCoeffDef (P.w 3)) ≤ (∑ l, B l) * matrixNormSumDef (φ.suppCoeffDef (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, ConvexMeasureNs12.θ, Pi.sub_apply, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end PolynomialRingsStruct260

private lemma artin_galois_eq_zero_lem_6 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  unfold PolynomialRingsNs1702.val
  split_ifs
  · exact map_zero (IsArtinGaloisLePred118 φ)
  · rfl

private lemma artin_galois_eq_zero_lem_8 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : PolynomialRingsNs1702 R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [PolynomialRingsNs1702.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (IsArtinGaloisLePred118 φ) ⟨a, ha⟩ k

private lemma artin_galois_prop_lem_1294 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → WittSubspaceNs16 n}
    {cell : Fin Q.r → Finset ℕ} (hD : ArtinGaloisNs138 g n S₀ Q co cell) {R : Type} [CommRing R] {M : SchemesCurvesNs12 R g n}
    (hM : M.IsForm S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 (ρ ∘ M.wittSubspaceDef_20 ∘ co)) : (M.map ρ).CoreArithmeticNs1634 := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := matrix_linear_exists_lem_288.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.wittSubspaceDef_20 ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.wittSubspaceDef_20 ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma artin_galois_prop_lem_336 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → WittSubspaceNs16 n}
    {cell : Fin Q.r → Finset ℕ} (hD : ArtinGaloisNs138 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : SchemesCurvesNs12 R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.wittSubspaceDef_20 (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (core_arithmetic_eq_lem_15176 : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (h_mem_hyp_3984 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (coeff_ne_zero_of_val_lem : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : PolynomialRingsNs1702 R', Real.log (matrixNormSumDef (φ.suppCoeffDef v)) ≤ Real.log (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (matrixLinearDef_1230 g n).filter (fun q => 0 < q.mvpolyPolyIdealDef),
      0 ≤ ‖(M.map (core_arithmetic_prop_of_inj_lem hle φ)).wittSubspaceDef_20 q‖ ^ (2 * (small g / q.mvpolyPolyIdealDef.toNat)) := fun _ _ => by positivity
  have h_abs_hyp_36 : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, artin_galois_eq_zero_lem_6, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := core_arithmetic_eq_lem_15176 ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (matrixLinearDef_1230 g n).filter (fun q => 0 < q.mvpolyPolyIdealDef) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (matrixLinearDef_1230 g n : Set (WittSubspaceNs16 n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (core_arithmetic_prop_of_inj_lem hle φ)).wittSubspaceDef_20 (co p) = φ.val (x p) := by
      rw [artin_galois_eq_lem_9782, ← hC p, ← inj_eq_lem_10 hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.wittSubspaceDef_20 (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [artin_galois_eq_zero_lem_8 φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.matrix_linear_le_lem_2140.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := coeff_ne_zero_of_val_lem
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := polynomial_rings_ne_zero_lem_4 φ hl₀ (h_mem_hyp_3984 l₀).1 (h_mem_hyp_3984 l₀).2
    positivity
  have h_step_hyp_41780 : matrixNormSumDef (φ.suppCoeffDef v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have h_val_hyp_138 : ‖φ.val (v l₀)‖ ^ 2 ≤ matrixNormSumDef (φ.suppCoeffDef v) := by
    rw [h_step_hyp_41780]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have h_sum_hyp_116 : matrixNormSumDef (φ.suppCoeffDef v) ≤ len * (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 := by
    rw [h_step_hyp_41780]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 :=
          Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
      _ = len * (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 := by simp
  have hM : 0 < (M.map (core_arithmetic_prop_of_inj_lem hle φ)).mass_2 := lt_of_lt_of_le hpos (h_abs_hyp_36 l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos h_val_hyp_138) h_sum_hyp_116

theorem artin_galois_eq_lem_6300 : IsCoreArithmeticEqPred2212 := by
  intro core_arithmetic_eq_lem_11594 witt_subspace_eq_of_mvpoly_poly_lem_350 table h_step_hyp_21836 core_arithmetic_prop_lem_212 artin_galois_prop_lem_2850 tower ArtinGaloisNs1444 g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.CoreArithmeticNs134 := h_step_hyp_21836 g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, h_step_hyp_45850, hx', h_step_hyp_31196, h_step_hyp_21354⟩ := core_arithmetic_prop_lem_212 Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, h_step_hyp_28610⟩ := artin_galois_eq_lem_3442 witt_subspace_eq_of_mvpoly_poly_lem_350 table hg hD x hx R x' hx'
  have hm := witt_subspace_le_lem_176 hQ c
  let P : ConvexMeasureNs12 K := ⟨len, fun i l => (w i l : K), Q.artinGaloisDef_40 c⟩
  have hRK := h_step_hyp_31196 K R.val.toRingHom
  have coeff_ne_zero_of_val_lem : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, Dominates ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, h_step_hyp_21354, fun O _ => ?_⟩
  swap
  · have h_step_hyp_21180 := ((h_step_hyp_31196 L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at h_step_hyp_21180
    exact ⟨fun a ha => (h_step_hyp_21180.1 a).1 ha, fun hg => h_step_hyp_21180.2.1 hg⟩
  classical
  have hu := val_eq_lem_108 R g
  have : Countable R := convex_measure_prop_lem_304 h_step_hyp_45850
  have h_step_hyp_42022 : CoreArithmeticClosureNs Q (M.wittSubspaceDef_20 ∘ co) w (Q.artinGaloisDef_40 c) := h_step_hyp_28610 ▸ h_step_hyp_31196
  have hsmooth : M.Smooth2 := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (artin_galois_prop_lem_1294 hD hMf hu ρ (h_step_hyp_42022 L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (artin_galois_prop_lem_1294 hD hMf hu ρ (h_step_hyp_42022 _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, infPlaceFinPlaceDiscrDef, h_step_hyp_6498⟩ := tower g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := h_step_hyp_45850
  refine ⟨hm, coeff_ne_zero_of_val_lem, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.EffectiveForm.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR h_step_hyp_28538 => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have zmodDef_48 : ∀ a : R, (fun φ => core_arithmetic_prop_of_inj_lem hle φ a) = PolynomialRingsNs1702.val (a : K) :=
    fun a => funext fun φ => inj_eq_lem_10 hle φ a
  have absDef_164 : ∀ a : R, U.MatrixLinearNs1264 fun φ => core_arithmetic_prop_of_inj_lem hle φ a := fun a => by
    rw [zmodDef_48]; exact hU.matrix_linear_prop_of_norm_lem_16 _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have h_eq_hyp_3838 := artin_galois_prop_lem_2850 g n S₀ Q co cell hg hD R M len (Q.artinGaloisDef_40 c) k w (PolynomialRingsNs1702 R') U (core_arithmetic_prop_of_inj_lem hle) hMf hm
    h_step_hyp_42022 hU.core_arithmetic_prop_lem_162.1 absDef_164
  have hwt : ∀ i, mvpolyPolyIdealDef (core_arithmetic_prop_of_inj_lem hle) (w i) = P.ncard_supp_eq_zero_of_lin_indep_lem i := fun i => funext fun φ => by
    simp only [mvpolyPolyIdealDef, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem, inj_eq_lem_10]
    rfl
  have hψ : ((Q.artinGaloisDef_40 c : ℝ)⁻¹ • (mvpolyPolyIdealDef (core_arithmetic_prop_of_inj_lem hle) (w 0) - mvpolyPolyIdealDef (core_arithmetic_prop_of_inj_lem hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : mvpolyPolyIdealDef (core_arithmetic_prop_of_inj_lem hle) (w 2) - mvpolyPolyIdealDef (core_arithmetic_prop_of_inj_lem hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at h_eq_hyp_3838
  have hcont : ∀ a : R, Continuous fun φ => core_arithmetic_prop_of_inj_lem hle φ a := fun a => by
    rw [zmodDef_48]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : PolynomialRingsNs1702 R') (s : K) => φ.val s))
  have hh : ∀ φ, core_arithmetic_prop_of_inj_lem hle φ h ≠ 0 := fun φ => by
    rw [inj_eq_lem_10]
    exact polynomial_rings_ne_zero_lem_4 φ (fun h' => infPlaceFinPlaceDiscrDef (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, h_step_hyp_53306, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_6498 k (PolynomialRingsNs1702 R') U (core_arithmetic_prop_of_inj_lem hle) P.ψ P.θ hcont hh hU.core_arithmetic_prop_lem_162 absDef_164 h_eq_hyp_3838
  have h_mem_hyp_1108 : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := h_step_hyp_28538
  have h_supp_mem_hyp_54 := artin_galois_prop_lem_3070 hU P h_mem_hyp_1108 coeff_ne_zero_of_val_lem
  have h_step_hyp_16520 : U.ConvexMeasureAlgebraNs P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (h_supp_mem_hyp_54 0)) (Submodule.subset_span (h_supp_mem_hyp_54 1)))
  have h_step_hyp_57798 : U.ConvexMeasureAlgebraNs P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (h_supp_mem_hyp_54 2)) (Submodule.subset_span (h_supp_mem_hyp_54 3))
  have sumDef_264 : ∀ φ, (M.map (core_arithmetic_prop_of_inj_lem hle φ)).IsForm S₀ ∧ IsIntegrallyClosed (M.map (core_arithmetic_prop_of_inj_lem hle φ)).ring :=
    fun φ => ⟨matrix_linear_prop_lem_74 witt_subspace_eq_of_mvpoly_poly_lem_350 hg hMf _, (artin_galois_prop_lem_1294 hD hMf hu _ (h_step_hyp_42022 ℂ (core_arithmetic_prop_of_inj_lem hle φ)).1).1⟩
  have h_step_hyp_40776 : ∀ q, U.MatrixLinearNs1264 fun φ => (M.map (core_arithmetic_prop_of_inj_lem hle φ)).wittSubspaceDef_20 q := fun q => by
    simp only [artin_galois_eq_lem_9782]; exact absDef_164 (M.wittSubspaceDef_20 q)
  refine ⟨⟨A, h_step_hyp_53306, diff_det_eq_of_matrix_lem_6⟩, ?_, ?_⟩
  · intro Y _ V ι hV h_step_hyp_53436 h_card_le_hyp_324 h_step_hyp_14280 h_step_hyp_39466
    have hb := core_arithmetic_eq_lem_11594.bounded k (PolynomialRingsNs1702 R') Y U V ι A P.ψ P.θ hU.core_arithmetic_prop_lem_162.1 hV.1 h_step_hyp_53436 h_card_le_hyp_324 h_step_hyp_14280 h_step_hyp_16520 h_step_hyp_57798
      (log_sum_mem_lem_34 hU P h_mem_hyp_1108 coeff_ne_zero_of_val_lem hdom) h_step_hyp_53306 diff_det_eq_of_matrix_lem_6 h_step_hyp_39466
    have h_step_hyp_44144 := (core_arithmetic_eq_lem_11594.core_arithmetic_prop_of_finrank_compact_lem k (PolynomialRingsNs1702 R') U hU.core_arithmetic_prop_lem_162.1).2 1 Y V ι hV.1 h_step_hyp_53436 h_card_le_hyp_324 h_step_hyp_14280
    obtain ⟨E, hE⟩ := (ArtinGaloisNs1444 g n 1 S₀ Y V (fun y => M.map (core_arithmetic_prop_of_inj_lem hle (ι y))) (P.ψ ∘ ι) hg hV
      (h_step_hyp_44144.2.2.2 _ h_step_hyp_16520) (fun q => h_step_hyp_44144.2.1 _ (h_step_hyp_40776 q)) (fun y _ => sumDef_264 (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_step_hyp_30152, -⟩ := (h_eq_hyp_3838 (ι ∘ σ) (h_step_hyp_44144.1 σ hσ)).1
        exact ⟨N, e, C', hC', h_step_hyp_30152⟩)).2 rfl hb.1 hb.2
    have h_step_hyp_12814 : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have h_step_hyp_10212 : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.wittSubspaceDef_20 (co p) := fun y hy p => by
      rw [← hE y hy, artin_galois_eq_lem_9782, inj_eq_lem_10, ← hx' p, ← h_step_hyp_28610]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [PolynomialRingsNs1702.suppCoeffDef, hrs]
      exact mvpoly_poly_eq_lem_500 x h_step_hyp_12814 (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [h_step_hyp_10212 y hy, h_step_hyp_10212 y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (ArtinGaloisNs1444 g n k S₀ (PolynomialRingsNs1702 R') U (fun φ => M.map (core_arithmetic_prop_of_inj_lem hle φ)) P.ψ hg hU.core_arithmetic_prop_lem_162 h_step_hyp_16520 h_step_hyp_40776
      (fun φ _ => sumDef_264 φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_step_hyp_30152, -⟩ := (h_eq_hyp_3838 σ hσ).1
        exact ⟨N, e, C', hC', h_step_hyp_30152⟩)).1 ε hε
    obtain ⟨B, hB⟩ := artin_galois_prop_lem_336 hD hle M x (fun p => by rw [← hx' p, ← h_step_hyp_28610]; rfl) (P.w 4) h_step_hyp_21354 (h_mem_hyp_1108 4)
      (coeff_ne_zero_of_val_lem 4)
    refine core_arithmetic_eq_lem_10510 hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.matrix_linear_le_lem_2140.2, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem]
    push_cast
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
