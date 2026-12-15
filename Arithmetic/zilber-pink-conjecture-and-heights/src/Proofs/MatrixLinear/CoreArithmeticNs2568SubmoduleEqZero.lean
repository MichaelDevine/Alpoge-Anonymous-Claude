import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.MatrixLinear.CoreArithmeticNs2568GenMatrixLe124

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)

section val_fld_5210
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]

theorem submodule_eq_zero_of_det_lem (hk : (matrix_linear_mem_lem_2370 L K).det ≠ 0) {M : CoreArithmeticNs1920 n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (IsPolynomialRingsEqPred490 n K) := Submodule.span K (Set.range fun p : IsPolynomialRingsEqPred490 n K × IsPolynomialRingsEqPred490 n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, h_nat_deg_hyp_6⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
    let w : IsPolynomialRingsEqPred490 n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : IsPolynomialRingsEqPred490 n K := (matrix_linear_mem_lem_2370 L K)⁻¹ *ᵥ w
    have hka : matrix_linear_mem_lem_2370 L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ v = f v := fun v => by
      rw [PureShimura.L.matrix_linear_eq_lem_2948, hfw, dotProduct_comm, hka]
    have h_step_hyp_7524 : ∀ x y, a ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact h_nat_deg_hyp_6 (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura.L.matrix_eq_lem_1636 (L := L) x a (Pi.single i 1)
      rw [h_step_hyp_7524, neg_zero, PureShimura.L.matrix_linear_eq_lem_2948] at this
      simpa [single_dotProduct] using this
    have h_step_hyp_30428 : ad L K a = 0 := matrix_le_lem_124 fun y => by rw [PureShimura.L.matrix_eq_lem_1910, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura.L.matrix_linear_eq_lem_12614 (L := L) (Pi.single i 1) a
      rw [h_step_hyp_30428, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply core_arithmetic_eq_zero_lem_46
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply matrix_le_lem_124
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem matrix_linear_eq_of_det_lem_2 (hk : (matrix_linear_mem_lem_2370 L K).det ≠ 0) {z z' : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) (hz' : z' ∈ cen L K) :
    z * z' = z' * z := by
  have deriv_card_coeff_prop_lem : ∀ x, z * ad L K x = ad L K x * z := hz
  have h_ne_zero_hyp_748 : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := submodule_eq_zero_of_det_lem hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← matrix_linear_eq_lem_8740 hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, deriv_card_coeff_prop_lem, ← mulVec_mulVec]
    have matrix_linear_eq_lem_9940 : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, deriv_card_coeff_prop_lem, ← mulVec_mulVec]
    have matrix_linear_eq_lem_662 : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← matrix_linear_eq_lem_8740 hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, sub_self]
  exact sub_eq_zero.1 this

theorem matrix_linear_iff_lem_102 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [matrix_linear_iff_lem_352, matrix_linear_iff_lem_352, PureShimura.L.matrix_linear_eq_lem_11984, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem matrix_linear_mem_lem_190 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) : MatrixLinearNs2588 L c (-h) := by
  unfold MatrixLinearNs2588 at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (matrix_linear_iff_lem_102.2 (by simpa using hy))

variable [CharZero K]
theorem matrix_linear_eq_lem_974 {N P : CoreArithmeticNs1920 n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : CoreArithmeticNs1920 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem matrix_linear_eq_lem_9282 {N P : CoreArithmeticNs1920 n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : CoreArithmeticNs1920 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem matrix_linear_mem_of_submodule_lem_190 {A p : CoreArithmeticNs1920 n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (IsPolynomialRingsEqPred490 n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end val_fld_5210

section h_step_hyp_41948
variable {R : Type} [Ring R]
theorem matrix_linear_eq_lem_7144 {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem matrix_linear_eq_lem_12984 {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem matrix_linear_eq_lem_6860 {g e z : R} (h_mem_hyp_4080 : z * g = g * z) (h_step_hyp_40174 : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) h_mem_hyp_4080 * e + g * h_step_hyp_40174 - h_step_hyp_40174
end h_step_hyp_41948

section h_step_hyp_31758
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_iff_lem_82 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem matrix_linear_eq_zero_lem_1358 : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [matrix_iff_lem_82] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem matrix_linear_eq_zero_lem_1044 : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [matrix_iff_lem_82] at ha
  refine (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 a ha).2 (matrix_le_lem_124 fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem matrix_linear_eq_zero_lem_1002 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem matrix_linear_eq_zero_lem_72 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← matrix_linear_eq_zero_lem_1002 d hy]
    exact matrix_linear_eq_lem_8740 d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem matrix_linear_eq_lem_5388 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} {g : PolynomialRingsNs2040 n l} (hy : d.e *ᵥ y = y) (hg : WittSubspaceNs304 L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨matrix_linear_eq_lem_974 hg.1 (matrix_linear_eq_zero_lem_72 d hy).1, matrix_linear_eq_lem_9282 hg.1 (matrix_linear_eq_zero_lem_72 d hy).2⟩

theorem matrix_linear_eq_lem_11302 (s : List (PolynomialRingsNs2040 n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem matrix_linear_eq_lem_12626 {c' : ℕ} {h : IsPolynomialRingsEqPred490 n ℚ_[l]} {r : ℝ} {u : PolynomialRingsNs2040 n l}
    (hu : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact matrix_linear_eq_lem_11302 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact matrix_linear_eq_lem_5388 d ((matrix_iff_lem_82 d).1 (Submodule.mem_inf.1 hy).1) hex

theorem matrix_linear_eq_lem_5280 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} {g g' : PolynomialRingsNs2040 n l} (h1 : WittSubspaceNs304 L y g) (h2 : WittSubspaceNs304 L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem matrix_linear_eq_lem_260 (hconj : ∀ y g (k : PolynomialRingsNs2040 n l), WittSubspaceNs304 L y g → MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : IsPolynomialRingsEqPred490 n ℚ_[l]} {r : ℝ} {u : PolynomialRingsNs2040 n l}
    (hu : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (matrix_linear_mem_lem_2432 d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have h_step_hyp_14074 : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (matrix_iff_lem_82 d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := matrix_linear_eq_lem_5280 h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => h_step_hyp_14074 x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [h_step_hyp_14074 g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end h_step_hyp_31758

section val_fld_162
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K}

theorem matrix_linear_eq_lem_12356 {M : CoreArithmeticNs1920 n K} {ε : ℝ} (h : MatrixLinearNs2280 v ε (M - 1)) (hε : ε ≤ 1) : MatrixLinearNs2280 v 1 M := by
  have := MatrixLinearNs2280.add (matrix_linear_le_of_matrix_lem_22 h hε) (mvpoly_poly_matrix_le_lem_16 (v := v))
  simpa using this

theorem matrix_linear_prop_lem_1368 {A B : CoreArithmeticNs1920 n K} {ε ε' : ℝ} (hA : MatrixLinearNs2280 v 1 A) (hB : MatrixLinearNs2280 v ε (B - 1)) (hA' : MatrixLinearNs2280 v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : MatrixLinearNs2280 v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact MatrixLinearNs2280.add (matrix_linear_le_of_matrix_lem_22 (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (matrix_linear_le_of_matrix_lem_22 hA' (le_max_right _ _))

theorem abs_eq_lem_1364 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) : MatrixLinearNs2280 v |r| (g.1 - 1) ∧ MatrixLinearNs2280 v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem matrix_linear_mem_of_abs_lem_12 {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : MatrixLinearNs2280 v 1 g.1) (h2 : MatrixLinearNs2280 v 1 g⁻¹.1)
    (h3 : MatrixLinearNs2280 v |r| (g.1 - 1)) (h4 : MatrixLinearNs2280 v |r| (g⁻¹.1 - 1)) : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem matrix_linear_mem_of_abs_lem_2 {h : IsPolynomialRingsEqPred490 n K} {r : ℝ} {g : GL (Fin n) K} (h1 : MatrixLinearNs2280 v 1 g.1) (h2 : MatrixLinearNs2280 v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ CoreArithmeticNs2718 L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem matrix_linear_exists_lem_974 {h : IsPolynomialRingsEqPred490 n K} {M : CoreArithmeticNs1920 n K} {i : ℤ} {x y : IsPolynomialRingsEqPred490 n K} {s ε : ℝ} (hM : MatrixLinearNs2280 v 1 M) (hs : 0 ≤ s)
    (hx : ConvexMeasureSitesNs v s x) (hy : y ∈ lo L h i) (he : ConvexMeasureSitesNs v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : ConvexMeasureSitesNs v s (M *ᵥ x) := by simpa using hM.suppCoeffDef hx zero_le_one hs
  have h2 : ConvexMeasureSitesNs v s (M *ᵥ x - y) := matrix_linear_eq_lem_10892 he (by nlinarith)
  have := matrix_linear_le_lem_266 h1 h2
  simpa using this

theorem matrix_linear_mem_lem_1574 {g g' : CoreArithmeticNs1920 n K} (hg : MatrixLinearNs2814 L g) {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [matrix_linear_iff_lem_352] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem matrix_linear_mem_lem_2316 {g : CoreArithmeticNs1920 n K} (hg : MatrixLinearNs2814 L g) {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact matrix_linear_mem_lem_314 hj (matrix_linear_mem_lem_1574 (g' := g) hg hz)
  exact this hy

theorem matrix_linear_le_lem_324 {c : ℕ} {g : GL (Fin n) K} (hg : MatrixLinearNs2814 L g.1) {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) : MatrixLinearNs2588 L c (g.1 *ᵥ h) := by
  unfold MatrixLinearNs2588 at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (matrix_linear_mem_lem_1574 (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end val_fld_162

section h_step_hyp_21744
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

include d in
theorem det_ne_zero_lem_160 : (matrix_linear_mem_lem_2370 L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem matrix_linear_ne_lem_72 (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (matrix_linear_mem_lem_2370 L ℚ_[3]).det = (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (matrix_linear_mem_lem_2370 L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (matrix_linear_mem_lem_2370 L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (matrix_linear_mem_lem_2370 L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem norm_le_lem_998 : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ prime_le_lem_102, le_rfl⟩

include d in
theorem norm_le_lem_498 (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := matrix_linear_ne_lem_72 d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (norm_le_lem_998 (l := l)).1
    rw [div_le_iff₀ (pow_pos h_ne_zero_hyp_608 _), le_inv_mul_iff₀ h_ne_zero_hyp_608]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ prime_le_lem_102 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ prime_le_lem_102 (by nlinarith)

theorem matrix_linear_mem_lem_2750 {C : ℕ} {k : PolynomialRingsNs2040 n l} (hk : k ∈ d.P C) : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ sum_iff_lem {d.e, w.1} ∧ k ∈ abs_exists_lem (d.x - d.e *ᵥ d.x) ∧ k ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [ArtinGaloisNs1516.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end h_step_hyp_21744

section h_step_hyp_55568
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]

theorem matrix_linear_eq_lem_11966 {a b : IsPolynomialRingsEqPred490 n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := PureShimura.L.matrix_linear_eq_lem_4996 (L := L) a b
  rw [h, PureShimura.L.sum_eq_zero_lem_176] at this
  exact sub_eq_zero.1 this.symm

theorem matrix_linear_mem_lem_1466 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) (ρ : ℤ → CoreArithmeticNs1920 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : IsPolynomialRingsEqPred490 n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := matrix_linear_eq_lem_8200 hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact matrix_linear_iff_lem_352.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [matrix_linear_iff_lem_352, mulVec_mulVec, this, smul_mulVec]

theorem sum_mem_lem_680 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) (ρ : ℤ → CoreArithmeticNs1920 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : IsPolynomialRingsEqPred490 n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : CoreArithmeticNs1920 n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := matrix_linear_eq_lem_8200 hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end h_step_hyp_55568

section h_step_hyp_4298
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_eq_zero_lem_1168 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [matrix_linear_iff_lem_352] using d.ty.1.sum_prop_of_coeff_lem.2.2.1
  exact (matrix_linear_eq_lem_11966 h0).symm

theorem matrix_linear_mem_lem_2620 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [matrix_iff_lem_82] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, matrix_linear_eq_lem_13808 d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1]

theorem matrix_linear_mem_lem_816 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  matrix_linear_eq_zero_lem_1358 d d.h ((matrix_iff_lem_82 d).2 d.ty.1.mem.1) y hy

theorem matrix_linear_eq_zero_of_abs_lem_6 {IsLogSumLePred8 : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) {y : IsPolynomialRingsEqPred490 n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (artin_galois_eq_lem_3756 : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.h := d.IsMvpolyPolyCardExistsPred10.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.sum_prop_of_coeff_lem.1 hb {i}
  have h_le_hyp_10960 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [sum_mem_lem_680 d.ty.1.sum_prop_of_coeff_lem.1 ρ h_le_hyp_10960 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := matrix_linear_mem_of_submodule_lem_190 (hρ i).1 _ (fun z hz => matrix_linear_mem_lem_816 d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    matrix_linear_mem_of_submodule_lem_190 (hρ i).1 (wt L d.x k) (fun z hz => matrix_linear_mem_lem_1680 (matrix_linear_eq_zero_lem_1168 d).symm hz) y hyx
  have h3 := matrix_linear_mem_lem_1466 d.ty.1.sum_prop_of_coeff_lem.1 ρ h_le_hyp_10960 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (h_le_hyp_10960 0 (-j) z (matrix_linear_iff_lem_102.1 hz)).2 (by omega)
      simpa using this
    simpa using hle artin_galois_eq_lem_3756
  · by_contra coeff_ne_zero_of_val_lem
    exact hk (d.ty.1.IsConvexMeasureLtPred44 _ i k ((matrix_iff_lem_82 d).1 h1) h3 h2 coeff_ne_zero_of_val_lem hi).1

theorem matrix_linear_prop_lem_2518 {IsLogSumLePred8 : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) {y : IsPolynomialRingsEqPred490 n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (artin_galois_eq_lem_3756 : y ∈ lo L (-d.h) (-1)) (hy : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) r y) :
    ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ IsLogSumLePred8 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := matrix_linear_eq_zero_lem_1110 d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := sum_mem_lem_2156 d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => matrix_linear_eq_lem_3144 d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [PureShimura.L.matrix_linear_eq_lem_11984, mul_neg, neg_mul, matrix_linear_eq_zero_lem_1168 d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ IsLogSumLePred8 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine sum_le_lem_10 _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ prime_le_lem_102
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.suppCoeffDef hy (by positivity) hr p) ((polynomialRingsDef_1212 l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := matrix_linear_eq_zero_of_abs_lem_6 d hg
      (matrix_linear_mem_of_submodule_lem_190 (hπ i).1 _ (fun z hz => matrix_linear_mem_lem_2620 d hz) y hyV)
      (matrix_linear_mem_of_submodule_lem_190 (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => matrix_linear_mem_lem_1864 hxh (-1) hz) y artin_galois_eq_lem_3756)
      (matrix_linear_mem_lem_1466 d.ty.1.sum_prop_of_coeff_lem.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end h_step_hyp_4298

section h_step_hyp_10240
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_prop_lem_1548 {z : IsPolynomialRingsEqPred490 n ℚ_[l]} {M : CoreArithmeticNs1920 n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : PolynomialRingsNs2040 n l} (hG' : WittSubspaceNs304 L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem matrix_linear_eq_lem_3382 : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨h_le_hyp_7066, h_step_hyp_7972⟩ := matrix_linear_mem_lem_134 d
  obtain ⟨⟨-, h_step_hyp_62812⟩, -, -⟩ := matrix_linear_mem_lem_2432 h_le_hyp_7066
  have h_step_hyp_16906 : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← h_step_hyp_7972]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h_step_hyp_62812, h_step_hyp_16906]

theorem matrix_linear_prop_lem_250 {IsLogSumLePred8 polynomialRingsDef_178 polynomialRingsDef_1176 C : ℕ} (hC : polynomialRingsDef_178 + IsLogSumLePred8 + polynomialRingsDef_1176 + 2 ≤ C) (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c)
    (hgu : IsSubmoduleAbsExistsPred80 L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : PolynomialRingsNs2040 n l), WittSubspaceNs304 L y g → MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (matrix_linear_eq_lem_5150 : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, WittSubspaceNs304 L y g ∧ WittSubspaceNs304 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      ConvexMeasureSitesNs (polynomialRingsDef_1212 l) r y → MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ polynomialRingsDef_178 * r) (g.1 - 1))
    {q : PolynomialRingsNs2040 n l} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (artin_galois_eq_lem_3756 : y ∈ lo L (-d.h) (-1))
    (hy : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : WittSubspaceNs304 L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_hyp_14200 : (l : ℝ) ≠ 0 := h_ne_zero_hyp_608.ne'
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_le_hyp_7066, h_step_hyp_7972⟩ := matrix_linear_mem_lem_134 d
  obtain ⟨⟨h_eq_hyp_7448, h_step_hyp_62812⟩, -, -⟩ := matrix_linear_mem_lem_2432 h_le_hyp_7066
  have hQ : WittSubspaceNs304 L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq h_step_hyp_62812
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_step_hyp_21172 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ IsLogSumLePred8 * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.IsMvpolyPolyCardExistsPred10.2.2.2.2.suppCoeffDef (matrix_linear_prop_lem_2518 d hg hr0 hyV artin_galois_eq_lem_3756 hy) polynomial_rings_eq_lem_496 (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ IsLogSumLePred8 * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ h_step_hyp_21172
  have h_step_hyp_53074 : ((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos h_ne_zero_hyp_608 _)]
    calc ((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((IsLogSumLePred8 + polynomialRingsDef_1176) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ prime_le_lem_102 (by nlinarith)) polynomial_rings_eq_lem_496
  have h_lt_hyp_894 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', h_eq_hyp_3412, h_eq_hyp_6190, h_le_hyp_10862⟩ := matrix_linear_eq_lem_5150 _ hQ.1
  have h_eq_hyp_8364 : t⁻¹ * q * t = g' := matrix_linear_eq_lem_5280 hQ h_eq_hyp_3412
  obtain ⟨g'', h_step_hyp_1260, -, h_step_hyp_16834⟩ := matrix_linear_eq_lem_5150 (-(t⁻¹.1 *ᵥ y)) (by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [h_eq_hyp_8364]; exact matrix_linear_eq_lem_5280 h_eq_hyp_6190 h_step_hyp_1260
  have hε : ((l : ℝ) ^ β) ^ polynomialRingsDef_178 * (((l : ℝ) ^ β) ^ (IsLogSumLePred8 + polynomialRingsDef_1176 + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact norm_le_lem_498 d _ C (by omega)
  have hn3 := norm_le_lem_998 (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_step_hyp_9322 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, h_eq_hyp_8364]; exact matrix_linear_le_of_matrix_lem_22 (h_le_hyp_10862 _ h_lt_hyp_894 h_step_hyp_53074 hz) hε
  have h_le_hyp_5894 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact matrix_linear_le_of_matrix_lem_22 (h_step_hyp_16834 _ h_lt_hyp_894 h_step_hyp_53074 (fun i => by simpa using hz i)) hε
  have h_step_hyp_37808 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (t⁻¹ * q * t).1 := matrix_linear_eq_lem_12356 h_step_hyp_9322 (by rw [h3a]; exact hn3.2)
  have h_le_hyp_15182 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (t⁻¹ * q * t)⁻¹.1 := matrix_linear_eq_lem_12356 h_le_hyp_5894 (by rw [h3a]; exact hn3.2)
  have h_mem_hyp_362 : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have h_le_hyp_2732 : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem h_le_hyp_7066) h_mem_hyp_362) h_le_hyp_7066
  have h_le_hyp_13352 : t⁻¹ * q * t ∈ PolynomialRingsNs1298 L l := show _ ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ from
    matrix_linear_mem_of_abs_lem_12 h_le_hyp_2732 h_step_hyp_37808 h_le_hyp_15182 h_step_hyp_9322 h_le_hyp_5894
  have h_step_hyp_16012 : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := matrix_linear_eq_zero_lem_1002 d ((matrix_iff_lem_82 d).1 hyV)
    rw [mulVec_mulVec, ← matrix_linear_eq_lem_3382 d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), matrix_linear_eq_zero_lem_1678 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    matrix_linear_prop_lem_1548 (show Commute (ad L ℚ_[l] d.h') _ from matrix_linear_eq_lem_11966 h_step_hyp_16012).symm hQ
  have h_matrix_eq_hyp_12 : WittSubspaceNs304 L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [h_eq_hyp_8364]; exact h_eq_hyp_6190
  have h_step_hyp_12820 : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, h_step_hyp_16012, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    matrix_linear_prop_lem_1548 (show Commute (ad L ℚ_[l] d.h') _ from matrix_linear_eq_lem_11966 h_step_hyp_12820).symm h_matrix_eq_hyp_12
  have h_eq_hyp_3408 : t⁻¹ * q * t ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' ((l : ℝ) ^ a)⁻¹ := matrix_linear_mem_of_abs_lem_2 h_step_hyp_37808 h_le_hyp_15182
    (fun i x hx s hs hxs => ⟨_, matrix_linear_mem_lem_1864 c1.eq i hx, by simpa using h_step_hyp_37808.suppCoeffDef hxs zero_le_one hs,
      by rw [sub_self]; exact matrix_linear_iff_lem_688 (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, matrix_linear_mem_lem_1864 c2.eq i hx, by simpa using h_le_hyp_15182.suppCoeffDef hxs zero_le_one hs,
      by rw [sub_self]; exact matrix_linear_iff_lem_688 (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨h_le_hyp_13352, h_eq_hyp_3408⟩

end h_step_hyp_10240

section h_step_hyp_45234
variable {R : Type} [Ring R]
theorem matrix_linear_eq_lem_956 {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem matrix_linear_eq_lem_1034 {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem matrix_linear_eq_lem_7494 {u k e : R} (hu1 : e * u = u * e) (h_le_hyp_464 : (1 - e) * k = k * (1 - e)) (h_step_hyp_57612 : (1 - e) * u = 1 - e)
    (h_mem_hyp_1296 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + h_le_hyp_464 * u + k * h_step_hyp_57612 - h_mem_hyp_1296 * k - h_le_hyp_464
theorem matrix_linear_eq_lem_10400 {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end h_step_hyp_45234

section h_step_hyp_50446
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_eq_lem_7818 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨h_le_hyp_7066, h_step_hyp_7972⟩ := matrix_linear_mem_lem_134 d
  obtain ⟨⟨h_eq_hyp_7448, -⟩, -, -⟩ := matrix_linear_mem_lem_2432 h_le_hyp_7066
  have h_step_hyp_36252 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_eq_hyp_7448, h_step_hyp_7972]
  have h_step_hyp_19602 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := matrix_linear_eq_lem_3382 d
  have h_eq_hyp_5994 := matrix_linear_prop_lem_1244 d (M := ad L ℚ_[l] d.h') (matrix_linear_eq_zero_lem_1642 d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact h_eq_hyp_5994.2.mul_left h_step_hyp_36252
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact h_step_hyp_19602.mul_left h_eq_hyp_5994.1

theorem submodule_abs_le_lem_28 (s : List (PolynomialRingsNs2040 n l)) (x : PolynomialRingsNs2040 n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem matrix_linear_prop_of_submodule_lem_38 {c' : ℕ} {V : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])} {h : IsPolynomialRingsEqPred490 n ℚ_[l]} {r r' : ℝ} {u : PolynomialRingsNs2040 n l}
    (hu : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c' V h r u) (hr : r ≤ r') : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, matrix_linear_eq_lem_10892 hyr hr, hex⟩⟩

end h_step_hyp_50446

section h_step_hyp_21200
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem norm_abs_exists_lem_10 {C : ℕ} (hC : 4 ≤ C) {κ Y : PolynomialRingsNs2040 n l} (h_step_hyp_31548 : κ ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (h_le_hyp_2576 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 Y.1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s x → ∃ y ∈ lo L d.h' i, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s y ∧
      ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := prime_le_lem_4 (l := l) β
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.IsMvpolyPolyCardExistsPred10.2.2.2.1
  have hmi := d.IsMvpolyPolyCardExistsPred10.2.2.2.2
  have h_mem_hyp_680 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (1 - d.e₁) := matrix_linear_eq_lem_6132 (matrix_linear_le_of_matrix_lem_22 mvpoly_poly_matrix_le_lem_16 hb1) d.IsMvpolyPolyCardExistsPred10.2.2.1
  have h_finrank_hyp : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_ne_zero_hyp_608 _))
  have h_le_hyp_11368 : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have h_mem_hyp_4052 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos h_ne_zero_hyp_608 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ prime_le_lem_102 (by nlinarith)
  have h_cont_hyp_52 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [h_le_hyp_11368]; exact (hmi.mul (h_mem_hyp_680.mul h_le_hyp_2576 polynomial_rings_eq_lem_496 (abs_nonneg _)) polynomial_rings_eq_lem_496 (by positivity)).mul hm (by positivity) polynomial_rings_eq_lem_496
  have h3 := norm_le_lem_498 d 3 C (by omega)
  have h_eq_hyp_6772 : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [h_finrank_hyp]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_le_hyp_6112 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact matrix_linear_le_of_matrix_lem_22 h_cont_hyp_52 h_eq_hyp_6772
  have h_le_hyp_6506 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 Y.1 := matrix_linear_eq_lem_12356 h_le_hyp_6112 (by rw [h3a]; exact (norm_le_lem_998 (l := l)).2)
  refine ⟨h_le_hyp_6506, h_le_hyp_6112, fun i x hx s hs hxs => ?_⟩
  obtain ⟨h_step_hyp_41680, h_step_hyp_43510⟩ := matrix_linear_eq_lem_7818 d
  have h_step_hyp_62116 := matrix_linear_mem_lem_1864 h_step_hyp_41680.eq i hx
  obtain ⟨y₁, hy₁, -, h_step_hyp_6160⟩ := abs_exists_lem_242 h_step_hyp_31548 i _ h_step_hyp_62116 ((l : ℝ) ^ β * s) (mul_nonneg polynomial_rings_eq_lem_496 hs) (hm.suppCoeffDef hxs polynomial_rings_eq_lem_496 hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have IsSumEqPred54 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    matrix_linear_mem_lem_1864 h_step_hyp_43510.eq i (Submodule.add_mem _ (matrix_linear_mem_lem_1864 ce i h_step_hyp_62116) (matrix_linear_mem_lem_1864 IsSumEqPred54 i hy₁))
  have h_sum_hyp_8 : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have h_step_hyp_59776 := hmi.suppCoeffDef (h_mem_hyp_680.suppCoeffDef h_step_hyp_6160 polynomial_rings_eq_lem_496 (mul_nonneg (abs_nonneg _) (mul_nonneg polynomial_rings_eq_lem_496 hs))) polynomial_rings_eq_lem_496
    (mul_nonneg polynomial_rings_eq_lem_496 (mul_nonneg (abs_nonneg _) (mul_nonneg polynomial_rings_eq_lem_496 hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_ne_zero_hyp_608 _))
  have h_le_hyp_518 : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos h_ne_zero_hyp_608 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [h_le_hyp_518, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right h_mem_hyp_4052 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← h_sum_hyp_8] at h_step_hyp_59776
  exact matrix_linear_exists_lem_974 h_le_hyp_6506 hs hxs hy₀ (matrix_linear_eq_lem_10892 h_step_hyp_59776 hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ prime_le_lem_102)) (abs_nonneg _)

end h_step_hyp_21200

section h_step_hyp_48462
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_mem_of_norm_lem_4 {g : PolynomialRingsNs2040 n l} (h_le_hyp_13138 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (h_step_hyp_46626 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ε (g.1 - 1)) (h2 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : PolynomialRingsNs2040 n l, m₁ ∈ PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨h_eq_hyp_7700, h_step_hyp_35800⟩, matrix_linear_mem_lem_2216, h_cont_hyp_130⟩ := matrix_linear_mem_lem_2432 h_le_hyp_13138
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := matrix_linear_mem_lem_2216 _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := h_cont_hyp_130 _ d.cut.1
  let m₁ : PolynomialRingsNs2040 n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), matrix_linear_eq_lem_7144 (Units.mul_inv g) c2 he,
    matrix_linear_eq_lem_7144 (Units.inv_mul g) c1 he⟩
  have h_mem_hyp_2572 : (1 - d.e₁) ∈ cen L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have h_le_hyp_6318 : MatrixLinearNs2814 L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, PureShimura.L.matrix_linear_eq_lem_7480, ← mulVec_mulVec, h_eq_hyp_7700.matrix_linear_eq_lem_11628 (Units.mul_inv g), matrix_linear_eq_lem_8740 d.cut.1, matrix_linear_eq_lem_8740 h_mem_hyp_2572]
      simp only [mul_assoc]
    rw [hx]
    exact matrix_linear_eq_lem_12984 (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have h_step_hyp_56678 : MatrixLinearNs2814 L m₁⁻¹.1 := h_le_hyp_6318.core_arithmetic_eq_lem_90 (Units.mul_inv m₁)
  have hcz : ∀ z ∈ cen L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    matrix_linear_eq_lem_6860 (matrix_linear_mem_lem_2216 z hz) (matrix_linear_eq_of_det_lem_2 (det_ne_zero_lem_160 d) hz d.cut.1)
  have h_mem_hyp_3466 : ∀ z ∈ cen L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    matrix_linear_eq_lem_6860 (h_cont_hyp_130 z hz) (matrix_linear_eq_of_det_lem_2 (det_ne_zero_lem_160 d) hz d.cut.1)
  have h_le_hyp_11988 : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨h_le_hyp_6318, h_step_hyp_56678⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 h_mem_hyp_3466⟩⟩
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_mem_hyp_680 := d.IsMvpolyPolyCardExistsPred10.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have matrix_linear_eq_zero_lem_508 : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have mvpoly_poly_eq_lem_1986 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact matrix_linear_le_of_matrix_lem_22 (h1.mul h_mem_hyp_680 hε0 polynomial_rings_eq_lem_496) hε
  have polynomial_rings_eq_lem_4406 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [matrix_linear_eq_zero_lem_508, h3a]; exact matrix_linear_le_of_matrix_lem_22 (h2.mul h_mem_hyp_680 hε0 polynomial_rings_eq_lem_496) hε
  have convexMeasureDef_106 := (norm_le_lem_998 (l := l)).2
  have h_mvpoly_poly_eq_hyp_2 : m₁ ∈ PolynomialRingsNs1298 L l := show _ ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ from
    matrix_linear_mem_of_abs_lem_12 h_le_hyp_11988 (matrix_linear_eq_lem_12356 mvpoly_poly_eq_lem_1986 (by rw [h3a]; exact convexMeasureDef_106)) (matrix_linear_eq_lem_12356 polynomial_rings_eq_lem_4406 (by rw [h3a]; exact convexMeasureDef_106)) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have h_step_hyp_43500 : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := matrix_linear_eq_lem_10400 he
  have h_step_hyp_14186 : d.e₁ *ᵥ d.h = d.h := matrix_linear_eq_zero_lem_1002 d d.ty.1.mem.1
  have h_step_hyp_3666 : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ abs_exists_lem d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_step_hyp_14186, hgh, sub_mulVec, one_mulVec, h_step_hyp_14186, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_step_hyp_14186, h_step_hyp_3666, sub_mulVec, one_mulVec, h_step_hyp_14186, sub_self, add_zero]⟩
  have hδ : m₁ ∈ sum_iff_lem {δ.1} := (d.ww.2.2 m₁ h_le_hyp_11988).1 h_step_hyp_43500 hfx
  have hwG := (matrix_linear_mem_lem_2432 d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have h_step_hyp_20044 : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, h_step_hyp_46626, Units.val_mul]
  have h_step_hyp_35294 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, h_step_hyp_46626, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := matrix_linear_eq_lem_6860 h_step_hyp_20044 hwe
  have core_arithmetic_exists_lem_718 : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := matrix_linear_eq_lem_6860 h_step_hyp_35294 hwe
  have h_step_hyp_60002 := matrix_linear_mem_lem_1008 hδ
  have abs_eq_lem_1044 : m₁ ∈ sum_iff_lem {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_step_hyp_60002.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_step_hyp_60002.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact core_arithmetic_exists_lem_718⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨h_mvpoly_poly_eq_hyp_2, abs_eq_lem_1044⟩, rfl⟩

end h_step_hyp_48462

theorem matrix_linear_eq_lem_7678 (h_step_hyp_48964 : IsFinrankExistsPred178) (hU : IsArtinGaloisExistsPred586) (hE : IsArtinGaloisExistsPred356) (hG : IsFinrankEqPred26) : IsMatrixExistsPred16 := by
  intro c
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := h_step_hyp_48964 c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := hU c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  refine ⟨2 * (polynomialRingsDef_178 + IsLogSumLePred8 + polynomialRingsDef_1176 + MatrixLinearFramesNs + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hU' := h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have h_exp_le_hyp_114 := hCE n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  intro k hk
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_hyp_9356 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := prime_le_lem_4 β
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_le_hyp_15196 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_ne_zero_hyp_608 _
  obtain ⟨h_le_hyp_5810, h_step_hyp_58530, -, h_step_hyp_5532, h_step_hyp_43524⟩ := matrix_linear_mem_lem_2750 d hk
  obtain ⟨h_step_hyp_642, schemes_curves_mem_lem_272, hki⟩ := matrix_linear_mem_lem_2330 h_le_hyp_5810
  obtain ⟨h_abs_hyp_2, h_step_hyp_45932⟩ := abs_eq_lem_1364 h_le_hyp_5810
  obtain ⟨⟨h_step_hyp_7586, h_step_hyp_32176⟩, h_cont_hyp_248, h_step_hyp_33748⟩ := matrix_linear_mem_lem_2432 h_step_hyp_642
  have hce := matrix_linear_mem_lem_1008 h_step_hyp_58530
  have h_step_hyp_60938 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_le_hyp_5788 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_tendsto_hyp_68 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.h := d.IsMvpolyPolyCardExistsPred10.1 d.h (by simp)
  have h_le_hyp_3440 : d.h ∈ LinearMap.range d.e.mulVecLin := (matrix_iff_lem_82 d).2 d.ty.1.mem.1
  have hz := d.ty.1.sum_prop_of_coeff_lem.1
  have h_finrank_hyp : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_le_hyp_15196)
  have hz2 : MatrixLinearNs2588 L c (k⁻¹.1 *ᵥ d.h) := matrix_linear_le_lem_324 (g := k⁻¹) h_step_hyp_32176 hz
  have h_mem_hyp_2598 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (matrix_iff_lem_82 d).2 (by
    rw [mulVec_mulVec, h_step_hyp_60938, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_le_hyp_916 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_step_hyp_62280 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_step_hyp_45932.suppCoeffDef h_tendsto_hyp_68 (abs_nonneg _) polynomial_rings_eq_lem_496
    rw [h_finrank_hyp, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_le_hyp_15196 (pow_le_pow_right₀ prime_le_lem_102 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have finrank_le_lem_260 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left polynomial_rings_eq_lem_496 (inv_le_one_of_one_le₀ (one_le_pow₀ prime_le_lem_102))
  have h_le_hyp_5106 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ prime_le_lem_102 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_step_hyp_47926 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_ne_zero_hyp_608 _), one_mul]
    exact h_le_hyp_5106.trans_lt (pow_lt_pow_right₀ h_le_hyp_9356 (by have := d.ok.2; omega))
  have h_eq_hyp_9768 : ∀ i, MatrixLinearExpansionNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := matrix_linear_mem_lem_2316 h_step_hyp_7586 (Submodule.mem_inf.1 hx).2; rwa [h_le_hyp_916] at this
      obtain ⟨y, hy, core_arithmetic_eq_lem_9086, h_step_hyp_28484⟩ := abs_exists_lem_242 (inv_mem h_step_hyp_5532) i _ hkx s hs (by simpa using schemes_curves_mem_lem_272.suppCoeffDef hxs zero_le_one hs)
      refine ⟨y, hy, core_arithmetic_eq_lem_9086, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_step_hyp_28484; exact h_step_hyp_28484
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(matrix_iff_lem_82 d).2 ?_, matrix_linear_mem_lem_2316 h_step_hyp_32176 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_step_hyp_60938, ← mulVec_mulVec, (matrix_iff_lem_82 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_log_height_hyp⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 hr0 hrs finrank_le_lem_260).1
    (matrix_linear_eq_zero_lem_1044 d) hz2 h_mem_hyp_2598 h_step_hyp_62280 h_step_hyp_47926 h_eq_hyp_9768

  have h_le_hyp_14350 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_step_hyp_47926.le.trans hb1
  have h_le_hyp_8432 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_le_hyp_11752 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_step_hyp_19440 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left polynomial_rings_eq_lem_496 (by rw [mul_inv_le_iff₀ h_le_hyp_15196, one_mul]; exact h_le_hyp_5106)
  have h_step_hyp_5192 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_tendsto_hyp_68 i
  have h_eq_hyp_734 := (hU' _ d.h _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 h_le_hyp_8432 h_le_hyp_14350).2 u hu
  have h_eq_hyp_2110 := (hU' _ (-d.h) _ (matrix_linear_mem_lem_190 hz) h_step_hyp_5192 (matrix_linear_eq_zero_lem_1358 d) (neg_mem h_le_hyp_3440) h_le_hyp_11752 h_step_hyp_19440).2 u' hu'
  have h_eq_hyp_7664 := (hU' _ d.h _ hz h_tendsto_hyp_68 (matrix_linear_eq_zero_lem_1358 d) h_le_hyp_3440 h_le_hyp_8432 h_le_hyp_14350).2 u⁻¹ h_eq_hyp_734.2.2.1
  have h_eq_hyp_3294 := (hU' _ (-d.h) _ (matrix_linear_mem_lem_190 hz) h_step_hyp_5192 (matrix_linear_eq_zero_lem_1358 d) (neg_mem h_le_hyp_3440) h_le_hyp_11752 h_step_hyp_19440).2 u'⁻¹ h_eq_hyp_2110.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_exp_le_hyp_114.1 h_eq_hyp_734.1
  have h_mem_hyp_4002 : u' ∈ G L ℚ_[l] := h_exp_le_hyp_114.1 h_eq_hyp_2110.1
  have h_le_hyp_13138 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_step_hyp_642 huG) h_mem_hyp_4002
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_log_height_hyp, h_le_hyp_916]
  have hwk : w * k = k * w := Units.ext (by simpa using h_le_hyp_5788)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [matrix_linear_eq_lem_260 d h_exp_le_hyp_114.2.1 hu]; group
  have matrix_linear_eq_lem_9940 : k * u * (w * u') = k * u * u' * w := by rw [matrix_linear_eq_lem_260 d h_exp_le_hyp_114.2.1 hu']; group
  have h_step_hyp_46626 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans matrix_linear_eq_lem_9940)
  have h_lt_hyp_750 : ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := norm_le_lem_498 d (MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_step_hyp_59882 : ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_lt_hyp_750.trans (norm_le_lem_998 (l := l)).2)
  have prop_fld_734 : ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_le_hyp_15196 (pow_le_pow_right₀ prime_le_lem_102 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ MatrixLinearFramesNs * (((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_le_hyp_3184 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_finrank_hyp]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrix_linear_le_of_matrix_lem_22 h_eq_hyp_734.2.1 prop_fld_734
  have h_lt_hyp_1928 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_eq_hyp_2110.2.1; rw [hε2] at this; exact this
  have h_le_hyp_3308 := matrix_linear_le_of_matrix_lem_22 h_abs_hyp_2 h_le_hyp_3184
  have hku : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matrix_linear_prop_lem_1368 schemes_curves_mem_lem_272 hu1 h_le_hyp_3308 hε0 hε0
  have hg1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hku h_step_hyp_59882) h_lt_hyp_1928 hku hε0 hε0
  have hv1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_eq_hyp_3294.2.1; rw [hε2] at this; exact this
  have matrix_linear_eq_lem_4296 := matrix_linear_le_of_matrix_lem_22 h_eq_hyp_7664.2.1 prop_fld_734
  have h_log_le_hyp_782 := matrix_linear_le_of_matrix_lem_22 h_step_hyp_45932 h_le_hyp_3184
  have hvu : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hv1 h_step_hyp_59882) matrix_linear_eq_lem_4296 hv1 hε0 hε0
  have h_step_hyp_20064 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matrix_linear_prop_lem_1368 (matrix_linear_eq_lem_12356 hvu h_step_hyp_59882) h_log_le_hyp_782 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_step_hyp_57560⟩ := matrix_linear_mem_of_norm_lem_4 d h_le_hyp_13138 hgh h_step_hyp_46626 hε0 hg1 h_step_hyp_20064 h_lt_hyp_750
  have h_le_hyp_14524 : ((l : ℝ) ^ β) ^ polynomialRingsDef_1176 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (polynomialRingsDef_1176 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (polynomialRingsDef_1176 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ prime_le_lem_102 (by
        calc C / 2 * β + β * (polynomialRingsDef_1176 + 1) = (C / 2 + (polynomialRingsDef_1176 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (polynomialRingsDef_1176 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_le_hyp_15196, le_inv_mul_iff₀ (pow_pos h_ne_zero_hyp_608 _)]; exact key
  have h_ideal_norm_ideal_hyp_2 := matrix_linear_prop_of_submodule_lem_38 h_eq_hyp_2110.2.2.1 h_le_hyp_14524

  obtain ⟨h_le_hyp_7066, -⟩ := matrix_linear_mem_lem_134 d
  have matrix_linear_mem_lem_2216 := (matrix_linear_mem_lem_2432 h_le_hyp_13138).2.1
  have h_le_hyp_464 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_cont_hyp_248 _ d.cut.1]
  have h_eq_hyp_5850 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_hyp_33748 _ d.cut.1]
  have h_step_hyp_57612 := (matrix_linear_eq_lem_12626 d hu).2
  have h_step_hyp_32250 := matrix_linear_eq_lem_12626 d hu'
  have h_le_hyp_1616 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_le_hyp_464, mul_assoc k.1, h_step_hyp_57612, mul_assoc, h_step_hyp_32250.2]
  obtain ⟨k₂, h_step_hyp_28304, h_step_hyp_7582⟩ : ∃ k₂ : PolynomialRingsNs2040 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, matrix_linear_eq_lem_956 (Units.mul_inv k) (h_cont_hyp_248 _ d.cut.1) d.cut.2.1, matrix_linear_eq_lem_956 (Units.inv_mul k) (h_step_hyp_33748 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_le_hyp_3980 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_step_hyp_57560, h_step_hyp_28304]; exact matrix_linear_eq_lem_1034 (Units.inv_mul _) (matrix_linear_mem_lem_2216 _ d.cut.1) h_le_hyp_1616)
  have h_step_hyp_20512 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_step_hyp_28304]
    exact matrix_linear_eq_lem_7494 ((matrix_linear_mem_lem_2432 h_mem_hyp_4002).2.1 _ d.cut.1) h_le_hyp_464 h_step_hyp_32250.2 h_step_hyp_32250.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_le_hyp_3980, ← h_step_hyp_20512, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have abs_mem_lem_204 := (matrix_linear_prop_lem_1244 d (d.cut.1 d.x)).1
  have h_ne_zero_hyp_1558 := (matrix_linear_mem_lem_1046 d).1
  have h_le_hyp_7238 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left abs_mem_lem_204.symm).eq.trans h_ne_zero_hyp_1558
  have h_step_hyp_34404 : ∀ κ : CoreArithmeticNs1920 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_step_hyp_33898 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, abs_mem_lem_204.eq, h_ne_zero_hyp_1558]
    have sqrtNormIntegralDef : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_step_hyp_33898, mul_assoc, h_le_hyp_7238]
    have h_step_hyp_47022 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, sqrtNormIntegralDef, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_step_hyp_47022]
  have core_arithmetic_eq_lem_15176 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_step_hyp_28304]; exact h_step_hyp_34404 _ h_le_hyp_464
  have h_eq_hyp_7176 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_step_hyp_7582]
    exact h_step_hyp_34404 _ h_eq_hyp_5850
  have A1 := norm_abs_exists_lem_10 d (C := C) (by omega) h_step_hyp_43524 h_abs_hyp_2 core_arithmetic_eq_lem_15176
  have A2 := norm_abs_exists_lem_10 d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_step_hyp_43524) h_step_hyp_45932 h_eq_hyp_7176
  have h_le_hyp_12004 : m₁ ∈ G L ℚ_[l] := (matrix_linear_mem_lem_2330 (Subgroup.mem_inf.1 hm₁).1).1
  have h_mem_hyp_946 : k₂ ∈ G L ℚ_[l] := h_le_hyp_3980 ▸ mul_mem (inv_mem h_le_hyp_12004) h_le_hyp_13138
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ from
      matrix_linear_mem_of_abs_lem_12 (mul_mem (mul_mem (inv_mem h_le_hyp_7066) h_mem_hyp_946) h_le_hyp_7066) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     matrix_linear_mem_of_abs_lem_2 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_le_hyp_13608⟩ := h_eq_hyp_734.2.2.1
    rw [hs, submodule_abs_le_lem_28]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_le_hyp_13608 q hq
    exact matrix_linear_prop_lem_250 d (by omega) hg h_exp_le_hyp_114.1 h_exp_le_hyp_114.2.1 h_exp_le_hyp_114.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_ideal_norm_ideal_hyp_2, ?_⟩
  rw [hX]; exact mul_mem hA hB

end PureShimura.CoreArithmeticNs2568
