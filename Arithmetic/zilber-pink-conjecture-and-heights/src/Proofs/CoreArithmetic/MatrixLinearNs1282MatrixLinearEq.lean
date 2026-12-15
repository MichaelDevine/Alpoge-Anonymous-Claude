import Proofs.MatrixLinear.MatrixLinearNs1282LinearRecurrenceNs94
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem matrix_linear_eq_lem_10600 {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have convexMeasureDef_642 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ convexMeasureDef_642.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (v : Val K)
def MvpolyPolyStruct378 (h : IsPolynomialRingsEqPred490 n K) (r : ℝ) (g : CoreArithmeticNs1920 n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : IsPolynomialRingsEqPred490 n K} {r : ℝ}
theorem abs_iff_lem_10 : g ∈ CoreArithmeticNs2718 L v h r ↔ (MatrixLinearNs2280 v 1 g.1 ∧ MvpolyPolyStruct378 L v h r g.1) ∧ MatrixLinearNs2280 v 1 g⁻¹.1 ∧ MvpolyPolyStruct378 L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem abs_iff_lem_78 : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r ↔ g ∈ G L K ∧ (MatrixLinearNs2280 v 1 g.1 ∧ MatrixLinearNs2280 v |r| (g.1 - 1)) ∧ MatrixLinearNs2280 v 1 g⁻¹.1 ∧ MatrixLinearNs2280 v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem sum_le_lem_866 {a : Type} {x y : a → K} (p : ConvexMeasureSitesNs v r x) (q : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact ConvexMeasureSitesNs.add p fun i => by simpa using q i
end

variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem matrix_le_lem_146 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {A : CoreArithmeticNs1920 D.n K} (h : MatrixLinearNs2280 v r A) : MatrixLinearNs2280 v r (b.ext K A) := fun i j => by
  rw [MatrixLinearNs2072.ext, Matrix.sum_apply]
  refine sum_le_lem_10 _ abelianHeightsDef_526 fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show MatrixLinearNs2280 v 1 (matrixMatrixDef_208 K (b.O k * b.ι)) from fun _ _ => abs_ne_zero_lem_204 v _).mul h one_pos.le abelianHeightsDef_526).mul
    (show MatrixLinearNs2280 v 1 (matrixMatrixDef_208 K (b.X k)) from fun _ _ => abs_ne_zero_lem_204 v _) (by positivity) one_pos.le i j
theorem core_arithmetic_eq_lem_4766 (A : CoreArithmeticNs1920 D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, MatrixLinearNs2072.ext, MatrixLinearNs2072.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, complexAnalyticDef_6]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : CoreArithmeticNs226 l}
theorem core_arithmetic_prop_lem_896 (hε : ε ∈ cen D.L ℂ) {k : CoreArithmeticNs1920 D.n ℚ_[l]} {k₁ : CoreArithmeticNs1920 D₁.n ℚ_[l]}
    (e : ∀ σ : LinearRecurrenceNs94, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (core_arithmetic_le_lem_4728 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k₁) {h : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} {h₀ : IsPolynomialRingsEqPred490 D.n ℂ}
    (hc : ∀ σ : LinearRecurrenceNs94, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.ArtinGaloisNs78 ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : MvpolyPolyStruct378 D.L v.toVal h₀ r (k.map v.κ)) (z : MatrixLinearNs2588 D₁.L c h) (constantZero : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, MatrixLinearNs2280 v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : MvpolyPolyStruct378 D₁.L (polynomialRingsDef_1212 l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x IsMatrixLinearLePred76 s s0 lx
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : CoreArithmeticNs1920 D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [poly_eq_lem_54, val_eq_lem_8]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => matrix_linear_eq_lem_10600 N (fun s s0 lx => by
    have : ∀ σ : LinearRecurrenceNs94, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, ConvexMeasureSitesNs v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := matrix_linear_mem_of_matrix_lem_40 (hom b hε σ _) (matrix_linear_le_lem_996 v.κ IsMatrixLinearLePred76)
      have a2 := (matrix_linear_prop_of_matrix_lem_172 v b.complexAnalyticDef_134.2.1 b.rat.2.2.2.1 σ).suppCoeffDef (matrix_iff_lem_16.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, matrix_linear_mem_of_matrix_lem_40 (A := k.map v.κ) (by simp [PureShimura.L.sum_eq_zero_lem_176]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, core_arithmetic_le_lem_1694, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from matrix_eq_lem_1418 ρ.symm h₀] using matrix_linear_le_lem_996 ρ.symm a1) _
          (by positivity) ((matrix_iff_lem_136 (schemes_curves_eq_lem_1030 d)).2 a2)
        exact ⟨_, matrix_linear_le_lem_996 ρ core_arithmetic_le_lem_1694, by simpa only [IsArtinGaloisIffPred126, matrix_linear_eq_lem_120, matrix_iff_lem_174 d, matrix_eq_lem_1418] using (matrix_iff_lem_136 d).2 y2⟩
    choose y core_arithmetic_le_lem_1694 y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [matrix_linear_eq_lem_120, matrix_linear_eq_lem_120, zmodZmodDef_68 b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, matrix_linear_prop_lem_12 (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (core_arithmetic_ne_zero_lem_70 j y m).2 (not_not.2 a)) (matrix_linear_mem_of_matrix_lem_40 (hom' b hε σ _) (core_arithmetic_le_lem_1694 σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.suppCoeffDef (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact sum_le_lem_10 _ (by positivity) fun σ _ => (matrix_linear_prop_of_matrix_lem_172 v b.complexAnalyticDef_134.2.1 b.rat.2.2.1 σ).suppCoeffDef (y2 σ) (by positivity) (by positivity) j)
      constantZero (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (matrix_iff_lem_16.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, matrix_linear_eq_of_abs_lem_14 z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    sum_le_lem_866 (one_mul s ▸ core_arithmetic_le_lem_4728.suppCoeffDef lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := core_arithmetic_ne_zero_lem_70 j _ ((matrix_linear_mem_lem_306 v.κ).2 m)
    rw [← matrix_linear_eq_lem_120, ← artin_galois_eq_zero_lem v.κ] at this
    by_cases a : j ≤ i
    · rw [artin_galois_mem_lem_416 _ (this.2 (not_not.2 a)), sub_zero]; exact submodule_le_lem_150 a m
    · rw [artin_galois_mem_lem_416 _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem zmodZmodDef_76 (hE : IsMatrixExistsPred210) : IsMatrixLinearMemPred82 := by
  intro c c₁
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_3164 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, coreArithmeticDef_660, -, -, num, abs_exists_lem_148⟩ := κ.on l m
  rw [coreArithmeticDef_660]
  generalize κ.d l m = d at abs_exists_lem_148
  have hε := s.det_le_lem_16.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : CoreArithmeticNs3552 κ.b (τ.v l) d.e₁ := ⟨abs_exists_lem_148.on.1, fun σ n => (abs_exists_lem_148.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have abelianHeightsDef_526 := (τ.pl l m).2.2.2.1
  have ok : ConvexMeasureSitesNs2 κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← matrix_eq_lem_1062 (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k ∈ CoreArithmeticNs20 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k₁ ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], MvpolyPolyStruct378 κ.D₁.L (polynomialRingsDef_1212 l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have core_arithmetic_le_lem_4728 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k₁ := a1 ▸ matrix_le_lem_146 κ.b one_pos.le (abs_iff_lem_78.1 hk).2.1.1
    refine ⟨⟨core_arithmetic_le_lem_4728, by rw [a1, core_arithmetic_eq_lem_4766]; exact matrix_le_lem_146 κ.b (abs_nonneg _) (abs_iff_lem_78.1 hk).2.1.2⟩, fun h log_height_discr_finrank_exists_lem => ?_⟩
    have z : MatrixLinearNs2588 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl
      exacts [d.ty.1.sum_prop_of_coeff_lem.1, d.ty.2]
    refine core_arithmetic_prop_lem_896 κ.b hε a2 core_arithmetic_le_lem_4728 (h₀ := τ.h) (fun σ => ?_) (abs_iff_lem_10.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((matrix_iff_lem_164 _).2 z)
      (matrix_iff_lem_16.2 (d.IsMvpolyPolyCardExistsPred10.1 h (by rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, abs_exists_lem_148.on.2.2.1 ▸ b⟩
      · by_cases n : ArtinGaloisNs2186 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← matrix_linear_eq_lem_120, d.cut.2.2.2.2, artin_galois_eq_zero_lem, mulVec_zero])
        · exact (abs_exists_lem_148.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos abelianHeightsDef_526, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) abelianHeightsDef_526.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have mvpolyPolyDef_862 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := H k hk p0 k₁.1 (by rw [mvpolyPolyDef_862])
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := H k⁻¹ (inv_mem hk) (map_inv (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [mvpolyPolyDef_862]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← mvpolyPolyDef_862] at a2
  obtain ⟨⟨⟨mvpoly_poly_eq_lem_222, combinatorics_graph_eq_lem_5482⟩, pt⟩, -⟩ := p0
  replace combinatorics_graph_eq_lem_5482 := fun σ : LinearRecurrenceNs94 => combinatorics_graph_iff_lem_98.1 combinatorics_graph_eq_lem_5482 _ ⟨σ, rfl⟩
  replace pt := fun a m => artin_galois_iff_lem_228.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (submodule_iff_lem_66.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨abs_iff_lem_78.2 ⟨g₁, u1, abelianHeightsDef_260⟩, combinatorics_graph_iff_lem_98.2 ?_⟩, artin_galois_iff_lem_228.2 ?_⟩, abs_iff_lem_10.2 ⟨⟨u1.1, core_arithmetic_eq_lem_20322 _ (by simp)⟩, abelianHeightsDef_260.1, complexAnalyticDef_38 _ (by simp)⟩⟩,
    abs_iff_lem_10.2 ⟨⟨u1.1, core_arithmetic_eq_lem_20322 _ (by simp)⟩, abelianHeightsDef_260.1, complexAnalyticDef_38 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.matrix_abs_lt_lem_52 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [complexAnalyticDef_6, complexAnalyticDef_6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abs_exists_lem_148.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, abs_exists_lem_148.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (combinatorics_graph_eq_lem_5482 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_iff_lem_90 (τ.v l).κ (matrix_linear_eq_of_matrix_lem_688 κ.b fun σ => ?_)
      have := matrix_linear_iff_lem_714.1 ((s.det_le_lem_16.1.ww.2.2.2.2.2.2.2 _ (matrix_linear_mem_lem_1398 (σ.symm : ℂ →+* ℂ) mvpoly_poly_eq_lem_222)).1 (matrix_linear_iff_lem_714.2 (matrix_iff_lem_90 σ (by
        rw [complexAnalyticDef_6, complexAnalyticDef_6]; exact (submodule_le_lem_138 σ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1).symm ▸ combinatorics_graph_eq_lem_5482 σ))) fun a m => artin_galois_iff_lem_228.2 (artin_galois_mem_lem_416 σ (by
        rw [matrix_linear_eq_lem_120]; exact (submodule_le_lem_138 σ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1).symm ▸ pt _ (artin_galois_iff_lem_156 σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← submodule_le_lem_138 σ (k.1.map _), ← complexAnalyticDef_6, ← complexAnalyticDef_6]; exact congrArg (Matrix.map · σ) this
      rw [complexAnalyticDef_6, complexAnalyticDef_6, matrix_eq_lem_396, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.abs_lt_lem_58.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.abs_lt_lem_58.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have matrix_linear_eq_lem_9940 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [IsArtinGaloisIffPred126, matrix_linear_eq_lem_120, mulVec_sub, mulVec_mulVec, abs_exists_lem_148.on.2.1, ← mulVec_mulVec, abs_exists_lem_148.on.2.2.2]
    have := t.matrix_linear_eq_lem_4294 (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [matrix_linear_eq_lem_120, mulVec_mulVec, a3, ← mulVec_mulVec, matrix_linear_eq_lem_9940]
      rcases τ.submoduleDef_184.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.det_le_lem_16.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
