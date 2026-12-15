import Proofs.CoreArithmetic.CoreArithmeticNs3164NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3380
open Matrix Finset CoreArithmeticNs1486 CoreArithmeticNs3164
open E (AlgClosureLoc10)
open W (coreArithmeticDef_224)

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem matrix_eq_lem_2668 {ι κ : Type} {A : Matrix ι κ K} (h : MatrixLinearNs2280 v r A) (l : r ≤ r') : MatrixLinearNs2280 v r' A := fun i j => (h i j).trans l
theorem matrix_eq_lem_1926 {ι κ : Type} {A : Matrix ι κ K} (h : MatrixLinearNs2280 v r A) : MatrixLinearNs2280 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem core_arithmetic_iff_of_matrix_lem_24 {ι κ : Type} (A : Matrix ι κ ℤ) : MatrixLinearNs2280 v 1 (matrixMatrixDef_208 K A) := fun _ _ =>
  v.sum_le_lem_288.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem core_arithmetic_iff_lem_560 (p : 0 ≤ r) : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r ↔ g ∈ G L K ∧ AbelianHeightsNs314 v 1 g ∧ MatrixLinearNs2280 v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change MatrixLinearNs2280 v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact matrix_eq_lem_1926 (one_mul r ▸ b.2.mul c one_pos.le p)
theorem core_arithmetic_le_lem_3772 (p : 0 ≤ r) (l : r ≤ r') : IsMvpolyPolyTotDegEqZeroPred2 L v r ≤ IsMvpolyPolyTotDegEqZeroPred2 L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (core_arithmetic_iff_lem_560 p).1 h; (core_arithmetic_iff_lem_560 (p.trans l)).2 ⟨a, b, matrix_eq_lem_2668 c l⟩
theorem norm_le_lem_362 (h : AbelianHeightsNs314 v r g) (h' : AbelianHeightsNs314 v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : AbelianHeightsNs314 v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem core_arithmetic_mem_lem_64 (hg : g ∈ G L K) (h : AbelianHeightsNs314 v b g) (m : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) (matrix_linear_eq_lem_4104 : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v (b * r * b) := by
  have f : ∀ k ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r, MatrixLinearNs2280 v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((core_arithmetic_iff_lem_560 p).1 m).2.2 matrix_linear_eq_lem_4104 p).mul h.1 (mul_nonneg matrix_linear_eq_lem_4104 p) matrix_linear_eq_lem_4104
  have f' : ∀ k ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r, MatrixLinearNs2280 v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (matrix_eq_lem_2668 (f k m) l).add mvpoly_poly_matrix_le_lem_16
  exact (core_arithmetic_iff_lem_560 (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem witt_subspace_le_lem_306 {D : PolynomialRingsNs280} {M : ℕ} {δ w : MatrixLinearNs1452 D.n} (g : CoreArithmeticNs3436 D M δ w) (l : CoreArithmeticInjNs2) {k η : PolynomialRingsNs2040 D.n l} (hk : k ∈ g.P l)
    (h : η ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := (core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (sum_le_lem_8 l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, norm_integral_eq_of_measurable_lem l g.pos.2.1]; field_simp
  exact b (e ▸ core_arithmetic_mem_lem_64 (mul_mem linear_recurrence_eq_lem_486 c) (norm_le_lem_362 linear_recurrence_eq_lem_500 d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (sum_le_lem_8 l).le)))
section
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
theorem schemes_curves_eq_lem_18 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : CoreArithmeticNs1920 D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [MatrixLinearNs2072.ext, matrixMatrixDef_208, Matrix.sum_apply, mul_apply]
theorem matrix_le_lem_146 {K : Type} [Field K] {v : Val K} {r : ℝ} {k : CoreArithmeticNs1920 D.n K} (h : MatrixLinearNs2280 v r k) (p : 0 ≤ r) : MatrixLinearNs2280 v r (b.ext K k) := fun i j => by
  rw [MatrixLinearNs2072.ext, Matrix.sum_apply]
  exact sum_le_lem_10 _ p fun a _ => by simpa using ((core_arithmetic_iff_of_matrix_lem_24 _).mul h one_pos.le p).mul (core_arithmetic_iff_of_matrix_lem_24 (b.X a)) (by simpa) one_pos.le i j
theorem core_arithmetic_mem_lem_300 {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L v r) : (Φ k).1 ∈ IsMvpolyPolyTotDegEqZeroPred2 D₁.L v r := by
  obtain ⟨-, a, c⟩ := (core_arithmetic_iff_lem_560 p).1 m
  refine (core_arithmetic_iff_lem_560 p).2 ⟨(Φ k).2, ⟨h k ▸ matrix_le_lem_146 b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact matrix_le_lem_146 b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : CoreArithmeticNs1920 D₁.n K) = b.ext K 1 from this, MatrixLinearNs2072.ext, MatrixLinearNs2072.ext, ← sum_sub_distrib]
    simpa only [MatrixLinearNs2072.ext, Matrix.mul_sub, Matrix.sub_mul] using matrix_le_lem_146 b c p
theorem core_arithmetic_eq_lem_494 (card_eq_lem_106 : IsCoprimeNormIffPred) (ex : IsMatrixExistsPred210) (e : ε ∈ cen D.L ℂ) {g : MatrixLinearNs1452 D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * matrixMatrixDef_208 ℚ b.ι = matrixMatrixDef_208 ℚ b.ι * g.1 ∧ ∀ l : CoreArithmeticInjNs2, (convexMeasureDef_662 l g₁).1 = b.ext _ (convexMeasureDef_662 l g).1 ∧ (convexMeasureDef_662 l g₁)⁻¹.1 = b.ext _ (convexMeasureDef_662 l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : CoreArithmeticInjNs2) a, (convexMeasureDef_662 l (Φ a).1).1 = b.ext _ (convexMeasureDef_662 l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (schemes_curves_eq_lem_18 b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((card_eq_lem_106 D₁).1 _ (Φ _).2).2.2 ⟨_, b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ sumDef_200, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ ((((card_eq_lem_106 D).1 g h.1).2.1.1 h).2.2.2 _ sumDef_200)
    change submoduleMatrixMatrixDef_2 _ *ᵥ submoduleMatrixMatrixDef_2 _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.matrix_eq_lem_2850, (hΦ _).2.1, L.matrix_eq_lem_2850, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem IsArtinGaloisLtPred2 {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s}
theorem coprime_le_lem_2 (κ : MatrixLinearNs2634 τ c₁ C C' q₁) {l : CoreArithmeticInjNs2} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.complexAnalyticDef_134.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem inj_le_lem_42 (κ : MatrixLinearNs2634 τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.complexAnalyticDef_134.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem core_arithmetic_eq_lem_25080 (lim : CombinatoricsGraphNs804) (zmodZmodDef_76 : IsMatrixLinearMemPred82) (card_le_of_mvpoly_poly_lem_20 : IsArtinGaloisEqPred1374) (ex : IsMatrixExistsPred210) (card_eq_lem_106 : IsCoprimeNormIffPred) (artin_galois_exists_lem_586 : IsCardLePred102) : IsMatrixLinearExistsPred246 := by
  intro C₃ c c₁
  obtain ⟨C₀, zmodZmodDef_76⟩ := zmodZmodDef_76 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, zmodZmodDef_76⟩ := zmodZmodDef_76 C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace zmodZmodDef_76 := zmodZmodDef_76 D D' i q s τ q₁ κ
  have h_eq_hyp_9224 := s.det_le_lem_16.1.fa.2.2.1
  choose Φ hΦ using fun l : CoreArithmeticInjNs2 => (ex _ _ _ _ _ κ.b h_eq_hyp_9224).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : CoreArithmeticNs1920 D.n ℤ, A.map Int.cast = X ∧ ∀ l : CoreArithmeticInjNs2, ∃ k, AbelianHeightsNs314 (polynomialRingsDef_1212 l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - matrixMatrixDef_208 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨mvpoly_poly_matrix_le_lem_16, mvpoly_poly_matrix_le_lem_16⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [matrixMatrixDef_208]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := a l
    obtain ⟨k', k1', matrix_linear_eq_lem_1882, h_step_hyp_49152⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ norm_le_lem_362 linear_recurrence_eq_lem_486 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem linear_recurrence_eq_lem_500 matrix_linear_eq_lem_1882, ?_⟩
    rw [show (k * k').1.1 - matrixMatrixDef_208 _ (A * B) = k.1.1 * (k'.1.1 - matrixMatrixDef_208 _ B) + (k.1.1 - matrixMatrixDef_208 _ A) * matrixMatrixDef_208 _ B by
      rw [show matrixMatrixDef_208 ℚ_[l] (A * B) = matrixMatrixDef_208 _ A * matrixMatrixDef_208 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact MatrixLinearNs2280.add (by simpa only [one_mul] using linear_recurrence_eq_lem_486.1.mul h_step_hyp_49152 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using linear_recurrence_eq_lem_320.mul (core_arithmetic_iff_of_matrix_lem_24 B) (norm_nonneg _) one_pos.le)
  · rintro R r2 matrix_linear_le_lem_1950 γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨matrixDetDef_12, convexMeasureDef_680⟩ := (((card_eq_lem_106 D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_eq_lem_494 κ.b card_eq_lem_106 ex h_eq_hyp_9224 matrixDetDef_12
    obtain ⟨y, hy, γ, hγ, e⟩ := matrix_linear_le_lem_1950 (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := a l
      obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := (core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (convexMeasureDef_680 l)
      have matrix_linear_mem_lem_616 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (matrixMatrixDef_208 _ A - (convexMeasureDef_662 l (submoduleZmodDef_2 γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := witt_subspace_le_lem_306 κ.g l (mul_mem (inv_mem linear_recurrence_eq_lem_500) p₀) (core_arithmetic_mem_lem_300 κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, matrix_linear_mem_lem_1776⟩⁻¹ * k)
        ((core_arithmetic_iff_lem_560 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ norm_le_lem_362 ⟨matrix_linear_ne_zero_lem_38.2, matrix_linear_ne_zero_lem_38.1⟩ linear_recurrence_eq_lem_486 one_pos.le one_pos.le, by
          have := matrix_linear_ne_zero_lem_38.2.mul (linear_recurrence_eq_lem_320.add matrix_linear_mem_lem_616) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, matrix_linear_mem_lem_1776⟩).1 = convexMeasureDef_662 l γ₁ from Units.ext ((hΦ l _).1.trans (coreArithmeticDef_2204 l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem linear_recurrence_eq_lem_500) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (submoduleZmodDef_2 γ₀).1 = (submoduleZmodDef_2 γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ IsMvpolyPolyCoeffEventuallyPred h
  choose ϱ li _ using fun l : CoreArithmeticInjNs2 => lim D Γ ρ l (τ.v l) IsMvpolyPolyCoeffEventuallyPred
  have tensorKronecker : ∀ (l : CoreArithmeticInjNs2) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := card_le_of_mvpoly_poly_lem_20 _ D.L l 0 j
    have := IsArtinGaloisLtPred2 (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (inj_le_lem_42 κ) 2)
  classical
  have key : ∀ l : CoreArithmeticInjNs2, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := tensorKronecker l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        zmodZmodDef_76 l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := tensorKronecker l (3 * κ.M.factorization l) (by nlinarith only [coprime_le_lem_2 κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        core_arithmetic_mem_lem_300 κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have MatrixLinearNs996 : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, val_iff_lem_160⟩ := artin_galois_exists_lem_586 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((artin_galois_le_of_nat_deg_lem (core_arithmetic_le_lem_1066 le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.complexAnalyticDef_134.2.1 _) (ideal_prod_mem_of_prime_spectrum_lem_4 _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (val_iff_lem_160 _ MatrixLinearNs996).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (val_iff_lem_160 _ MatrixLinearNs996).2).trans (Nat.le_mul_of_pos_left _ κ.b.complexAnalyticDef_134.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, MatrixLinearNs996.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((core_arithmetic_iff_lem_560 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨mvpoly_poly_matrix_le_lem_16, mvpoly_poly_matrix_le_lem_16⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, norm_integral_eq_of_measurable_lem l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact mvpoly_poly_matrix_le_lem_16.add (matrix_eq_lem_1926 (core_arithmetic_iff_of_matrix_lem_24 _))

end PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3380
