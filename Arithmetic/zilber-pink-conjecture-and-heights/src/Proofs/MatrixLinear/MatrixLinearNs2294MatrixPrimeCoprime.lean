import Proofs.CoreArithmetic.MatrixLinearNs2294ProdLePred14
import Proofs.MatrixLinear.MatrixLinearNs2294PolynomialRingsNs756

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A Complex IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ArtinGaloisNs3002)
variable {D : PolynomialRingsNs280} {l p : ℕ} {𝔱 T : MatrixLinearNs1520 D.n} {H : ArtinGaloisNs1828 D.n l} {P : CoreArithmeticNs1920 D.n ℂ} {k : Fin D.n} {θ : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_prime_coprime_eq_lem (x) : mvpoly_poly_eq_lem_10 (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ x) = coeff_deg_sum_mem_lem θ *ᵥ mvpoly_poly_eq_lem_10 x := funext fun i => by simp [coeff_deg_sum_mem_lem, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_10, mulVec, dotProduct]
theorem inj_eq_zero_lem_28 {u x} (h : x ∈ IsMatrixLinearExistsPred476 H) : artin_galois_eq_lem_1714 H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [artin_galois_eq_lem_1714, mulVec_diagonal, e, MatrixLinearNs2.matrix_linear_eq_lem_5506]
  · simp [artin_galois_eq_lem_1714, mulVec_diagonal, h i e]
theorem convex_measure_eq_lem_6694 {n} : Function.Injective (coeff_deg_sum_mem_lem (n := n)) := Matrix.map_injective Rat.cast_injective
theorem prod_mem_lem_298 {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    complex_analytic_eq_lem_4 (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [complex_analytic_eq_lem_4, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => MatrixLinearNs2.sum_prod_mem_lem_58 (ν o) w (ζ o))
theorem MatrixLinearNs1644.mvpolyPolyDef_720 {s op m ν h u h_step_hyp_23374} (d : MatrixLinearNs1644 D 𝔱 H P) (r : MatrixLinearNs2754 H s op m ν h) (IsNormAbsLtPred : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, PolynomialRingsNs756 P σ a k)
    (f : H.wt k ≠ 0) (hT : core_arithmetic_le_lem T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ artin_galois_le_lem_2990 o ∨ v = P *ᵥ artin_galois_le_lem_2990 (op o)})
    (a : coeff_deg_sum_mem_lem θ * P = P * artin_galois_eq_lem_1714 H u) (z : ∀ a σ, PolynomialRingsNs756 P σ a k → H.wt a ⬝ᵥ h_step_hyp_23374 = 0)
    (b : ∀ w, (∀ (σ : LinearRecurrenceNs94) V, MatrixLinearNs2518 H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ h_step_hyp_23374 = 0) → complex_analytic_eq_lem_4 u w = 1) :
    complex_analytic_eq_lem_4 u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, PolynomialRingsNs756 P σ a k ∧ H.wt a = v}, Commute (artin_galois_eq_lem_1714 H u) g) ∧ (∀ x ∈ D.submoduleAbsDef T D.y₀, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ x = x) ∧
      ∀ r M α, CoreArithmeticNs3762.CoreArithmeticNs3258 D r M T α → Commute α θ := by
  have matrix_linear_mem_lem_1776 : ∀ (σ : LinearRecurrenceNs94) V, MatrixLinearNs2518 H H (P⁻¹ * P.map σ) V → ∀ a τ, PolynomialRingsNs756 P τ a k → H.wt a ⬝ᵥ V *ᵥ h_step_hyp_23374 = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.sum_eq_lem_42 c, z j _ (d.matrix_linear_ne_zero_lem_776 (d.matrix_linear_eq_lem_5076 c ((d.sj σ).sqrt_norm_le_lem_4 c ((d.sj τ).matrix_linear_ne_zero_lem_306 e f))) e f)]
  have matrix_linear_ne_zero_lem_38 : ∀ a, (∃ τ, PolynomialRingsNs756 P τ a k) → complex_analytic_eq_lem_4 u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, matrix_linear_mem_lem_1776 σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ x ∈ IsMatrixLinearExistsPred476 H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, PolynomialRingsNs756 P τ a k) → P *ᵥ artin_galois_le_lem_2990 a ∈ W) → core_arithmetic_le_lem T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((IsNormAbsLtPred _).1 ⟨o, u, .inl rfl⟩), e _ ((IsNormAbsLtPred _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ IsMatrixLinearExistsPred476 H, coeff_deg_sum_mem_lem θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, inj_eq_zero_lem_28 c]
  refine ⟨matrix_linear_ne_zero_lem_38 k ⟨_, d.matrix_linear_eq_lem_1546 (σ := .refl ℂ) rfl⟩, fun g => MatrixLinearNs2.matrix_linear_prop_lem_938 (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => inj_ne_zero_lem_10 ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => convex_measure_eq_lem_6694 ?_⟩
  · exact (MatrixLinearNs2.matrix_linear_eq_lem_13710 u i x).trans (by rw [← v, matrix_linear_ne_zero_lem_38 c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (coeff_deg_sum_mem_lem θ).mulVecLin LinearMap.id) fx (fun a' e => show coeff_deg_sum_mem_lem θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, artin_galois_eq_lem_1714, MatrixLinearNs2.matrix_linear_eq_lem_9580, matrix_linear_ne_zero_lem_38 a' e, Units.val_one, one_smul]) (M.matrix_linear_iff_lem_426 c.2)
    have t := fx _ (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2))
    rw [d.IsMatrixDetNeZeroPred8] at t
    rw [show mvpoly_poly_eq_lem_10 (x - D.y₀) = mvpoly_poly_eq_lem_10 x - mvpoly_poly_eq_lem_10 D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [matrix_prime_coprime_eq_lem, ← sub_left_inj (a := mvpoly_poly_eq_lem_10 D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = coeff_deg_sum_mem_lem θ *ᵥ (mvpoly_poly_eq_lem_10 x - mvpoly_poly_eq_lem_10 D.y₀)).trans this
  · have k : P⁻¹ * (coeff_deg_sum_mem_lem α * P) * artin_galois_eq_lem_1714 H u = artin_galois_eq_lem_1714 H u * (P⁻¹ * (coeff_deg_sum_mem_lem α * P)) := matrix_linear_eq_lem_10736.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), MatrixLinearNs2.matrix_linear_eq_lem_9764, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := matrix_linear_exists_lem_16 d.σ (V *ᵥ h_step_hyp_23374)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.artinGaloisDef_58, matrix_linear_eq_zero_lem_94 d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.artinGaloisDef_58, matrix_eq_lem_1394 co.1, co.2, matrix_linear_mem_lem_1776 σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : coeff_deg_sum_mem_lem α *ᵥ P *ᵥ y = P *ᵥ y := M.submodule_le_lem_38 (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (coeff_deg_sum_mem_lem α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (convex_measure_iff_lem_52.2 fun φ => c _ fun x v => by
            rw [matrix_eq_lem_1910, ← M.artin_galois_eq_lem_4490, ← LT.matrix_linear_eq_lem_13454, ← artin_galois_eq_lem_5694, det_sum_eq_of_matrix_lem, show B D.L _ _ = 0 from t (M.submodule_le_lem_132 v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have matrix_linear_le_lem_2088 := matrix_iff_lem_156.1 ((d.artinGaloisDef_58.core_arithmetic_eq_lem_90 d.r).mul ((core_arithmetic_eq_lem_794 hk).mul d.artinGaloisDef_58)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.convex_measure_le_lem_54, matrix_mem_lem_184 co.1] at matrix_linear_le_lem_2088
      have := matrix_linear_eq_lem_10736.1 matrix_linear_le_lem_2088 i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : coeff_deg_sum_mem_lem θ = P * artin_galois_eq_lem_1714 H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * coeff_deg_sum_mem_lem α * P * artin_galois_eq_lem_1714 H u * P⁻¹ + P * artin_galois_eq_lem_1714 H u * P⁻¹ * coeff_deg_sum_mem_lem α * d.r

theorem matrix_linear_ne_zero_of_prime_lem_6 {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem IsAbsExistsPred358 {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := MatrixLinearNs1452.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => matrix_linear_ne_zero_of_prime_lem_6 b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : IsNcardAbsExistsPred22) (e : Loc p)
include w
theorem val_lt_of_mvpoly_poly_lem_10 {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (core_arithmetic_eq_lem_20546 w e).2.2.1]; exact Ideal.mem_span_singleton
theorem matrix_linear_iff_lem_78 {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← val_lt_of_mvpoly_poly_lem_10 w, map_sub, sub_eq_zero]
theorem matrix_linear_eq_zero_lem_1408 {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.artinGaloisDef_1360 a) = residue e.W (e.artinGaloisDef_1360 b) :=
  (matrix_linear_iff_lem_78 w e).2 (map_sub e.artinGaloisDef_1360 a b ▸ schemes_curves_dvd_lem_12 e.artinGaloisDef_1360 ((matrix_linear_iff_lem_78 w e).1 h))
theorem val_eq_zero_lem_4 : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((val_lt_of_mvpoly_poly_lem_10 w e).2 dvd_rfl)
theorem poly_eq_zero_of_matrix_sum_lem (k : IsMatrixLinearExistsPred364) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.artinGaloisDef_1360 t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.artinGaloisDef_1360 d = d ∧
    ∀ d' s, e.artinGaloisDef_1360 d' = d' → residue e.W d' = residue e.W d → s ^ 2 = IsProdLePred14 e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), IsProdLePred14 e z = s ∧
      IsProdLePred14 e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.artinGaloisDef_1360 ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using matrix_linear_ne_zero_of_prime_lem_6 e.v.hp.1 (val_eq_zero_lem_4 w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.artinGaloisDef_1360 ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := inj_eq_lem_184 e ((s1 ((IsProdLePred14 e).comp e.artinGaloisDef_1360)).trans (by
    have u0 := (t.isUnit.map (IsProdLePred14 e)).ne_zero
    have u1 : IsProdLePred14 e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (IsProdLePred14 e)).ne_zero
    have core_arithmetic_eq_lem_20322 : 1 + IsProdLePred14 e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have witt_subspace_eq_lem_2272 := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have h_le_hyp_2028 : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, h_le_hyp_2028, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (witt_subspace_eq_lem_2272 ▸ div_ne_zero t1 t2)) ((matrix_linear_iff_lem_78 w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (matrix_linear_iff_lem_78 w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (matrix_linear_iff_lem_78 w e).2 (by simpa using o)⟩
  have polynomial_rings_le_lem_1078 := matrix_linear_eq_zero_lem_1408 w e o
  rw [map_mul e.artinGaloisDef_1360, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at polynomial_rings_le_lem_1078
  rw [map_mul, witt_subspace_eq_lem_2272, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have witt_subspace_eq_lem_336 : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have core_arithmetic_exists_lem_182 : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have witt_subspace_eq_lem_3180 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have witt_subspace_le_lem_560 : e.artinGaloisDef_1360 z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, h_le_hyp_2028, one_mul, ← map_pow, inj_eq_lem_184 e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at polynomial_rings_le_lem_1078
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at polynomial_rings_le_lem_1078
  refine ⟨z, x * y⁻¹, ε, rfl, witt_subspace_eq_lem_3180 _, (witt_subspace_eq_lem_3180 _).trans n.2.2.2, inj_eq_lem_184 e ((witt_subspace_eq_lem_3180 ((IsProdLePred14 e).comp e.artinGaloisDef_1360)).trans ?_)⟩
  rw [RingHom.comp_apply, witt_subspace_le_lem_560]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (witt_subspace_eq_lem_3180 (IsProdLePred14 e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
