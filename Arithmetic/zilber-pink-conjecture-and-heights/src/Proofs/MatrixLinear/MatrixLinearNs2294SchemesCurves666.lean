import Proofs.MatrixLinear.MatrixLinearNs2294MatrixPrimeCoprime

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A Complex IsLocalRing Filter
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ArtinGaloisNs3002)
variable {n l p : ℕ}

def schemesCurvesDef_666 (H : ArtinGaloisNs1828 n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def IsMultiplicativeSpectrumPoint (e : Loc p) (H : ArtinGaloisNs1828 n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.artinGaloisDef_1360 (complex_analytic_eq_lem_4 u v) = (complex_analytic_eq_lem_4 u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((complex_analytic_eq_lem_4 u (H.wt a)).1 - complex_analytic_eq_lem_4 u (H.wt b))) ∧
    IsUnit ((complex_analytic_eq_lem_4 u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem sum_exists_lem_6 (w : IsNcardAbsExistsPred22) (e : Loc p) {H : ArtinGaloisNs1828 n l} {s op m ν h k ν₁} (r : MatrixLinearNs2754 H s op m ν h) (hk : k ∈ s) (h_dvd_hyp_108 : 8 < p)
    (g : ∀ t, schemesCurvesDef_666 H ν t ≠ 0 → (2 : ResidueField e.W) ^ (schemesCurvesDef_666 H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {h_step_hyp_11688 : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.artinGaloisDef_1360 (u k) = u k) (core_arithmetic_eq_lem_20322 : ∀ v, residue e.W (complex_analytic_eq_lem_4 u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (wittMvpolyPolyDef_84 : complex_analytic_eq_lem_4 u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((h_step_hyp_11688 ^ j).1 - 1))
    (matrix_linear_mem_lem_1776 : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.artinGaloisDef_1360 (ζ o) = ζ o)
    (matrix_linear_ne_zero_lem_38 : residue e.W (ζ k) = residue e.W h_step_hyp_11688 ^ (ε k : ℤ) ∧ e.artinGaloisDef_1360 (ζ k) = (ζ k)⁻¹.1) : IsMultiplicativeSpectrumPoint e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using matrix_linear_ne_zero_of_prime_lem_6 e.v.hp.1 (val_eq_zero_lem_4 w e) two_ne_zero (by simpa using h_dvd_hyp_108.trans' (by norm_num))
  have c := r.artin_galois_exists_lem_268 k (r.IsMvpolyPolyCoeffNeZeroPred k hk)
  have L : ∀ v, complex_analytic_eq_lem_4 (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = complex_analytic_eq_lem_4 u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [MatrixLinearNs2.matrix_linear_eq_lem_3816, prod_mem_lem_298]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have PolynomialRingsNs1332 : complex_analytic_eq_lem_4 u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, wittMvpolyPolyDef_84, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.sum_eq_lem_42 hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have card_iff_lem_18 : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.artinGaloisDef_1360 (complex_analytic_eq_lem_4 u' v) = (complex_analytic_eq_lem_4 u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, poly_coeff_val_exists_lem u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.artinGaloisDef_1360 : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext matrix_linear_ne_zero_lem_38.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.artinGaloisDef_1360 : e.W →* e.W) (ζ o) = ζ o from Units.ext (matrix_linear_mem_lem_1776 o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, card_iff_lem_18, _root_.zpow_mul, ← matrix_linear_ne_zero_lem_38.1, ← card_iff_lem_18, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← PolynomialRingsNs1332, sub_eq_add_neg, ← neg_smul, MatrixLinearNs2.matrix_linear_eq_lem_9764]
    simp only [complex_analytic_eq_lem_4, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), MatrixLinearNs2.matrix_linear_eq_lem_9764, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := matrix_linear_eq_zero_lem_1408 w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.artinGaloisDef_1360, map_one, one_mul] at z'
    have linear_recurrence_eq_lem_476 : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.IsMvpolyPolyCardExistsPred10 a; have := c.IsMvpolyPolyCardExistsPred10 b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have IsSchemesCurvesNeZeroPred10 : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have sumDef_200 : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [schemesCurvesDef_666, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.sum_eq_lem_42 a t b, mul_zero], (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [schemesCurvesDef_666, Finset.sum_eq_zero fun o t => by rw [sumDef_200 o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, core_arithmetic_eq_lem_20322, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, linear_recurrence_eq_lem_476]; simp) fun q => by
          rw [card_iff_lem_18, (matrix_linear_mem_lem_1776 o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], IsSchemesCurvesNeZeroPred10, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [schemesCurvesDef_666, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [PolynomialRingsNs1332, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem matrix_linear_eq_lem_13900 {n l} (H : ArtinGaloisNs1828 n l) (u : Fin l → e.Wˣ) : mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 H u) = artin_galois_eq_lem_1714 H fun k => Units.map (IsProdLePred14 e.toLoc : e.W →* ℂ) (u k) := matrix_linear_eq_lem_7734 H (IsProdLePred14 e.toLoc) u
variable (e) in
def MatrixLinearNs1586 : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.artinGaloisDef_1360 z = z → ∃ (θ : CoreArithmeticNs1920 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), CoreArithmeticNs170 D p θ ∧
  mvpoly_poly_eq_lem_4 θ D.y₀ = D.y₀ ∧ coeff_deg_sum_mem_lem θ * e.P₀ = e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) ∧ (∀ k, e.artinGaloisDef_1360 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (complex_analytic_eq_lem_4 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : LinearRecurrenceNs94) V, MatrixLinearNs2518 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → complex_analytic_eq_lem_4 u w = 1)
variable {s op m ν h k T} (t : AbelianHeightsNs16 e) (r : MatrixLinearNs2754 e.H₀ s op m ν h) (IsNormAbsLtPred : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, PolynomialRingsNs756 e.P₀ σ a k) (sumDef_80 : k ∈ s)
  (hT : core_arithmetic_le_lem T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ artin_galois_le_lem_2990 o ∨ v = e.P₀ *ᵥ artin_galois_le_lem_2990 (op o)})
include t r IsNormAbsLtPred sumDef_80
theorem AbelianHeightsNs16.IsCoreArithmeticExistsPred22 (core_arithmetic_eq_lem_20546 : IsMatrixLinearExistsPred364) (h_dvd_hyp_108 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.artinGaloisDef_1360 (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : IsPolynomialRingsEqPred490 D.n e.W) (k : ℕ),
      (∀ (σ : LinearRecurrenceNs94) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.artinGaloisDef_1360 (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : IsPolynomialRingsEqPred490 D.n ℚ) (x' : IsPolynomialRingsEqPred490 D.n e.W), mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.artinGaloisDef_1360 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, PolynomialRingsNs756 e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      mvpoly_poly_eq_lem_10 y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ ∧
      mvpoly_poly_eq_lem_10 y - mvpoly_poly_eq_lem_10 D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ artin_galois_le_lem_2990 o ∨ v = e.P₀ *ᵥ artin_galois_le_lem_2990 (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.artinGaloisDef_1360 (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : LinearRecurrenceNs94, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (IsProdLePred14 e.toLoc (ζ o)) = IsProdLePred14 e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.IsMvpolyPolyCoeffNeZeroPred k sumDef_80
  have val_eq_of_prime_lem_22 : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.artinGaloisDef_1360 b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ matrix_linear_ne_zero_of_prime_lem_6 e.v.hp.1 (val_eq_zero_lem_4 t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.artinGaloisDef_1360, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := val_eq_of_prime_lem_22 2 two_ne_zero (by omega)
  choose! polynomial_rings_eq_lem m1 log_sum_prod_exists_lem using fun o u => val_eq_of_prime_lem_22 (m o) (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).ne (hm o u)
  choose! mvpoly_poly_det_exists_lem_2 d1 d2 using fun o u => poly_eq_zero_of_matrix_sum_lem t.w e.toLoc core_arithmetic_eq_lem_20546 (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have coreArithmeticDef_730 : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.artin_galois_exists_lem_268 _ (r.artin_galois_exists_lem_268 o u).matrix_linear_ne_zero_lem_6).mvpoly_poly_eq_lem_14, (r.artin_galois_exists_lem_268 o u).mvpoly_poly_eq_lem_14, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)
    have c1 := c.core_arithmetic_eq_lem_9840
    have c2 := c.two
    have := r.sum_eq_lem_42 v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, core_arithmetic_le_lem_1694, y2⟩ := ap {a | ∃ σ, PolynomialRingsNs756 e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * mvpoly_poly_det_exists_lem_2 (op a) * polynomial_rings_eq_lem (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 (d.matrix_linear_eq_lem_5076 q ((d.sj σ).sqrt_norm_le_lem_4 q ((d.sj _).matrix_linear_ne_zero_lem_306 u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, log_sum_prod_exists_lem _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((IsNormAbsLtPred i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((IsNormAbsLtPred i).1 ⟨_, a.1, .inr (coreArithmeticDef_730 i a.2).symm⟩)]⟩
  have mvpoly_poly_tot_deg_exists_lem_18 : MatrixLinearNs2466 e.P₀ fun i => IsProdLePred14 e.toLoc (y i) := by have := d.matrix_linear_mem_lem_54 a₁; rwa [core_arithmetic_le_lem_1694, d.convex_measure_le_lem_54] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.matrix_linear_exists_lem_898
  have norm_sum_eq_lem_28 := d.sum_ne_zero_of_abs_lem r m₀ (fun o u => n₀ o (r.IsMvpolyPolyCoeffNeZeroPred o u)) mvpoly_poly_tot_deg_exists_lem_18
  have c₀ := d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 (submodule_iff_lem_144 m₀))
  have r₀ := d.matrix_linear_mem_lem_54 a₀
  choose! IsCoreArithmeticLePred110 sumDef_606 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun o u => computable_abs_exists_lem t.w e.toLoc (c := polynomial_rings_exists_lem_10 e.H₀ o (e.P₀⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀))) (by
    rw [mvpoly_poly_iff_lem_172, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (core_arithmetic_mem_of_matrix_lem_60 (t.artinGaloisDef_934 (A := e.K) fun w => w.1.2).2 (fun j => LT.matrix_linear_eq_lem_13572 a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.IsMvpolyPolyCoeffNeZeroPred o u)) (d.matrix_linear_ne_zero_lem_254 r₀ c₀ (d.matrix_linear_eq_lem_1546 t.sumDef_8.1))
  generalize e.P₀⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, artinGaloisDef_632, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually norm_sum_eq_lem_28).and
      (eventually_all.2 fun o => eventually_gt_atTop (IsCoreArithmeticLePred110 o).toNat)).exists
  have suppCoeffSumDef_2 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (tensorLiouvilleDef_20 e.toLoc)
  push_cast at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have hx : ∀ o ∈ s, IsProdLePred14 e.toLoc (p * (sumDef_606 o * p ^ (N - IsCoreArithmeticLePred110 o - 1).toNat)) = p ^ N * polynomial_rings_exists_lem_10 e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [linear_recurrence_eq_lem_500 o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (tensorLiouvilleDef_20 e.toLoc)]
    congr 2; omega
  have linear_recurrence_eq_lem_228 : IsProdLePred14 e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (IsProdLePred14 e.toLoc) f1)
  have matrix_linear_mem_lem_616 : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * polynomial_rings_exists_lem_10 e.H₀ o x₀) ^ 2 + m o / 2 * IsProdLePred14 e.toLoc (y o) * IsProdLePred14 e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, matrix_linear_mem_lem_1776 o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 matrix_linear_eq_lem_9940 using fun o u => d2 o u ((p * (sumDef_606 o * p ^ (N - IsCoreArithmeticLePred110 o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, linear_recurrence_eq_lem_486 o u, f2, (y2 _).1]) (by
      have witt_subspace_eq_lem_336 := (matrix_linear_iff_lem_78 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have core_arithmetic_exists_lem_182 := (matrix_linear_iff_lem_78 t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at witt_subspace_eq_lem_336
      rw [if_neg (on o u), coreArithmeticDef_730 o (r.IsMvpolyPolyCoeffNeZeroPred o u), if_pos ⟨u, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).matrix_linear_ne_zero_lem_6⟩] at core_arithmetic_exists_lem_182
      rw [map_add, map_pow, map_mul, map_natCast, val_eq_zero_lem_4 t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * polynomial_rings_eq_lem o * mvpoly_poly_det_exists_lem_2 o) * f1 + mvpoly_poly_det_exists_lem_2 o * m1 o u))
    (by rw [matrix_linear_mem_lem_616 o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, linear_recurrence_eq_lem_228, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.IsAbsExistsPred256 (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, PolynomialRingsNs756 e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * polynomial_rings_exists_lem_10 e.H₀ o x₀)
    (fun i => IsProdLePred14 e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (sumDef_606 o * p ^ (N - IsCoreArithmeticLePred110 o - 1).toNat) : e.W)).1 (by
        simp [val_eq_zero_lem_4 t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (IsProdLePred14 e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((IsNormAbsLtPred _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((IsNormAbsLtPred _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, matrix_linear_mem_lem_616 o u, ?_, ?_⟩
      · simpa [← e1 o u, linear_recurrence_eq_lem_228, div_eq_mul_inv] using matrix_exists_lem_114 e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using matrix_exists_lem_114 e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, artinGaloisDef_632, g, g1, ζ, ε, ?_, ?_, matrix_linear_eq_lem_9940, fun σ o u => ?_⟩
  · rw [matrix_linear_ne_zero_lem_38, g2 _ (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [matrix_linear_ne_zero_lem_38, mulVec_add, d.IsMatrixDetNeZeroPred8, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have polyDef_88 : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (polynomial_rings_exists_lem_10 e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (IsProdLePred14 e.toLoc (y o) • artin_galois_le_lem_2990 o + IsProdLePred14 e.toLoc (y (op o)) • artin_galois_le_lem_2990 (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.sum_eq_lem_42 a u b]; simp, (r.co o).2,
      (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.matrix_linear_exists_lem_626 σ o
  obtain ⟨_, q'⟩ := (IsNormAbsLtPred o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', core_arithmetic_exists_lem_182⟩ := (IsNormAbsLtPred o₁).2 ⟨_, d.matrix_linear_ne_zero_lem_776 q q' f⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := d.artinGaloisDef_1372 r r₀ c₀ mvpoly_poly_tot_deg_exists_lem_18 u u' (core_arithmetic_exists_lem_182.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [polyDef_88 o u, polyDef_88 o' u', e2 o u, e2 o' u', artin_galois_eq_lem_8172, map_add, artin_galois_eq_lem_8172, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, matrix_linear_mem_lem_616 o u, matrix_linear_mem_lem_616 o' u', map_add, matrix_linear_lt_lem_352, map_pow, map_mul, mul_pow, matrix_linear_le_lem_2088, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem AbelianHeightsNs16.mvpolyPolyDef_720 (norm_sum_eq_lem_28 : MatrixLinearNs1586 e) {h_step_hyp_23374} (z : ∀ a σ, PolynomialRingsNs756 e.P₀ σ a k → e.H₀.wt a ⬝ᵥ h_step_hyp_23374 = 0) {b : e.Wˣ} (c : e.artinGaloisDef_1360 b = b) : ∃ (θ : CoreArithmeticNs1920 D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    CoreArithmeticNs170 D p θ ∧ coeff_deg_sum_mem_lem θ * e.P₀ = e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) ∧ (∀ k, e.artinGaloisDef_1360 (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (complex_analytic_eq_lem_4 u w).1 - (b ^ (w ⬝ᵥ h_step_hyp_23374)).1) ∧
      complex_analytic_eq_lem_4 u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, PolynomialRingsNs756 e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u)) g) ∧
      (∀ x ∈ D.submoduleAbsDef T D.y₀, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ x = x) ∧ ∀ α, CoreArithmeticNs3762.CoreArithmeticNs3258 D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, polynomial_rings_le_lem_1128⟩ := norm_sum_eq_lem_28 h_step_hyp_23374 b 1 c
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := t.d.mvpolyPolyDef_720 r IsNormAbsLtPred (r.IsMvpolyPolyCoeffNeZeroPred k sumDef_80) hT (a2.trans (congrArg _ (matrix_linear_eq_lem_13900 _ _))) z fun w q =>
    Units.ext ((core_arithmetic_eq_lem_6170 _ _ _).symm.trans (by rw [(polynomial_rings_le_lem_1128 w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (polynomial_rings_le_lem_1128 w).1, Units.ext (inj_eq_lem_184 e.toLoc ((core_arithmetic_eq_lem_6170 _ _ _).trans (by rw [mvpoly_poly_eq_lem_1986]; simp))),
    fun g q => matrix_linear_eq_lem_13900 e.H₀ u ▸ polynomial_rings_eq_lem_4406 g (core_arithmetic_le_lem_1444 (fun i a b _ _ => matrix_linear_ne_zero_lem_592 a b (Subring.mem_top _)) q), polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690 _ _⟩
omit t r IsNormAbsLtPred sumDef_80 hT
theorem matrix_linear_eq_lem_1378 (w : IsNcardAbsExistsPred22) (core_arithmetic_eq_lem_20546 : IsMatrixLinearExistsPred364) (ap : CoreArithmeticNs1770) (core_arithmetic_ne_zero_lem_632 : IsPrimeExistsPred38) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (polynomial_rings_eq_lem_2330 : IsValExistsPred30) (rk : IsSubmoduleAbsIffPred16) : normSumDef_14 := fun D C g IsCoreArithmeticExistsPred526 => by
  classical
  have d := matrix_linear_eq_lem_8002 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.matrix_linear_exists_lem_1036 f
  choose h hh using fun o => matrix_linear_exists_lem_16 d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := cont_eq_zero_lem core_arithmetic_eq_lem_20546 (fun (J : Finset _) π => MatrixLinearNs1998 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ artin_galois_le_lem_2990 i = if i ∈ J then artin_galois_le_lem_2990 i else 0)
    (fun J π π' a b => sub_eq_zero.1 (MatrixLinearNs1998.InjMvpolyPolyStruct g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (artin_galois_le_lem_2990 i) = artin_galois_le_lem_2990 i := funext fun j => show σ (artin_galois_le_lem_2990 i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← artin_galois_eq_of_matrix_lem_80, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₃, -, h₃⟩ := norm_sum_eq_lem_28 D C g IsCoreArithmeticExistsPred526
  obtain ⟨ν₁, c₄, h₄⟩ := IsAbsExistsPred358 (schemesCurvesDef_666 g.H₀ ν)
  obtain ⟨h_step_hyp_20200, -, h₅, -⟩ := d.σ.convexMeasureDef_464
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + 8, by omega, fun p _ e u l F measurableDef_2 i f polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : MatrixLinearNs1586 e := h₃ p e u (by omega)
  subst u
  have t : AbelianHeightsNs16 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (val_eq_zero_lem_4 w e.toLoc)
  have fr := (surj_iff_lem_32 (s := e.toPolynomialRingsNs1658)).1 measurableDef_2.fr.1
  have q := d.matrix_linear_eq_lem_13090 fr measurableDef_2.fr.2.2
  obtain ⟨V, IsMvpolyPolyLtPred22⟩ := q.IsMvpolyPolyLtPred22
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.sqrt_norm_le_lem_4 a₀ f
  obtain ⟨s, r, sumDef_80, IsNormAbsLtPred⟩ := d.abelian_heights_le_lem_94 (fun o f => (polynomial_rings_eq_lem_2330 D _ _ _ _ IsCoreArithmeticExistsPred526 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, core_arithmetic_le_lem_4224⟩, W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := polynomial_rings_eq_lem_2330 D _ _ _ _ IsCoreArithmeticExistsPred526 d k f₀
  obtain ⟨k₁, r₁⟩ := d.matrix_linear_exists_lem_626 σ₁ k
  have f₁ := (d.sj σ₁).matrix_linear_ne_zero_lem_306 r₁ f₀
  obtain ⟨T, finrankSubmoduleDef_8, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => core_arithmetic_le_lem_4224 (by rw [d.matrix_linear_exists_lem_1240 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (IsNormAbsLtPred a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 u (d.matrix_linear_eq_lem_5076 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.matrix_linear_ne_zero_lem_776 u r₁ f₀⟩⟩
  obtain ⟨π, cd, h_step_hyp_35446, h_eq_hyp_3556, h_step_hyp_45752⟩ := matrix_linear_iff_of_submodule_lem_24 (det_le_lem_16 e.hH.1) (W := W.map (mvpolyPolyDef_574 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.artin_galois_eq_of_matrix_lem x
    exact ⟨_, abelianHeightsDef_260 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ artin_galois_le_lem_2990 j = artin_galois_le_lem_2990 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := h_eq_hyp_3556 _ (h_step_hyp_35446 (artin_galois_le_lem_2990 j))
    conv_lhs at b => rw [cd.suppSumDef e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.suppSumDef e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have combinatorics_graph_eq_lem_5482 : ∀ j a, IsProdLePred14 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (IsProdLePred14 e.toLoc) *ᵥ artin_galois_le_lem_2990 j) a := fun j a => by simp
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : MatrixLinearNs1762 e.H π i := ⟨matrix_mem_lem_186 ((matrix_eq_lem_114 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (h_eq_hyp_3556 _ (h_step_hyp_35446 x)))),
    fun y => matrix_mem_lem_186 (by
      rw [matrix_eq_lem_114, matrix_eq_lem_114, show mvpolyPolyDef_574 e (ad e.H.L e.W y) = ad e.H.L ℂ (IsProdLePred14 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show IsProdLePred14 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => inj_eq_lem_184 e.toLoc (by
        rw [combinatorics_graph_eq_lem_5482, h_eq_hyp_3556 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, complexAnalyticDef_38, (mulVec_mulVec _ _ _).trans (q.suppSumDef a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨h_step_hyp_11688, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (core_arithmetic_eq_lem_20546.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, absDef_436⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using matrix_linear_ne_zero_of_prime_lem_6 e.v.hp.1 (val_eq_zero_lem_4 w e.toLoc) two_ne_zero (by omega))
  have card_iff_lem_18 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.artinGaloisDef_1360 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← absDef_436]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.artinGaloisDef_1360 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [absDef_436, map_ofNat]))))⟩
  obtain ⟨y, artinGaloisDef_632, g, g1, ζ, ε, core_arithmetic_le_lem_1694, y2, e1, e2⟩ := t.IsCoreArithmeticExistsPred22 r IsNormAbsLtPred sumDef_80 core_arithmetic_eq_lem_20546 (by omega) (fun o u => (h₅ (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u))).trans_lt (by omega))
    (fun o => if o = k then h_step_hyp_11688 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using matrix_linear_mem_lem_1776, fun z => ((matrix_linear_ne_zero_lem_38 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : schemesCurvesDef_666 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [schemesCurvesDef_666, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).mvpoly_poly_eq_lem_14, Finset.sum_empty]; module
      exact ⟨by simpa using (card_iff_lem_18 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.IsMvpolyPolyCoeffNeZeroPred o u)) (by
        rw [← z, (card_iff_lem_18 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, -⟩ := t.mvpolyPolyDef_720 r IsNormAbsLtPred sumDef_80 hT nm (h_step_hyp_23374 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (IsNormAbsLtPred a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.sum_eq_lem_42 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o v)).mvpoly_poly_eq_lem_14, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [absDef_436, map_ofNat])
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := sum_exists_lem_6 w e.toLoc r sumDef_80 (by omega) h₄ (ε := ε) (ζ := ζ) polynomial_rings_eq_lem_4406 (fun v => ((matrix_linear_iff_lem_78 w e.toLoc).2 (polynomial_rings_eq_lem_3516 v)).trans (card_iff_lem_18 _).1) polynomial_rings_exists_lem_690 matrix_linear_ne_zero_lem_38
    (fun o u b => by simpa [b, (card_iff_lem_18 _).1] using e1 o u) (by simpa using e1 k sumDef_80)
  have γ := (convexMeasureDef_464 d.σ).1
  obtain ⟨g', g2, gg⟩ := MatrixLinearNs2.combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, PolynomialRingsNs756 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    core_arithmetic_le_lem_1444 fun i a _ _ c => matrix_linear_le_lem_2054 a (AddSubgroup.mem_top _) c
  have lm := d.artinGaloisDef_58.mul (matrix_iff_lem_156.2 (γ.matrix_linear_prop_lem_1686 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := MatrixLinearNs2.matrix_linear_exists_lem_1462 d.r gg
  have h_step_hyp_18796 := mul_eq_one_comm.1 pp
  have mvpoly_poly_tot_deg_exists_lem_18 := fun σ => linear_recurrence_le_lem r lm pp (fun o => Units.map (IsProdLePred14 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [matrix_linear_eq_lem_13900, artin_galois_eq_lem_1714]; simp only [map_prod, map_zpow, prod_mem_lem_298]] at mvpoly_poly_tot_deg_exists_lem_18
  have ra' : ∀ σ : LinearRecurrenceNs94, (e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← MatrixLinearNs2.matrix_linear_eq_lem_1886, matrix_eq_lem_114, ← mul_assoc (_ * g), mul_assoc _ g, ← (core_arithmetic_le_lem_4402 g g1).eq, ← mul_assoc e.P₀, ← mvpoly_poly_eq_lem_1986, mul_assoc (coeff_deg_sum_mem_lem θ₁), mul_assoc (coeff_deg_sum_mem_lem θ₁),
      mul_assoc (coeff_deg_sum_mem_lem θ₁), Matrix.map_mul, mvpoly_poly_tot_deg_exists_lem_18, show (coeff_deg_sum_mem_lem θ₁).map σ = coeff_deg_sum_mem_lem θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.artinGaloisDef_934 (A := e.w.V.toSubring) (matrix_exists_lem_114 e.toLoc)
  have core_arithmetic_le_lem_2850 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (absDef_436 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 (card_norm_le_of_matrix_lem_2 c.1 (matrix_linear_mem_lem_2114 core_arithmetic_le_lem_2850 (le g1))) fun _ _ => matrix_exists_lem_114 e.toLoc _) (card_norm_le_of_matrix_lem_2 (matrix_linear_mem_lem_2114 core_arithmetic_le_lem_2850 (le g2)) c.2)
  obtain ⟨θ', t1, t2, matrix_linear_le_lem_2088⟩ := core_arithmetic_ne_zero_lem_632 D p e.w _ _ y artinGaloisDef_632 e.v.hp.1 (matrix_iff_lem_156.1 ((lm.mul (matrix_iff_lem_156.2 (matrix_linear_eq_lem_13900 e.H₀ u ▸ MatrixLinearNs2.matrix_linear_ne_zero_lem_616 _))).mul (lm.core_arithmetic_eq_lem_90 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_hyp_18796, one_mul, ← mul_assoc (mvpolyPolyDef_574 e _), ← matrix_eq_lem_114, MatrixLinearNs2.matrix_linear_eq_lem_11394,
      show mvpolyPolyDef_574 e (1 : CoreArithmeticNs1920 D.n e.W) = 1 from map_one (IsProdLePred14 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [core_arithmetic_le_lem_1694, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), h_step_hyp_18796, one_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_13900,
      inj_eq_zero_lem_28 (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := q.coreArithmeticDef_134 (core_arithmetic_le_lem_1444 (fun i a b _ _ => matrix_linear_ne_zero_lem_592 a b (Subring.mem_top _)) g2)
  have artin_galois_eq_lem_1364 : g₀ * mvpolyPolyDef_574 e F = mvpolyPolyDef_574 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, artin_galois_eq_lem_10278, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have absMeasurableDef : ∀ u, mvpolyPolyDef_574 e F * e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H fun k => complex_analytic_eq_lem_4 u (V k)) * (mvpolyPolyDef_574 e F * e.P₀) := fun u => by
    rw [matrix_linear_eq_lem_13900, matrix_linear_eq_lem_13900, IsMvpolyPolyLtPred22.artin_galois_eq_lem_1714]
    exact congrArg (artin_galois_eq_lem_1714 e.H · * _) (funext fun k => Units.ext (core_arithmetic_eq_lem_6170 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.matrix_linear_exists_lem_1036 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 mvpoly_poly_tot_deg_exists_lem_18 ra' en c mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 card_iff_lem_18 hc hh
  refine ⟨T, θ', fun j => (complex_analytic_eq_lem_4 u (e.H.wt j ᵥ* V)).1, π, y, ⟨artinGaloisDef_632, matrix_linear_iff_lem_1258.2 fun φ => ?_⟩, g₀, coreArithmeticDef_2204, finrankSubmoduleDef_8, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, ⟨t2, matrix_linear_le_lem_2088, surj_iff_lem_32.2 (fr.val_lt_lem_128 ((convexMeasureDef_464 e.hH.1).1.matrix_linear_prop_lem_1686 coreArithmeticDef_2204)
    (matrix_iff_lem_156.1 (lm.mul (d.artinGaloisDef_58.core_arithmetic_eq_lem_90 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.mvpoly_poly_le_of_submodule_lem, one_mul, pp]) (by simp only [core_arithmetic_le_lem_1694, ← mulVec_mulVec]) artin_galois_eq_lem_1364), ?_,
      fun a b ne => ?_, fun a z => by simp [z, MatrixLinearNs2.matrix_linear_eq_lem_5506], fun a => ?_⟩, ⟨i, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, by simpa only [← IsMvpolyPolyLtPred22 i k a₀] using witt_subspace_eq_lem_2272⟩, fun ν₂ b tensorKronecker artin_galois_le_lem_2234 => ?_⟩
  · convert convex_measure_iff_lem_52.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [mvpoly_poly_eq_lem_10]
  · rw [artin_galois_eq_lem_1364, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), h_step_hyp_18796, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, absMeasurableDef]
    simp only [artin_galois_eq_lem_1714, matrix_linear_eq_of_matrix_lem_1292, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', core_arithmetic_le_lem_5742⟩ := q.row b
    simpa only [← IsMvpolyPolyLtPred22 _ _ x1, ← IsMvpolyPolyLtPred22 _ _ core_arithmetic_le_lem_5742] using s2 a' b' fun z => ne (q.matrix_linear_eq_lem_4444 x1 core_arithmetic_le_lem_5742 z)
  · obtain ⟨b, x1⟩ := e.hH.1.abs_mem_lem_374 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, core_arithmetic_eq_lem_6166, sub_vecMul, smul_vecMul, ← IsMvpolyPolyLtPred22 i k a₀, ← dotProduct_mulVec, q.polynomial_rings_iff_lem_290 IsMvpolyPolyLtPred22 a₀ ci (r.artin_galois_exists_lem_268 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, core_arithmetic_eq_lem_22156, polynomial_rings_iff_lem_218, mul_zero, sub_zero]
  obtain ⟨h_step_hyp_23374, rfl, x1, -⟩ := q.lift IsMvpolyPolyLtPred22 ν₂
  obtain ⟨θ, v, v1, v2, v3, matrix_linear_le_lem_1238, -, primeSpectrumIdealPrimeDef_4, v6, h_step_hyp_39770⟩ := t.mvpolyPolyDef_720 r IsNormAbsLtPred sumDef_80 hT nm (h_step_hyp_23374 := h_step_hyp_23374) (fun a σ u => by
    have x0 := (IsMvpolyPolyLtPred22.sum_eq_lem_42 a₀ h_step_hyp_23374).trans tensorKronecker.1
    rcases complexAnalyticDef_128 σ with ⟨o, z, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ | core_arithmetic_le_lem_5742
    · obtain rfl := d.matrix_linear_ne_zero_lem_326 u (d.lin_indep_eq_lem_48 core_arithmetic_le_lem_5916) f₀
      exact core_arithmetic_le_lem_5742.elim (fun core_arithmetic_le_lem_5742 => core_arithmetic_le_lem_5742 ▸ x0) fun core_arithmetic_le_lem_5742 => by rw [MatrixLinearNs2.matrix_linear_eq_zero_lem_1654 core_arithmetic_le_lem_5742, x0, neg_zero]
    by_cases! o : ∃ j, (mvpolyPolyDef_574 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (IsMvpolyPolyLtPred22.sum_eq_lem_42 o h_step_hyp_23374).trans (tensorKronecker.2 j (funext fun b => inj_eq_lem_184 e.toLoc ((combinatorics_graph_eq_lem_5482 j b).trans ((congrFun (h_step_hyp_45752 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, core_arithmetic_le_lem_5916, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ artin_galois_le_lem_2990 k)) z
      rw [core_arithmetic_le_lem_5742 z core_arithmetic_le_lem_5916, mulVec_zero, d.matrix_linear_exists_lem_1240 u f₀, mulVec_smul, mulVec_mulVec, q.suppSumDef o (q.matrix_linear_ne_zero_lem_306 o ((d.sj σ).matrix_linear_ne_zero_lem_306 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) artin_galois_le_lem_2234
  refine ⟨θ, _, MatrixLinearSizeNs (u := fun k => complex_analytic_eq_lem_4 v (V k)) fun k => poly_coeff_val_exists_lem v3 _, v1, ?_, fun a a' => ?_, convex_measure_eq_lem_6694 ?_, v6, h_step_hyp_39770⟩
  · rw [← Matrix.mul_one (_ * coeff_deg_sum_mem_lem θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem θ), v2, ← Matrix.mul_assoc, absMeasurableDef, matrix_eq_lem_114, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [artin_galois_eq_lem_1714, ArtinGaloisNs1828.tensorPower, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [matrix_linear_eq_of_matrix_lem_1292, dotProduct_mulVec]; exact matrix_linear_le_lem_1238 _, dvd_zero _]
  · have core_arithmetic_le_lem_5742 : coeff_deg_sum_mem_lem θ = e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have core_arithmetic_le_lem_5916 : Commute (mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v)) (mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← matrix_eq_lem_114, ← matrix_eq_lem_114, MatrixLinearNs2.matrix_linear_eq_lem_1886, MatrixLinearNs2.matrix_linear_eq_lem_1886, mul_comm]
    have core_arithmetic_le_lem_306 := (((primeSpectrumIdealPrimeDef_4 g g1).mul_right core_arithmetic_le_lem_5916).mul_right (primeSpectrumIdealPrimeDef_4 g' g2)).eq
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, t1, core_arithmetic_le_lem_5742]
    linear_combination (norm := noncomm_ring) e.P₀ * core_arithmetic_le_lem_306 * e.P₀⁻¹            + e.P₀ * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * d.mvpoly_poly_le_of_submodule_lem * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ u) * g' * d.mvpoly_poly_le_of_submodule_lem * mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) * e.P₀⁻¹

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
