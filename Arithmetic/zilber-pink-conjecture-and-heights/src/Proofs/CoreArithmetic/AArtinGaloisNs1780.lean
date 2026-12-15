import Proofs.ArtinGalois.APolynomialRingsIff
import Proofs.SchemesCurves.ACoprimeEq38
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart5
import Proofs.MatrixLinear.BMatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix Finset PureShimura.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : MatrixMatrixSumStruct n} {h : IsPolynomialRingsEqPred490 n ℚ_[q]} {E : ℤ → CoreArithmeticNs1920 n ℚ_[q]} {τ τ' κ κ' : CoreArithmeticNs1920 n ℚ_[q]}
abbrev ArtinGaloisNs1780 (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem matrix_eq_zero_lem_4 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : CoreArithmeticNs1612 L c h E)
include H
theorem core_arithmetic_prop_of_abs_lem_22 (i : ∀ i, ArtinGaloisNs846 (ArtinGaloisNs1780 q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    ArtinGaloisNs846 (ArtinGaloisNs1780 q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ matrix_eq_zero_lem_4, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem nat_deg_eq_zero_lem_10 (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : MatrixLinearNs2814 L κ) (e : κ' * κ = 1)
    (i : ArtinGaloisNs846 (ArtinGaloisNs1780 q) κ) (i' : ArtinGaloisNs846 (ArtinGaloisNs1780 q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, polynomial_rings_lt_lem_158, hw⟩ := H.tensor_liouville_prop_lem_2 _ ((a h).trans (by rw [show κ *ᵥ h = h by
                                            simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (matrix_eq_zero_lem_4 (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.matrix_eq_lem_1490 (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [polynomial_rings_lt_lem_158]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k linear_recurrence_eq_lem_476 m m0 e => mul_ne_zero c1 linear_recurrence_eq_lem_476 (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p N N' : ℕ} {a b g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {𝔱 : MatrixLinearNs1520 D.n} {π : CoreArithmeticNs1920 D.n ℚ}
abbrev ev (q : primeDef_186 p) : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) →+* CoreArithmeticNs1920 D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem polynomial_rings_eq_of_mvpoly_poly_lem_898 (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem core_arithmetic_eq_lem_8654 {q : primeDef_186 p} (h : CoreArithmeticNs816 q 1 a) : ArtinGaloisNs846 (ArtinGaloisNs1780 q.1.1) (ev q a) := h
theorem matrix_eq_lem_134 (h : CoreArithmeticNs2324 N a) (h' : CoreArithmeticNs2324 N' b) : CoreArithmeticNs2324 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 h.2.2.1 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 h'.2.2.1 q), matrix_linear_iff_lem_100.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 h'.2.2.2 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 h.2.2.2 q)⟩
theorem det_eq_lem_14 (h : CoreArithmeticNs2324 N a) : CoreArithmeticNs2324 N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem core_arithmetic_eq_lem_22176 {θ : CoreArithmeticNs1920 D.n ℚ} (h : CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ) : CoreArithmeticNs2324 N (matrix_linear_prop_lem_860 p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.complex_analytic_iff_lem_66.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.core_arithmetic_eq_lem_19198 h), matrix_linear_iff_lem_100.2 fun q => by rw [← matrix_iff_lem_102, ← e]; exact core_arithmetic_eq_lem_18032 A,
    matrix_linear_iff_lem_100.2 fun q => by rw [K.norm_lt_lem_98 h, ← matrix_iff_lem_102, ← e']; exact core_arithmetic_eq_lem_18032 B⟩
theorem core_arithmetic_iff_lem_130 (j : MatrixLinearNs342 𝔱 π) (e : a * a⁻¹ = 1) : combinatoricsGraphDef_604 a 𝔱 g ↔ g * (a⁻¹ * matrix_linear_prop_lem_860 p π * a) = a⁻¹ * matrix_linear_prop_lem_860 p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * matrix_linear_prop_lem_860 p π) = matrix_linear_prop_lem_860 p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← core_arithmetic_eq_lem_22026, mulVec_mulVec, mulVec_mulVec, this]
theorem polynomial_rings_le_lem_48 (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.polynomial_rings_exists_of_coeff_lem_6 s).sum_le_lem_288 (Le.c a.1 1)).val_iff_lem_8 ((((((Le.c a.1 3).val_iff_lem_8 N).val_iff_lem_8 p).polynomial_rings_exists_of_coeff_lem_6 c₁).sum_le_lem_288
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem core_arithmetic_exists_lem_1052 (h3 : 3 < p) (h : a ∈ matrix_linear_exists_lem_1216 D p 3) : CoreArithmeticNs2324 1 a := ⟨one_pos, .of_mul_eq_one _ (K.core_arithmetic_mem_lem_406 h3 h.1),
  matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.core_arithmetic_mem_lem_518 h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem tau_2 (h3 : 3 < p) {G : Set (CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p))} (G2 : G ⊆ MatrixLinearNs806 D p) (artinGaloisDef_260 : ∀ g ∈ MatrixLinearNs806 D p, Lie.MatrixLinearNs34 D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : primeDef_186 p) (CoreArithmeticNs2394 : ∀ h, CoreArithmeticNs1450.MatrixLinearNs2588 D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : IsPolynomialRingsEqPred490 D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ matrix_linear_exists_lem_1216 D p 3) (j : MatrixLinearNs342 𝔱 π) (s : ConvexMeasureNs1308 D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ combinatoricsGraphDef_604 a 𝔱 τ ∧
      CoreArithmeticNs2324 (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3, ev q η = ev q τ * ev q κ → combinatoricsGraphDef_604 a 𝔱 η → ArtinGaloisNs1004 D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, h_step_hyp_43428⟩ := s
  have r := K.core_arithmetic_mem_lem_406 h3 k.1
  have hm := fun g (m : g ∈ MatrixLinearNs806 D p) => B.artin_galois_eq_lem_9362 (Pi.evalRingHom _ q) (artinGaloisDef_260 g m).2
  have l : ∀ g ∈ MatrixLinearNs806 D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.core_arithmetic_mem_lem_1310 h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.coprime_exists_lem_14 h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have IsCoreArithmeticLePred400 : ∀ i, ArtinGaloisNs846 (ArtinGaloisNs1780 q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((core_arithmetic_eq_lem_8654 (core_arithmetic_mem_lem_518 k q).2).mul (h_step_hyp_43428 i)).mul (core_arithmetic_eq_lem_8654 (core_arithmetic_mem_lem_518 k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * matrix_linear_prop_lem_860 p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := CoreArithmeticNs2394 _ ⟨_, H'.sum_prop_of_coeff_lem⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have matrix_linear_le_lem_2088 : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → ArtinGaloisNs846 (ArtinGaloisNs1780 q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      IsNormLePred52 1 ((N : PolynomialRingsNs402 p) • g) 0 := fun g N o i => matrix_linear_iff_lem_100.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (norm_le_lem_1184 q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (matrix_linear_mem_lem_1998 a b)))
  refine ⟨τ, m, matrix_linear_le_lem_2088, (core_arithmetic_iff_lem_130 j r).2 (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun q' => ?_), ⟨pow_pos q.1.2.pos _, (artinGaloisDef_260 τ (G2 m)).1,
    d _ _ t1 (core_arithmetic_prop_of_abs_lem_22 H' IsCoreArithmeticLePred400 (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (matrix_linear_le_lem_2088 q' z).2) (core_arithmetic_prop_of_abs_lem_22 H' IsCoreArithmeticLePred400 (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(matrix_linear_le_lem_2088 q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ matrix_eq_zero_lem_4), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := nat_deg_eq_zero_lem_10 H' c0 t ((artinGaloisDef_260 τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (core_arithmetic_eq_lem_8654 (core_arithmetic_mem_lem_518 k' q).1)
    (core_arithmetic_eq_lem_8654 (core_arithmetic_mem_lem_518 k' q).2) (by
    rw [← e, e1, ← map_mul, (core_arithmetic_iff_lem_130 j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : IsMatrixLinearExistsPred648) (sum_eq_lem_2258 : IsCoprimeMemPred4) (sum_le_of_card_lem_18 : IsCardNcardAbsExistsPred) (rat : MvpolyPolyAnalyticStruct4) (wr : IsFinrankNatDegExistsPred4) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred)
    (artin_galois_exists_lem_598 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (ch : IsDedekindZetaDiffOnDiffExistsPred → E.PolynomialRingsMapsNs) : IsLogCoprimeExistsPred2 := fun schemesCurvesDef_654 D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c1, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨c, c', artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 wr artinGaloisDef_260 f1 matrix_linear_ne_zero_lem_412 artin_galois_exists_lem_598 (ch schemesCurvesDef_654) D
  obtain ⟨K₀, hK⟩ := polynomial_rings_le_lem_48 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + matrix_linear_eq_lem_12938 + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy h_step_hyp_14950
    ⟨matrixLinearDef_800, ⟨x, mt⟩, tg⟩ i f MatrixLinearNs996 polynomial_rings_eq_lem_4404 deriv_norm_integral_le_lem_2 => ?_⟩
  obtain ⟨CoreArithmeticNs3954, G2, ArtinGaloisNs2546, -, CoreArithmeticNs2394⟩ := grp p e he (by omega)
  obtain ⟨abelianHeightsDef_16, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace sum_eq_lem_2258 := (sum_eq_lem_2258 p e he (by omega)).2
  replace sum_le_of_card_lem_18 := sum_le_of_card_lem_18 p e he (by omega) 3 N γ (matrix_linear_prop_lem_860 p θ)
  subst he
  have h3 : 3 < p := by omega
  have sum_exists_of_lin_indep_lem := schemes_curves_eq_of_coprime_lem ArtinGaloisNs2546
  have I := (CoreArithmeticNs3954 e.IsAbsExistsPred234 (.inl (.inr rfl))).2
  obtain ⟨π, pj, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 𝔱 x δ N₀ j mt i f MatrixLinearNs996 polynomial_rings_eq_lem_4404 deriv_norm_integral_le_lem_2
  have a0 := log_natCast_nonneg N₀
  have matrix_linear_mem_lem_1776 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have matrix_linear_ne_zero_lem_38 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have matrix_linear_mem_lem_616 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have polynomialRingsDef_754 := K₀.cast_nonneg (α := ℝ)
  generalize IsConvexMeasureExistsPred82 : N * p + log N₀ = Z
  have ArtinGaloisNs2428 : 2 ≤ Z := by linarith
  have MatrixLinearNs1718 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := ideal_mem_of_mvpoly_poly_lem (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 MatrixLinearNs1718 artin_galois_eq_lem_1714 (hK Z _ _ N p ⟨ArtinGaloisNs2428, a0, by linarith⟩
    ⟨ArtinGaloisNs2428, log_nonneg MatrixLinearNs1718, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨ArtinGaloisNs2428, by linarith, by linarith⟩ ⟨ArtinGaloisNs2428, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, idealDef_250, hQ⟩ : ∃ Q : _ × _ → primeDef_186 p, Function.Injective Q ∧ ∀ t, ConvexMeasureNs1308 D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta deriv_norm_integral_le_lem_2 lc using fun t => tau_2 h3 G2 (fun g u => (sum_eq_lem_2258 g u).1) c0 (Q t) (CoreArithmeticNs2394 _) matrixLinearDef_800 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_step_hyp_50836, -⟩ := id bs
  have h_step_hyp_37818 : PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 (matrix_linear_prop_lem_860 p θ)) := ideal_le_lem_80 MatrixLinearNs2828.core_arithmetic_eq_lem_114 (MatrixLinearNs2828.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.core_arithmetic_mem_lem_1244) (MatrixLinearNs1918.core_arithmetic_eq_lem_114 ok.1)
  have val_lt_lem_128 : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.core_arithmetic_mem_lem_1310 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_mem_hyp_2852 h_norm_le_hyp_56 h_norm_le_hyp_86 h_le_hyp_8664 val_fld_1200 using fun k => sum_le_of_card_lem_18 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.matrix_linear_eq_lem_12938 h3⟩
    (by simp) (K.prime_mem_lem_40 hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨abelianHeightsDef_16, h_step_hyp_37818, G2 (m _), by rw [val_lt_lem_128 _ _ u.1]; exact core_arithmetic_exists_lem_1052 h3 h_step_hyp_50836, by rw [val_lt_lem_128 _ _ u.2]; exact core_arithmetic_eq_lem_22176 hθ⟩
  choose combinatoricsGraphDef_306 st using fun k => r2 _ (h_norm_le_hyp_56 k) (schemes_curves_eq_lem_772 h3 (val_fld_1200 k))
  have w := fun k => (r1 _ _ (st k)).2 (h_norm_le_hyp_86 k)
  have h_step_hyp_46264 : ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, e.I g := fun g h => MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) h
  obtain ⟨F, hF⟩ := e.IsSubmoduleIffPred e.s.N
  obtain ⟨k₁, k₂, matrix_eq_lem_630, mvpolyPolyDef_862⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (combinatoricsGraphDef_306 k)) (by simp)
  have val_fld_6522 := fun k => matrix_eq_lem_134 (matrix_eq_lem_134 (deriv_norm_integral_le_lem_2 (k, i₁ k)) (core_arithmetic_exists_lem_1052 h3 (h_mem_hyp_2852 k))) (det_eq_lem_14 (deriv_norm_integral_le_lem_2 (k, i₂ k)))
  have polynomialRingsDef_1212 : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (idealDef_250.ne (a₁ := (k₂, i₂ k₂)) fun u => matrix_eq_lem_630 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.core_arithmetic_mem_lem_406 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (idealDef_250.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.polynomial_rings_exists_of_coeff_lem_6 ⟨ArtinGaloisNs2428, Nat.cast_nonneg _, (hQ t).2⟩ _
  have mvpoly_poly_det_exists_lem_2 := matrix_eq_lem_134 (det_eq_lem_14 (val_fld_6522 k₂)) (val_fld_6522 k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_norm_le_hyp_56 h_norm_le_hyp_86 h_le_hyp_8664 val_fld_1200 st polynomialRingsDef_1212 mvpoly_poly_det_exists_lem_2
  have absDef_184 := K.core_arithmetic_mem_lem_1310 h3 (G2 (h_norm_le_hyp_56 k₂))
  have ir := K.core_arithmetic_mem_lem_406 h3 (G2 (h_norm_le_hyp_56 k₂))
  have g1 := (I _ (h_norm_le_hyp_56 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_norm_le_hyp_56 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← absDef_184, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have ArtinGaloisNs1956 := schemes_curves_eq_lem_894 h3 sum_exists_of_lin_indep_lem (val_fld_1200 k₂) (G2 g2)
  rw [core_arithmetic_eq_lem_19172, ← mul_assoc, ir, one_mul] at ArtinGaloisNs1956
  obtain ⟨j', s'⟩ := r2 _ g2 (matrix_linear_le_lem_1102 h3 (schemes_curves_eq_lem_772 h3 (val_fld_1200 k₁)) ArtinGaloisNs1956)
  have e1 : combinatoricsGraphDef_306 k₂ * j' = combinatoricsGraphDef_306 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := polynomial_rings_mem_lem_516 e.hH.1 (w k₂).1
  have matrix_linear_le_lem_2338 := Loc.S.mul (h_step_hyp_46264 _ gi.1) (hF _ _ (h_step_hyp_46264 _ (w k₁).1) (h_step_hyp_46264 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 mvpolyPolyDef_862)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at matrix_linear_le_lem_2338
  have t' := (tg _ g2).1.1 ⟨cm _ h_norm_le_hyp_86, cm _ h_le_hyp_8664⟩
  refine ⟨_, j', _, _, ⟨s', cm _ h_norm_le_hyp_86, fun i => ?_⟩, t', mvpoly_poly_det_exists_lem_2, ?_, lc _ _ _ (K.matrix_mem_lem_130 (K.coprime_exists_lem_14 h3 (h_mem_hyp_2852 k₂)) (h_mem_hyp_2852 k₁)) polynomialRingsDef_1212 t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (matrix_linear_le_lem_2338.i.pow _) matrix_linear_le_lem_2338 i
  · rw [mul_one, mul_one]
    exact (((L _).val_iff_lem_8 (L _)).val_iff_lem_8 ((L _).val_iff_lem_8 (L _))).up (by omega)

end PureShimura.CoreArithmeticNs1734.A
