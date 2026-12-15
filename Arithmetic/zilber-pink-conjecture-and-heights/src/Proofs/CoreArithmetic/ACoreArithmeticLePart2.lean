import Proofs.CoreArithmetic.AArtinGaloisNs1780
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.AArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix Finset PureShimura.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : MatrixMatrixSumStruct n} {h : IsPolynomialRingsEqPred490 n ℚ_[q]} {E : ℤ → CoreArithmeticNs1920 n ℚ_[q]} {τ τ' κ κ' : CoreArithmeticNs1920 n ℚ_[q]}
variable (H : CoreArithmeticNs1612 L c h E)
include H
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p N N' : ℕ} {a b g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {𝔱 : MatrixLinearNs1520 D.n} {π : CoreArithmeticNs1920 D.n ℚ}
theorem core_arithmetic_le_lem_1548 (s c₁ c₂ : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 s).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 c₁).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₂))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.polynomial_rings_exists_of_coeff_lem_6 s).sum_le_lem_288 (Le.c a.1 1)).val_iff_lem_8 ((((((Le.c a.1 3).val_iff_lem_8 N).val_iff_lem_8 p).polynomial_rings_exists_of_coeff_lem_6 c₁).sum_le_lem_288
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem core_arithmetic_prop_lem_838 (grp : IsPrimeCoprimeAbsExistsPred2) (sum_eq_lem_2258 : IsArtinGaloisMemPred10) (sum_le_of_card_lem_18 : IsCardExistsPred70) (rat : IsArtinGaloisIffPred130) (wr : IsFinrankNatDegExistsPred4) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred)
    (artin_galois_exists_lem_598 : PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs78) (ch : IsDedekindZetaDiffOnDiffExistsPred → E.IsGaloisIdealNormIdealExistsPred) : IsLogCoprimeExistsPred4 := fun schemesCurvesDef_654 D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c1, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨c, c', artin_galois_exists_lem_64⟩ := artin_galois_exists_lem_64 wr artinGaloisDef_260 f1 matrix_linear_ne_zero_lem_412 artin_galois_exists_lem_598 (ch schemesCurvesDef_654) D
  obtain ⟨K₀, hK⟩ := core_arithmetic_le_lem_1548 (g.s.N * g.s.N) c2 c'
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
  obtain ⟨π, pj, artin_galois_exists_lem_64⟩ := artin_galois_exists_lem_64 𝔱 x δ N₀ j mt i f MatrixLinearNs996 polynomial_rings_eq_lem_4404 deriv_norm_integral_le_lem_2
  have a0 := log_natCast_nonneg N₀
  have matrix_linear_mem_lem_1776 : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have matrix_linear_ne_zero_lem_38 : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have matrix_linear_mem_lem_616 : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have polynomialRingsDef_754 := K₀.cast_nonneg (α := ℝ)
  generalize IsConvexMeasureExistsPred82 : N * p + log N₀ = Z
  have ArtinGaloisNs2428 : 2 ≤ Z := by linarith
  have MatrixLinearNs1718 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := ideal_mem_of_mvpoly_poly_lem (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 MatrixLinearNs1718 artin_galois_exists_lem_64 (hK Z _ _ N p ⟨ArtinGaloisNs2428, a0, by linarith⟩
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
