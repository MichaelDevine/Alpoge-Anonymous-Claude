import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs468ArithmeticAction
import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs2796NcardAbsEq
import Proofs.CoreArithmetic.KCoreArithmeticEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs606CoreArithmeticFinite
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.CoreArithmeticNs2398
open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Module
variable {K M : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ}

theorem polynomialRingsDef_528 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : SchemesCurvesNs36.dim A = g) : ∃ (k : AlgClosureLoc10) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : CoreArithmeticNs92 k, CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs450 A ε (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logDef_28, -⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (by norm_num) one
  have h_dvd_hyp_98 : 8 ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A h_dvd_hyp_98
  obtain ⟨K₂, i, le₂, logDef_44, h_step_hyp_42250⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin (d ▸ (PolynomialRingsNs410.sumDef_10 _ A _ h_dvd_hyp_98).2.le)
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, logDef_44.trans (Nat.mul_le_mul_left _ logDef_28), fun γ =>
    ⟨(h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem core_arithmetic_eq_of_matrix_lem_476 {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (z : CoreArithmeticNs1252 X π W φ l) {k : AlgClosureLoc10} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : CoreArithmeticNs92 k) a, ∃ a', (∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → a' ∈ PolynomialRingsNs410.MatrixLinearNs2444 _)) :
    ∃ (k' : AlgClosureLoc10) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : CoreArithmeticNs92 k') a a', 32 • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → (∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := by
  obtain ⟨w, hw⟩ := CoreArithmeticNs468.arithmeticAction ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (Fin 8 → SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (PolynomialRingsNs410.MatrixLinearNs2444 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem w (ncard_abs_eq_zero_lem_18 h32).1 (ncard_abs_eq_zero_lem_18 h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (ArtinGaloisNs790.tensor_liouville_le_lem_2 le' γ) a a' (funext q)).symm.trans
    ((fx (ArtinGaloisNs790.tensor_liouville_le_lem_2 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end CanonicalHeights.P.CoreArithmeticNs2398

open ArtinGaloisNs790 Module in
theorem CanonicalHeights.P.matrix_linear_eq_zero_of_mvpoly_poly_lem_66 (t : CanonicalHeights.IsMatrixLinearLePred100) (schemes_curves_eq_lem_420 : CanonicalHeights.IsAbelianHeightsExistsPred80) (abs_lt_lem_418 : CanonicalHeights.IsMatrixLinearExistsPred238) (sh : Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs632) : CanonicalHeights.IsAbelianHeightsEqPred454 := by
  intro K _ A m c
  have e : CanonicalHeights.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := schemes_curves_eq_lem_420 K A m c e
  obtain ⟨M, i, X, π, rfl, b, matrix_linear_eq_lem_6810⟩ := abs_lt_lem_418 K (CanonicalHeights.IsIntegralExistsPred A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, mvpoly_poly_le_of_submodule_lem, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, finrankDef_12, lw⟩ := z.schemes_curves_eq_lem_2
  obtain ⟨k, _, le, deg, fx⟩ := CoreArithmeticNs2398.polynomialRingsDef_528 hε em.tr.dim
  obtain ⟨k', _, le', deg_tot_deg_le_lem_6, fx'⟩ := CoreArithmeticNs2398.core_arithmetic_eq_of_matrix_lem_476 z le fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := PolynomialRingsNs410.CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, ac, hU⟩ := lw _ (mvpoly_poly_le_of_submodule_lem _ (fx γ)) N MatrixLinearNs996
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, sum_exists_of_lin_indep_lem := i, emb := em, matrix_linear_eq_lem_6810 := matrix_linear_eq_lem_6810, un := z, wittSubspaceDef_454 := s, finrankDef_12 := finrankDef_12, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights.galois_mem_lem_4 le' σ)).1 P o, law := fun σ N MatrixLinearNs996 => ?_ }⟩
  · have q := (CoreArithmeticNs468.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine deg_tot_deg_le_lem_6.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (mvpoly_poly_le_of_submodule_lem _ (fx (CanonicalHeights.galois_mem_lem_4 le' σ))) (32 * N) (mul_ne_zero (by norm_num) MatrixLinearNs996)
    refine ⟨U, ac, fun a o => fx' (CanonicalHeights.galois_mem_lem_4 le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
