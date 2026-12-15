import Proofs.PolynomialRings.RCoreArithmeticNs226
import Proofs.PolynomialRings.PolynomialRingsNs1790PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs1790
section
open MvPolynomial PureShimura.H.PolynomialRingsNs296 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280 MatrixLinearNs2372.CurveReduction
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : CoreArithmeticNs428 C ζ m l Y} {I : CoreArithmeticNs30 C m'} {p : IsPolynomialRingsEqPred490 D.n ℝ} {Ψ h_eq_hyp_2736 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem AbelianHeightsNs16.IsMatrixLinearLePred76 (S : AbelianHeightsNs16 Λ I.c₀ p Ψ t N e M ν a i J T u V) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (core_arithmetic_prop_of_prime_lem_8 : IsIdealExistsPred12) (pu : IsMvpolyPolyCoeffEqZeroPred8) (polynomial_rings_prop_of_mvpoly_poly_lem_814 : PureShimura.N.IsValProdExistsPred2)
    {x} {k : AlgClosureLoc10} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : ArtinGaloisNs1958 I ζ x fun i => y i)
    (matrix_linear_le_lem_378 : MixedShimura.CombinatoricsGraphAlgNs C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (polynomial_rings_eq_lem_7340 : ∀ i, (y i : ℂ) ∈ O)
    (IsPolynomialRingsIffPred48 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (h_val_lt_hyp_20 : O.valuation π < 1)
    (IsMatrixLinearLePred76 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (coeffDef_70 : O.valuation (y I.z) = O.valuation π ^ j) (matrix_det_prod_eq_lem_42 : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, linear_recurrence_le_lem (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (core_arithmetic_eq_lem_20322 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (wittMvpolyPolyDef_84 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvpolyPolyDef_146 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : CoreArithmeticNs3620 Λ F) (ev : polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ →+* ℂ) (gt : G.IsArtinGaloisEqPred476 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ)
    (φ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* F) (g : Λ.G) (linear_recurrence_eq_lem_96 : ∀ x, φ x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (linear_recurrence_eq_lem_228 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (linear_recurrence_eq_lem_836 : ∀ x, val φ (ν * V x) = ν * Λ.absDef_436 g (G.U false) x) : ∃ s : Finset (polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.absDef_436 g (G.U false) a) → CoreArithmeticNs782 Λ (matrix_linear_exists_lem_470 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have h_step_hyp_52252 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) wittMvpolyPolyDef_84
  have h_lt_hyp_206 := nz (polynomial_rings_prop_of_supp_lem_6 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have ideal_zmod_eventually_lem : j ≠ 0 := by rintro rfl; exact matrix_det_prod_eq_lem_42 (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* ℂ, ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ linear_recurrence_eq_lem_96), fun b h => by
    rw [artin_galois_eq_lem_2930 _ h, artin_galois_eq_lem_2930 φ h, artin_galois_eq_lem_2930 ev (linear_recurrence_eq_lem_96 _)]; rfl⟩
  have val_exists_lem_44 : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, q b ∈ O := fun O h b => by
    rw [← matrix_linear_eq_lem_10, hq _ b.2, matrix_linear_eq_lem_10]
    exact artin_galois_iff_lem_48.1 (polynomial_rings_mem_lem_394 ev (artin_galois_mem_lem_346 ξ) (linear_recurrence_eq_lem_96 b) (linear_recurrence_eq_lem_96 b)) O fun i => hy i ▸ h i
  have matrix_linear_prop_lem_860 : ∀ b : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((artin_galois_iff_lem_806 (algebraMap ℚ ℂ)).2 fun O h => val_exists_lem_44 O (fun i =>
    (artin_galois_iff_lem_806 (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have witt_subspace_eq_lem_336 : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (artin_galois_mem_lem_346 T _), ← hy, ← f1, artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_346 T _), artin_galois_eq_zero_lem_8 ev (linear_recurrence_eq_lem_96 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← witt_subspace_eq_lem_336, h, zero_pow S.e0.ne'])
  have matrix_linear_ne_zero_lem_334 : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.card_mem_lem_28 h), linear_recurrence_eq_lem_228 ψ h, artin_galois_mem_lem_24 ev (natCast_mem _ _) (artin_galois_mem_lem_346 ξ _), sum_mem_lem, hy]
  have h_eq_hyp_8020 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [artin_galois_mem_lem_24 ev (natCast_mem _ _) (mU z), sum_mem_lem, gt]
  have core_arithmetic_exists_lem_1208 : ∀ z, val q (ν * V z) = ν * Λ.absDef_436 g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.hasDerivDef_10 z).2, linear_recurrence_eq_lem_836]; exact h_eq_hyp_8020 _
  obtain ⟨W, hW⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 (polynomial_rings_mem_of_mvpoly_poly_lem_112 T).subtype Subtype.val_injective q O (val_exists_lem_44 O polynomial_rings_eq_lem_7340)
  have lt : ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => artin_galois_eq_lem_2930 q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (sum_mem_lem q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨val_exists_lem_44 O polynomial_rings_eq_lem_7340 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, witt_subspace_eq_lem_336, coeffDef_70]; exact pow_lt_one₀ zero_le' h_val_lt_hyp_20 ideal_zmod_eventually_lem)) wittMvpolyPolyDef_84 fun ψ h => ⟨(IsPolynomialRingsIffPred48 ψ h).1, by
        rw [matrix_linear_ne_zero_lem_334 ψ h, map_mul, h_step_hyp_52252, one_mul, (IsPolynomialRingsIffPred48 ψ h).2, ← witt_subspace_eq_lem_336, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.combinatorics_graph_eq_lem_26 (y := y) (z := z) pu (fun r => (hW ⟨_, artin_galois_mem_lem_346 T r⟩).1)
    (S.polynomial_rings_eq_zero_of_inj_lem_4 polynomial_rings_prop_of_mvpoly_poly_lem_814 (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un core_arithmetic_eq_lem_20322) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[CoreArithmeticNs98 (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.polynomial_rings_mem_lem_416 ι (S.polynomial_rings_mem_of_card_lem ι (artin_galois_eq_lem_5568 ι)) (val q · = 0) (fun b c d f h => by rw [artin_galois_mem_lem_24 q c f, h, zero_mul])
      (fun ψ b => (artin_galois_mem_lem_14 q (polynomial_rings_lt_lem_96 S.e0 ι _ (S.card_mem_lem_28 b)) (S.card_mem_lem_28 b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [artin_galois_mem_lem_24 q (natCast_mem _ _) (S.card_mem_lem_28 b), sum_mem_lem, matrix_linear_ne_zero_lem_334 ψ b]
        exact mul_ne_zero (nz h_step_hyp_52252) (mul_ne_zero (nz h_step_hyp_52252) (O.valuation.ne_zero_iff.1
          ((IsPolynomialRingsIffPred48 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have convexMeasureDef_462 : ∀ (ι : L ≃ₐ[CoreArithmeticNs98 (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.absDef_436 γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.absDef_436 (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => polyDef_130 Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ h_lt_hyp_206 ((core_arithmetic_exists_lem_1208 (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, witt_subspace_eq_lem_2272⟩ := core_arithmetic_prop_of_prime_lem_8 k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow ideal_zmod_eventually_lem] at coeffDef_70; exact z0 (O.valuation.zero_iff.1 coeffDef_70)) h_val_lt_hyp_20 IsMatrixLinearLePred76 coeffDef_70 matrix_det_prod_eq_lem_42 core_arithmetic_eq_lem_20322 witt_subspace_eq_lem_336
  obtain ⟨ι₀, h₀⟩ := val_lt_lem_128 S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (schemes_curves_iff_lem_34 r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.arithmeticAction (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.card_mem_lem_28 b)).symm.trans (by
    rw [matrix_linear_ne_zero_lem_334 ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have h_eq_hyp_3936 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := artin_galois_eq_lem_6502 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 h_eq_hyp_3936 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.galois_mem_lem_4 σ _ _ w h_eq_hyp_3936 mk
  have e₀ := convexMeasureDef_462 ι₀ γ₀ h a₀ fun z => (h₀ _ (S.hasDerivDef_10 z).2).symm.trans (by
    rw [core_arithmetic_exists_lem_1208, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (polynomial_rings_lt_lem_96 S.e0 ι₀ b c) c)).2 (by
    rw [artin_galois_mem_lem_14 q (polynomial_rings_lt_lem_96 S.e0 ι₀ b c) c, ← h₀ b c, artin_galois_eq_lem_2930 q c]; exact s1 _ (matrix_linear_prop_lem_860 _) (val_exists_lem_44 O polynomial_rings_eq_lem_7340 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, CoreArithmeticNs782 Λ (matrix_linear_exists_lem_470 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have polynomial_rings_mem_lem_312 := fun ι => val_mem_lem_74 (T := T) S.e0 (S.expDef_4 ι ▸ one_mem _)
    have one := ((artin_galois_eq_zero_lem_8 q (polynomial_rings_mem_lem_312 z.1) _).symm.trans (congrArg _ (S.expDef_4 z.1))).trans (tensor_liouville_eq_zero_lem_2 q)
    obtain ⟨c, hc⟩ := witt_subspace_eq_lem_2272 (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← artin_galois_mem_lem_24 q (polynomial_rings_mem_lem_312 ι₀) (artin_galois_mem_lem_346 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (artin_galois_mem_lem_346 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (polynomial_rings_mem_lem_312 _) _) (pow_mem (polynomial_rings_mem_lem_312 _) _))).2 (by
      rw [artin_galois_mem_lem_14 q (pow_mem (polynomial_rings_mem_lem_312 _) _) (pow_mem (polynomial_rings_mem_lem_312 _) _), artin_galois_eq_zero_lem_8 q (polynomial_rings_mem_lem_312 _), artin_galois_eq_zero_lem_8 q (polynomial_rings_mem_lem_312 _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (poly_matrix_zmod_eq_lem (matrix_linear_le_lem_378 σ w mk l lp.pos)).pow_left c⟩
  have := (polynomial_rings_exists_lem_372 S.e0 S.bas).isAlgebraic_field
  have := PureShimura.N.galois_finrank_exists_lem_2 (K := CoreArithmeticNs98 (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨polynomial_rings_exists_lem_440 (K := CoreArithmeticNs98 (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.absDef_436 γ V z) ∧ ¬ CoreArithmeticNs782 Λ (matrix_linear_exists_lem_470 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[CoreArithmeticNs98 (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.absDef_436 γ V z) ∧ ¬ CoreArithmeticNs782 Λ (matrix_linear_exists_lem_470 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : polynomial_rings_mem_of_mvpoly_poly_lem_112 T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => PureShimura.N.artin_galois_eventually_lem_20 b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, linear_recurrence_eq_lem_96 b⟩, fun τ γ b c d => by_contra fun schemes_curves_prop_lem_1272 => ?_⟩
  obtain ⟨ι, hι⟩ := val_lt_lem_128 S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.arithmeticAction (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (polynomial_rings_lt_lem_96 S.e0 ι _ (S.card_mem_lem_28 h)), hq _ (S.card_mem_lem_28 h), hι _ (S.card_mem_lem_28 h), linear_recurrence_eq_lem_228 ψ h, map_mul, map_natCast, b])
  have e' := convexMeasureDef_462 ι γ' γ a' fun z => by
    rw [hq _ (polynomial_rings_lt_lem_96 S.e0 ι _ (S.hasDerivDef_10 z).2), hι _ (S.hasDerivDef_10 z).2, linear_recurrence_eq_lem_836, map_mul, map_natCast, CoreArithmeticNs428.absDef_436, d]; exact h_eq_hyp_8020 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ schemes_curves_prop_lem_1272⟩)
  have witt_subspace_eq_lem_2366 := polynomial_rings_lt_lem_96 S.e0 ι _ z.2
  refine f ((lt _ (sub_mem witt_subspace_eq_lem_2366 z.2)).2 ?_)
  rw [hq _ (sub_mem witt_subspace_eq_lem_2366 z.2), artin_galois_mem_lem_14 φ witt_subspace_eq_lem_2366 z.2, hι _ z.2, matrix_linear_eq_lem_10]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 PureShimura.H.PolynomialRingsNs2178 PureShimura.H.PolynomialRingsNs296 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260
open MatrixLinearNs2372.F (linear_recurrence_le_lem)

theorem polynomialRingsDef_562 {k : AlgClosureLoc10} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20] at this
  simpa using this

open Classical in
theorem _root_.MixedShimura.R.matrix_linear_prop_of_matrix_det_lem_96 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (hm : IsMvpolyPolyExistsPred98) (free : ConvexMeasureStruct12) (core_arithmetic_prop_of_prime_lem_8 : IsIdealExistsPred12) (pu : IsMvpolyPolyCoeffEqZeroPred8) (polynomial_rings_prop_of_mvpoly_poly_lem_814 : PureShimura.N.IsValProdExistsPred2) : MixedShimura.R.TensorLiouvilleNs18 := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp MatrixLinearNs996 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_eq_hyp_2736
  intro hb
  have h0 : Ψ ⊆ h_eq_hyp_2736 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := poly_supp_coeff_exists_lem (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, h_step_hyp_56654⟩ := IsNoetherian.noetherian (RingHom.ker (mvpolyPolyDef_146 (Subtype.val : h_eq_hyp_2736 → K)))
  choose sz log_height_finrank_log_le_lem_8 using mvpoly_poly_abs_exists_lem_4 (τ := h_eq_hyp_2736)
  obtain ⟨matrix_linear_eq_lem_12938, fr⟩ := free D C ζ hz m₀
  have x1 := (PolynomialRingsNs220.PolynomialRingsNs1260.const e).mul PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_5742 := x1.mul PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have core_arithmetic_le_lem_1694 := (core_arithmetic_le_lem_5742.add PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6).add (PolynomialRingsNs220.PolynomialRingsNs1260.const (c1 + N * M + 1))
  have matrix_linear_mem_lem_1776 := ((polynomial_rings_le_lem_1260 (polynomial_rings_le_lem_1260 core_arithmetic_le_lem_1694)).add (PolynomialRingsNs220.PolynomialRingsNs1260.const 1)).add (polynomial_rings_mem_lem_548 2 ((polynomial_rings_mem_lem_548 (Fintype.card (Fin (C.r 3)))
    ((PolynomialRingsNs220.PolynomialRingsNs1260.const (n ^ n)).mul core_arithmetic_le_lem_1694)).mul core_arithmetic_le_lem_1694))
  have core_arithmetic_le_lem_5916 := (PolynomialRingsNs220.PolynomialRingsNs1260.const m₀).mul PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := (((PolynomialRingsNs220.PolynomialRingsNs1260.const (N * M)).add (polynomial_rings_mem_lem_548 matrix_linear_eq_lem_12938 PolynomialRingsNs220.PolynomialRingsNs1260.polynomial_rings_eq_lem_6)).add (x1.add (core_arithmetic_le_lem_5742.mul core_arithmetic_le_lem_5742))).add
    ((core_arithmetic_le_lem_5916.mul core_arithmetic_le_lem_5916).mul (((matrix_linear_mem_lem_1776.mul matrix_linear_mem_lem_1776).mul (matrix_linear_mem_lem_1776.mul matrix_linear_mem_lem_1776)).add ((matrix_linear_mem_lem_1776.add (PolynomialRingsNs220.PolynomialRingsNs1260.const 1)).mul matrix_linear_mem_lem_1776)))
  refine ⟨combinatoricsGraphDef_634 + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc mvpoly_poly_eq_lem_1628 z0 r1 r2 matrix_linear_le_lem_238 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl WittSubspaceNs1126 => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, matrix_eq_zero_lem_168, mon, tr⟩ := artin_galois_eq_lem_7100 ht j fun r => e * Nat.card Λ.G * a (t r)
  have abelianHeightsDef_240 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ abelianHeightsDef_240
  have ju : ∀ o, J (i (b o) / M) = mvpolyPolyDef_1280 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, matrix_eq_zero_lem_168, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := polynomial_rings_exists_lem_492 Λ hp p0 J fun c => ju (some c)
  have mvpolyPolyDef_502 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have zmodDef_180 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e mvpolyPolyDef_502) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, matrix_linear_le_lem_1950, val_fld_864⟩ := polynomial_rings_prop_of_card_lem_8 hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (polynomial_rings_eq_lem_1980 hq' (by omega)) (polynomial_rings_eq_lem_1980 hq (by omega)) (mul_pos MatrixLinearNs996 M0) (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((CoreArithmeticNs1650.polynomialRingsDef_42 _).pow _).mul (CoreArithmeticNs1650.polynomialRingsDef_42 _)).mono (by have := zmodDef_180 (ha _ (tow.2.1 r)).le; omega) (by simpa using polynomial_rings_le_lem_1470 _),
        mul_mem (pow_mem (artin_galois_mem_lem_278 T _) _) (artin_galois_mem_lem_278 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show mvpolyPolyDef_146 (fun r => i (t r)) = i.comp (mvpolyPolyDef_146 t) from RingHom.ext fun f => (matrix_linear_eq_lem_3166 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 matrix_linear_le_lem_1950 val_fld_864
  generalize IsConvexMeasureExistsPred82 : IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at val_fld_864
  have S : AbelianHeightsNs16 Λ I.c₀ p Ψ t N e M ((N * M) ^ IsMvpolyPolyCoeffNeZeroPred Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (val_fld_864 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvpolyPolyDef_146 T) (((N * M) ^ IsMvpolyPolyCoeffNeZeroPred Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (val_fld_864 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := mvpoly_poly_coeff_exists_lem_20 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos MatrixLinearNs996 M0) _).ne')
      (sub_ne_zero.2 h)) (polynomial_rings_eq_lem_5032 this.1 (by omega)) ((card_le_lem_914 hT this.2).trans (by omega))
    exact ⟨N', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 polynomial_rings_not_lem_24 using key
  obtain ⟨NF, linear_recurrence_eq_lem_96, f1, f2⟩ := fr l Y Λ WittSubspaceNs1126
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos MatrixLinearNs996 M0) linear_recurrence_eq_lem_96) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    polynomial_rings_le_lem_1166 (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 Nat.lt_two_pow_self.le (polynomial_rings_le_lem_1166 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) matrix_linear_eq_lem_12938)))
      (abs_le_of_matrix_lem_44 (polynomial_rings_le_lem_1166 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e mvpolyPolyDef_502)) (polynomial_rings_le_lem_194 (zmodDef_180 le_rfl))))
      (polynomial_rings_le_lem_1166 (card_prod_exists_lem_4 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v matrix_linear_le_lem_378 => ⟨0, fun h_step_hyp_54108 O h _ nd hO => ?_⟩⟩
  obtain ⟨complexAnalyticDef_38, complexAnalyticDef_128, π, j', ideal_zmod_eventually_lem, matrix_linear_eq_lem_5414, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388⟩ := hQ h_step_hyp_54108 h
  rw [← hO] at complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 mvpolyPolyDef_388
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy matrix_linear_le_lem_2338
  replace matrix_linear_le_lem_2338 : ∀ f, PolynomialRingsNs8 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    matrix_linear_le_lem_2338 f a ((matrix_linear_eq_lem_3166 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := polynomialRingsDef_562 hO nd
  have matrixLinearDef_96 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) u
  have ub := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) matrixLinearDef_96
  have IsSubmoduleAbsExistsPred82 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) matrixLinearDef_96
  have core_arithmetic_le_lem_1128 := polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) ub
  have matrix_linear_mem_lem_1776 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have tensorPower : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, map_pow, map_pow] at h; exact h
  have linear_recurrence_eq_lem_486 : ∀ f : MvPolynomial h_eq_hyp_2736 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (mvpolyPolyDef_146 fun ψ : h_eq_hyp_2736 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (matrix_linear_le_lem_2338 (rename (fun ψ : h_eq_hyp_2736 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : h_eq_hyp_2736 => s ψ) t f ▸ polynomial_rings_eq_lem_1320 (log_height_finrank_log_le_lem_8 f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (h_step_hyp_56654.le (Ideal.subset_span hf))))))
      (h_step_hyp_56654.ge hf))
  have linear_recurrence_eq_lem_500 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using matrix_linear_le_lem_2338 _ (polynomial_rings_eq_lem_1320 (mvpoly_poly_le_lem_288 (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_2430 (s (b o))) (Nat.le_add_left 1 M)) (polynomial_rings_eq_lem_1784
        (mvpoly_poly_eq_lem_1600 (n := M) Nat.lt_two_pow_self.le) (mvpoly_poly_eq_lem_2430 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have linear_recurrence_eq_lem_320 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using matrix_linear_le_lem_2338 _ ((((MatrixLinearNs1270.X (s (t r))).mono (by omega) le_rfl).core_arithmetic_prop_lem_12 ((((MatrixLinearNs1270.X I.z).pow (a (t r))).mul
        (MatrixLinearNs1270.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using polynomial_rings_le_lem_14 (a := 1) (b := P) (by omega))) (by simp [matrix_linear_le_lem_238])
  have linear_recurrence_eq_lem_844 : ∀ z, V z ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 fun o => i (b o) / M := fun z => polynomial_rings_lt_lem_250 (.id L)
    (fun c => artin_galois_mem_lem_346 (fun o => i (b o) / M) (some c)) (poly_coeff_iff_lem_4.2 ⟨q', hq'.1, (hV z).2⟩)
  have linear_recurrence_eq_lem_372 : ξ I.z ≠ 0 := fun h => matrix_linear_mem_lem_1776 ((hy _).symm.trans (by rw [h, artin_galois_eq_zero_lem_6]))
  obtain ⟨φ, g, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := S.IsConvexMeasureExistsPred2 tr h0 (fun o => ⟨(hb o).1, hu o⟩) linear_recurrence_eq_lem_844 G ok linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  obtain ⟨q'', V', hq'', hV'⟩ := polynomial_rings_exists_lem_492 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.IsMatrixLinearLePred76 artin_galois_eq_lem_6502 core_arithmetic_prop_of_prime_lem_8 pu polynomial_rings_prop_of_mvpoly_poly_lem_814 loc matrix_linear_le_lem_378 lp matrix_linear_mem_lem_1776 complexAnalyticDef_38 (fun ψ h => ⟨(complexAnalyticDef_128 ψ h).1.le, tensorPower (complexAnalyticDef_128 ψ h).2⟩) ((MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O _ _).1 complexAnalyticDef_66)
    (fun z h c => (MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_42 O _ _ _).1 (h_le_hyp_11112 ⟨z, h⟩ ((MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_312 O _ _).2 c))) (tensorPower mvpolyPolyDef_388)
    (Nat.not_dvd_of_pos_of_lt ideal_zmod_eventually_lem (by omega)) (fun O => f2 p hp _ O p0) ?_ (polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) IsSubmoduleAbsExistsPred82) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g matrixLinearDef_936 g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, core_arithmetic_le_lem_1128, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, polynomial_rings_prop_of_supp_lem_6 (dvd_mul_right _ _) core_arithmetic_le_lem_1128, polynomial_rings_prop_of_supp_lem_6 (dvd_mul_left _ _) IsSubmoduleAbsExistsPred82, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := polynomial_rings_not_lem_24 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ polynomial_rings_prop_of_supp_lem_6 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact polynomial_rings_lt_lem_250 (.id F) (fun c => artin_galois_mem_lem_346 ξ _) (poly_coeff_iff_lem_4.2 ⟨q'', hq''.1, (hV' z).2⟩)

end PureShimura.H.PolynomialRingsNs1790
