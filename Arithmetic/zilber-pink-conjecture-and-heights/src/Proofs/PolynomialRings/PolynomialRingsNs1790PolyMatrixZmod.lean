import Proofs.PolynomialRings.PolynomialRingsNs1790SchemesCurvesIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs1790
open MvPolynomial PureShimura.H.PolynomialRingsNs296 PureShimura.H.ArtinGaloisNs2130 PureShimura.PolynomialRingsNs280 MatrixLinearNs2372.CurveReduction
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : CoreArithmeticNs428 C ζ m l Y} {I : CoreArithmeticNs30 C m'} {p : IsPolynomialRingsEqPred490 D.n ℝ} {Ψ h_eq_hyp_2736 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem poly_matrix_zmod_eq_lem {k : ℕ} {A B : CoreArithmeticNs1920 k ℤ} (h : MatrixLinearNs774 l (A * B) (B * A)) : Commute (matrix_linear_exists_lem_470 l A) (matrix_linear_exists_lem_470 l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem AbelianHeightsNs16.IsConvexMeasureExistsPred2 (S : AbelianHeightsNs16 Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ h_eq_hyp_2736)
    (hb : ∀ o, b o ∈ h_eq_hyp_2736 ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 u) {ξ : Fin m' → F} (G : CoreArithmeticNs3620 Λ F) (ok : G.ConvexMeasureSitesNs2 I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial h_eq_hyp_2736 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (matrix_linear_le_lem_238 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* F) (g : Λ.G), (∀ x, φ x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.absDef_436 g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have h_lt_hyp_930 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : h_eq_hyp_2736 ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : h_eq_hyp_2736 => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := artin_galois_eq_lem_96 (Polynomial.eval₂RingHom (i.comp (mvpolyPolyDef_146 (Subtype.val : h_eq_hyp_2736 → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (mvpolyPolyDef_146 fun ψ : h_eq_hyp_2736 => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (mvpolyPolyDef_146 Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (mvpolyPolyDef_146 _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : h_eq_hyp_2736 => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [mvpolyPolyDef_146]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [mvpolyPolyDef_146, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [h_lt_hyp_930], by simp [mvpolyPolyDef_146, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [mvpolyPolyDef_146, matrix_linear_le_lem_238, ← hτ]⟩)
  have MatrixLinearSizeNs := artin_galois_mem_lem_346 w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨MatrixLinearSizeNs (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have log_sum_prod_exists_lem : ∀ o, u o ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨MatrixLinearSizeNs (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have abelian_heights_eq_lem_2914 : ∀ r, T r ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨MatrixLinearSizeNs (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : polynomial_rings_mem_of_mvpoly_poly_lem_112 T ≤ polynomial_rings_mem_of_mvpoly_poly_lem_112 w := fun _ => polynomial_rings_lt_lem_250 (.id L) fun r => (abelian_heights_eq_lem_2914 r).1
  have matrix_linear_iff_lem_784 : ∀ x, V x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 w := fun x => polynomial_rings_lt_lem_250 (.id L) (fun o => (log_sum_prod_exists_lem o).1) (hV x)
  have coeffDef_70 : ∀ x ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (artin_galois_eq_lem_2930 _ h).trans (artin_galois_eq_lem_2930 φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.hasDerivDef_10 x).1)
    (G.j.comp φ) (fun o => (log_sum_prod_exists_lem o).1) matrix_linear_iff_lem_784 fun o => by
      rw [val_lt_lem_80, (log_sum_prod_exists_lem o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((coeffDef_70 _ (artin_galois_mem_lem_346 T _)).trans (abelian_heights_eq_lem_2914 (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (artin_galois_eq_zero_lem_8 _ (artin_galois_mem_lem_346 T _) _).trans e1⟩,
    fun r => ⟨_, (coeffDef_70 _ (artin_galois_mem_lem_346 T _)).trans (abelian_heights_eq_lem_2914 (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← matrix_linear_eq_lem_10, coeffDef_70 _ x.2]
    refine polynomial_rings_lt_lem_250 (.id F) (fun k => hφ k ▸ ?_) (polynomial_rings_mem_lem_394 φ (artin_galois_mem_lem_346 w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [artin_galois_mem_lem_346 _ _, artin_galois_mem_lem_346 _ _, val_mem_lem_74 S.e0 (hτ ▸ artin_galois_mem_lem_346 _ _), artin_galois_mem_lem_346 _ _]
  · rw [coeffDef_70 _ (S.card_mem_lem_28 h), artin_galois_mem_lem_24 φ (natCast_mem _ _) (m1 ψ h).1, sum_mem_lem, (m1 ψ h).2]
  · rw [coeffDef_70 _ (S.hasDerivDef_10 x).2, artin_galois_mem_lem_24 φ (natCast_mem _ _) (matrix_linear_iff_lem_784 x), sum_mem_lem]
    exact congrArg _ (G.j.injective (((val_lt_lem_80 φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem AbelianHeightsNs16.complexAnalyticDef_6 (S : AbelianHeightsNs16 Λ I.c₀ p Ψ t N e M ν a i J T u V) (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (core_arithmetic_prop_of_prime_lem_8 : IsIdealExistsPred12) (pu : IsMvpolyPolyCoeffEqZeroPred8) (polynomial_rings_prop_of_mvpoly_poly_lem_814 : PureShimura.N.IsValProdExistsPred2) (matrix_linear_le_lem_378 : IsPolynomialRingsLtPred34 C)
    {x} {k : AlgClosureLoc10} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : ArtinGaloisNs1958 I ζ x fun i => y i) (ad : IsComplexAnalyticMemPred8 D U (x false))
    (pr : D.MatrixLinearNs80 U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (polynomial_rings_eq_lem_7340 : ∀ i, (y i : ℂ) ∈ O)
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
      exact (poly_matrix_zmod_eq_lem (matrix_linear_le_lem_378 σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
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

end PureShimura.H.PolynomialRingsNs1790
