module
public import Proofs.ArtinGalois.VSeparableExists2
public import Proofs.MatrixLinear.VMatrixLinearEq
public import Proofs.ArtinGalois.VSubmodule132

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]
set_option linter.unusedSectionVars false

theorem polynomial_rings_eq_lem_6832 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := separable_exists_lem_2 ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem schemes_curves_le_lem_428 (d : Derivation k F F) (P : CoreArithmeticNs226 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := sum_mem_of_separable_lem_2 (artin_galois_exists_lem_162 P P.artin_galois_ne_zero_lem_570.2.1) (separable_ne_zero_lem P P.artin_galois_ne_zero_lem_570.2.1)
  obtain ⟨s1, s2⟩ := hs P (artin_galois_ne_zero_lem_778 P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => artin_galois_le_of_sum_lem_4 d P (artin_galois_ne_zero_lem_778 P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := artin_galois_exists_lem_660 P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.artin_galois_ne_zero_lem_570.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (artin_galois_ne_zero_lem_778 P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem schemes_curves_ne_zero_lem_108 (P : CoreArithmeticNs226 k F) {u : F} (hu : P.nat_deg_exists_lem u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hu
  exact ⟨this, by rw [P.sum_eq_zero_lem_206 this, hu, P.artin_galois_ne_zero_lem_570.1]⟩

theorem schemes_curves_eq_lem_3734 {d : Derivation k F F} (hd : d ≠ 0) (P : CoreArithmeticNs226 k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (artin_galois_eq_zero_of_separable_lem_2 (separable_ne_zero_lem P P.artin_galois_ne_zero_lem_570.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (schemes_curves_le_lem_428 d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (artin_galois_ne_zero_lem_778 P))

theorem schemes_curves_ne_zero_lem_194 {d : Derivation k F F} (hd : d ≠ 0) (P : CoreArithmeticNs226 k F) {u : F} (hu : P.nat_deg_exists_lem u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (artin_galois_eq_zero_of_separable_lem_2 (separable_ne_zero_lem P P.artin_galois_ne_zero_lem_570.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (schemes_curves_ne_zero_lem_108 P hu).2, div_self ((P.1.ne_zero_iff).2 (artin_galois_ne_zero_lem_720 P))]
  refine ⟨fun e => hd (artin_galois_eq_zero_of_separable_lem_2 (separable_ne_zero_lem P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (artin_galois_ne_zero_lem_720 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (schemes_curves_le_lem_428 d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (artin_galois_ne_zero_lem_778 P))

theorem schemes_curves_ne_zero_lem_158 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := separable_exists_lem_6 hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (artin_galois_eq_zero_of_separable_lem_2 inferInstance d e)

theorem schemes_curves_exists_lem_208 {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, SchemesCurvesNs732 d W := by
  obtain ⟨t, t₁, t₂⟩ := card_dvd_lem (k := k) (F := F)
  obtain ⟨s, hs⟩ := sum_mem_of_separable_lem_2 t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (artin_galois_eq_zero_of_separable_lem_2 t₂ d e)
  have fin : ∀ f : F, {P : CoreArithmeticNs226 k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
    · simp
    exact (convex_measure_lt_lem_4 linear_recurrence_eq_lem_96).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.nat_deg_exists_lem (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (convex_measure_lt_lem_4 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.nat_deg_exists_lem (d P.u) = 0 by
    rw [CoreArithmeticNs226.nat_deg_exists_lem, (artin_galois_le_of_sum_lem_4 d P c.1.1 s1 c.2.le c.1.2 (artin_galois_ne_zero_lem_778 P).le (s2 _ (artin_galois_ne_zero_lem_778 P).le)).antisymm
      (c.2.ge.trans (schemes_curves_le_lem_428 d P c.1.1)), WithZero.log_one, neg_neg])

theorem schemes_curves_ne_zero_lem_46 {W D : CoreArithmeticNs1746 k F} (h : LinearRecurrenceNs6 (W + D)) (hD : D ∈ submoduleDef_110 k F) : LinearRecurrenceNs6 W := fun E => by
  rw [h E, add_sub_right_comm, artin_galois_eq_lem_1180 hD]

theorem SchemesCurvesNs732.abelianHeightsDef_12 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : CoreArithmeticNs1746 k F}
    (h : SchemesCurvesNs732 d W) : LinearRecurrenceNs6 W := by
  classical
  obtain ⟨t, ht, -⟩ := card_dvd_lem (k := k) (F := F)
  have t0 := schemes_curves_ne_zero_lem_158 hd ht
  have : CoreArithmeticNs2252 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have h_step_hyp_26580 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨h_step_hyp_41136, W₀, h₀⟩ := artin_galois_mem_lem_860 (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := artin_galois_eq_lem_5590 (RatFunc.adjoin_X (K := k))
  have matrixLinearDef_936 := matrix_linear_eq_zero_lem_586 (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • IsConvexMeasureExistsPred2 (e none)).degree = 0 := by simp [h₀.abelianHeightsDef_12.deg_ne_lem.1, matrixLinearDef_936]
  obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := artin_galois_ne_zero_lem_230.1 (artin_galois_mem_of_deg_lem_2 dg (by
    have := schemes_curves_prop_lem_330 (W₀ + 2 • IsConvexMeasureExistsPred2 (e none))
    rw [dg, matrixLinearDef_936] at this
    omega))
  have key : ∀ (Q : CoreArithmeticNs226 k F) (π : RatFunc k), ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).tensor_liouville_le_lem_2 Q).nat_deg_exists_lem π = 1 →
      Q.nat_deg_exists_lem (d (φ π)) = (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.nat_deg_exists_lem (φ π) = (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).e Q := ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).artin_galois_iff_lem_626 Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).polynomial_rings_lt_lem_40 Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (schemes_curves_ne_zero_lem_108 _ hπ).1
    have u0 := pow_ne_zero (n + 1) (artin_galois_ne_zero_lem_720 Q)
    have := schemes_curves_eq_lem_3734 hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.sum_eq_zero_lem_206 p0, o, hn, map_pow, Q.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [CoreArithmeticNs226.nat_deg_exists_lem, this, ← CoreArithmeticNs226.nat_deg_exists_lem, Q.artin_galois_ne_zero_lem_4 (pow_ne_zero _ (artin_galois_ne_zero_lem_720 Q)) (schemes_curves_ne_zero_lem_194 hd Q Q.artin_galois_ne_zero_lem_570.2.1).1,
      ← zpow_natCast, Q.artin_galois_eq_zero_lem_668, Q.artin_galois_ne_zero_lem_570.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := matrix_linear_exists_lem_1084 (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ) h₀ (W := W + (val_iff_lem_160 k (d t) + val_iff_lem_160 k (φ f))) fun Q => by
    have a := congrArg (· ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).tensor_liouville_le_lem_2 Q)) hf
    have b : Q.nat_deg_exists_lem (φ f) = _ := (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).artin_galois_iff_lem_626 Q f
    simp only [supp_eq_lem_4, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).tensor_liouville_le_lem_2 Q)
    cases o with
    | none =>
      have MatrixLinearNs766 : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668, e₁]; rfl)
      have c' : Q.nat_deg_exists_lem t = -(ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).e Q := 
        h_step_hyp_26580 ▸ ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 φ).artin_galois_iff_lem_626 Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, h_step_hyp_26580, d.leibniz_inv, smul_eq_mul, neg_mul, CoreArithmeticNs226.nat_deg_exists_lem, Valuation.map_neg, ← CoreArithmeticNs226.nat_deg_exists_lem,
        Q.artin_galois_ne_zero_lem_4 (pow_ne_zero _ (inv_ne_zero MatrixLinearNs766)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.artin_galois_eq_zero_lem_668, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← supp_eq_lem_4, e₂]
        simp)
      rw [map_sub, h_step_hyp_26580, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact schemes_curves_ne_zero_lem_46 hω.abelianHeightsDef_12 (add_mem (artin_galois_ne_zero_lem_230.2 ⟨_, t0, rfl⟩)
    (artin_galois_ne_zero_lem_230.2 ⟨_, (_root_.map_ne_zero φ).2 linear_recurrence_eq_lem_96, rfl⟩))

end ArtinGaloisNs1868.V

end
