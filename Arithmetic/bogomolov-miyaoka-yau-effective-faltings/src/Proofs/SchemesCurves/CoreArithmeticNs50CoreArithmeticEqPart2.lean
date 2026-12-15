import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open CategoryTheory AlgebraicGeometry SmoothCurve

namespace SchemesCurvesNs216

theorem core_arithmetic_eq_lem_300 {L : Type} [Field L] {C : Subring L} {x y : L} (h : IsMatrixLinearNeZeroPred60 C x) (h' : IsMatrixLinearNeZeroPred60 C y) :
    IsMatrixLinearNeZeroPred60 C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mvpolyPolyAbsDef (h : CoreArithmeticStruct424) {m : ℕ} (σ : SchemesCurvesNs10 m) : ∃ Φ : CoreArithmeticStruct470, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.MatrixLinearNs30 E m),
    σ.ConvexMeasureNs74 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing (τ.y j).polynomial_rings_prop_lem_22} →
      ∃ w, Φ.IsAbelianHeightsPropPred18 Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.val_fld_6138 σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.val_fld_332 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, artin_galois_eq_lem_7100, hc⟩ := h.val_fld_3672 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, measurableDef_2, eqn, hf, supp⟩ := h.val_fld_4440 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨core_arithmetic_eq_lem_17060, n, n', s, r, val_exists_of_deriv_coeff_lem⟩ := h.val_fld_4934 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := core_arithmetic_eq_lem_300 (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, artin_galois_eq_lem_7100⟩, Z, z, f, eqn⟩, n, n', s, r, 16, core_arithmetic_eq_lem_17060, by norm_num, val_exists_of_deriv_coeff_lem⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.val_fld_5494 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := val_exists_of_deriv_coeff_lem ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (AbelianHeightsStateNs.core_arithmetic_eq_lem_2052.val_fld_1976 _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (AbelianHeightsStateNs.core_arithmetic_eq_lem_2052.val_fld_1976 _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := core_arithmetic_eq_lem_1570.val_fld_5968 E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end SchemesCurvesNs216

theorem schemes_curves_eq_lem_694 (h : CoreArithmeticStruct424) : SmoothCurve.CompleteVarieties := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.generic g m hyp
  choose Φ hΦ using fun i => SchemesCurvesNs216.mvpolyPolyAbsDef h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end Arithmetic2.CoreArithmeticNs50
