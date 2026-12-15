import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
import Proofs.PolynomialRings.ConvexMeasureNs1604MvpolyPolyIdeal
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs3388
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs

theorem core_arithmetic_prop_of_prime_lem_8 (h : PureShimura.ConvexMeasureNs1604.IsIdealExistsPred12) : MatrixLinearNs832.ConvexMeasureNs1604.IsIdealExistsPred12 := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem core_arithmetic_eq_lem_1694 (h : PureShimura.ConvexMeasureNs1604.IsPolynomialRingsIffPred40) : MatrixLinearNs832.ConvexMeasureNs1604.IsPolynomialRingsIffPred40 := h
theorem mvpoly_poly_ideal_mem_lem_2 (h : PureShimura.ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32) : MatrixLinearNs832.ConvexMeasureNs1604.IsMatrixLinearEventuallyPred32 := h
theorem core_arithmetic_eq_lem_6614 (h : PureShimura.ConvexMeasureNs1604.IsMatrixLinearEqPred664) : MatrixLinearNs832.ConvexMeasureNs1604.IsMatrixLinearEqPred664 := h
theorem core_arithmetic_exists_lem_408 (h : IsArtinGaloisExistsPred296) : PureShimura.ConvexMeasureNs1604.IsMatrixLinearEqPred664 := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.PolynomialRingsNs30 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.PolynomialRingsNs30 K ∧ IsPrimeValExistsPred4 fun p V => m.CoreArithmeticNs3170 V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, MatrixLinearNs996, a⟩ := H K le_rfl d.1
  exact ⟨N, MatrixLinearNs996, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem val_prod_exists_lem_2 (c : F.ArtinGaloisNs674) : PureShimura.ConvexMeasureNs1604.IsCoreArithmeticMemPred62 := fun _ _ h _ hy e => PureShimura.MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c h hy e
variable {T T' : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {m' : T'.MatrixLinearNs1644} {V : ValuationSubring ℂ}
theorem convex_measure_eq_lem_30 {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.ArtinGaloisNs1088 V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.prod_eq_lem_2 c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → PolynomialRingsNs1006 V (τ f)) : PolynomialRingsNs1006 V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem prod_eq_lem_2 (c : m'.κ →₀ ℕ) : m'.prod_eq_lem_2 c = e.r (m.prod_eq_lem_2 (c.mapDomain e.κ)) := by
  rw [MatrixLinearNs1644.prod_eq_lem_2, MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.finrankDef_12.1]
theorem abs_le_of_sum_lem (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem IsConvexMeasureExistsPred2 (y : T'.X) : m'.ArtinGaloisNs1088 V y ↔ m.ArtinGaloisNs1088 V (e.x y) := by
  simp only [MatrixLinearNs1644.ArtinGaloisNs1088, prod_eq_lem_2 e, e.finrankDef_12.1, (e.act y).2.2, e.finrankDef_12.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [abs_le_of_sum_lem]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.core_arithmetic_le_lem_2526 (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.matrix_linear_mem_lem_932 h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.finrankDef_12.1]; exact m'.core_arithmetic_mem_lem_880 V _) h
theorem ideal_prime_eq_zero_lem {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.core_arithmetic_le_lem_2526 (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.matrix_linear_mem_lem_932 h, e.r.commutes c⟩)
    (fun i => ⟨_, m.core_arithmetic_mem_lem_880 V _, (e.finrankDef_12.1 i).symm⟩) h
def submoduleDef_132 (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem rho (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => by
  rw [artin_galois_eq_lem_146, (e.act _).2.2, (e.act _).2.2, artin_galois_eq_lem_146, (e.act y).2.1, map_inv]
theorem IsWittSubspaceLePred2 {T : CombinatoricsGraphNs618} (f : T.R) : f ∈ T.polynomial_rings_exists_lem ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem core_arithmetic_prop_of_tendsto_lem_2 {η : T'.G} (h : m.MatrixLinearNs62 V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.val_exists_lem_148.2 ⟨IsWittSubspaceLePred2 _, m'.polynomial_rings_prop_lem_774 (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := ideal_prime_eq_zero_lem e ha
    show IsIntegral _ (T'.ρ η _)
    rw [rho]
    exact (m.val_exists_lem_148.1 ((h.1 a).2 (m.artin_galois_le_lem_568 bot_le b))).2.map_of_comp_eq (submoduleDef_132 e V) e.r.toRingHom rfl) (m'.val_exists_lem_148.1 i).2⟩
theorem schemes_curves_eq_lem_4032 : IsArtinGaloisIffPred132 := fun T T' m m' e V _ _ _ => by
  refine ⟨IsConvexMeasureExistsPred2 e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, core_arithmetic_prop_of_tendsto_lem_2 e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => submoduleDef_132 e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.finrankDef_12.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.finrankDef_12.2.2.1 c).1 h)
      (fun c h => (e.finrankDef_12.2.2.1 _).2 (by rwa [abs_le_of_sum_lem])) (fun c _ => ?_) (fun c _ => abs_le_of_sum_lem e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← prod_eq_lem_2]; rfl
  · have := core_arithmetic_prop_of_tendsto_lem_2 e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← artin_galois_exists_lem_764, inv_mul_cancel, map_one] at this
  · rw [IsConvexMeasureExistsPred2 e, IsConvexMeasureExistsPred2 e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.finrankDef_12.1, rho]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine convex_measure_eq_lem_30 e.n (fun b => e.κ (I b)) (τ.comp e.r) ((IsConvexMeasureExistsPred2 e y).1 p) ⟨_, (e.finrankDef_12.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [complexAnalyticDef_2, prod_eq_lem_2 e, e.finrankDef_12.1, e.finrankDef_12.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.finrankDef_12.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := ideal_prime_eq_zero_lem e ha
    have le : m.coreArithmeticDef_62 V ⊤ ≤ (m'.coreArithmeticDef_62 V ⊤).comap (submoduleDef_132 e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end PureShimura.MatrixLinearNs832.CoreArithmeticNs3388
