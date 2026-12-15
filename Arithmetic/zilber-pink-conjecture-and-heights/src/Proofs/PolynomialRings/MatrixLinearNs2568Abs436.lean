import Proofs.SchemesCurves.MatrixLinearNs2568SchemesCurvesIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.ArtinGaloisNs2300 v M R)
theorem absDef_436 (r : W.IsSumExistsPred v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.PolynomialRingsNs1928 y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.ArtinGaloisNs2300 v M R, δ.CoreArithmeticNs3798 δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.PolynomialRingsNs1928 y (Ψ a) (x (δ.lam a))) → δ'.ArtinGaloisNs1958 x y := by
  have e : (δ.lam.comp (IsCoreArithmeticEqPred δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((schemes_curves_le_lem_368 (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.PolynomialRingsNs1928 y (Ψ a) (x (δ.lam a))) →
      W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp (δ.lam.comp (IsCoreArithmeticEqPred δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← schemes_curves_le_lem_368 a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.core_arithmetic_eq_of_prime_lem_4, _, δ.g, e.symm ▸ δ.matrixLinearDef_1292, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem polynomial_rings_dvd_lem_62 (μ : S →+* R) {b : S} {c : AlgebraicNumbers} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap AlgebraicNumbers ℂ).toIntAlgHom
    (algebraMap AlgebraicNumbers ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (schemes_curves_eq_lem_2354 c))).algHom (algebraMap AlgebraicNumbers W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem ideal_dvd_lem_2 {n : ℕ} {t : Fin n → R} (g : PolynomialRingsNs712 p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.SchemesCurvesNs726 H N)
include A
theorem polynomial_rings_exists_lem_710 {ε : S →+* ℂ} (h : W.ArtinGaloisNs1088 y ε) {b : S} {c : AlgebraicNumbers} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ A.polynomial_rings_iff_lem_382 h.convex_measure_mem_lem_12 c)
variable (P : W.PolynomialRingsNs172 N v) (polynomial_rings_eq_lem_6840 : IsPolynomialRingsEqPred212)
include P polynomial_rings_eq_lem_6840
theorem sig (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (x : R →+* v.V) : ∃ σ, ArtinGaloisNs78 v.V σ ∧ ∀ (b : δ.S) (c : AlgebraicNumbers), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := tendsto_eq_lem_400 p _ R _ P.pr.1 δ.matrixLinearDef_1292
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (polynomial_rings_eq_lem_6840 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.matrixLinearDef_1292 (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (polynomial_rings_dvd_lem_62 (ι.comp δ.lam) f)).trans (congrArg σ (polynomial_rings_exists_lem_710 A h f))⟩
variable (pt : ArtinGaloisNs26)
include pt
theorem up (η : R →+* Q) (g : PolynomialRingsNs712 p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.ArtinGaloisNs1958 (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (polynomial_rings_eq_lem_6840 p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.matrixLinearDef_1292 x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((polynomialRingsDef_562 v (x.comp η)).comp δ.lam) δ.primeDef_224).1 fun b c' f =>
    (congrArg Subtype.val (c _ (polynomial_rings_dvd_lem_62 δ.lam f))).trans (polynomial_rings_exists_lem_710 A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem polynomial_rings_eq_lem_4160 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) : IsMatrixLinearIffPred150 := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.primeDef_224.val_lt_lem_294.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, schemes_curves_eq_lem_2274 A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.matrixLinearDef_1292, δ.iso,
    x₀, y₀, h₀.tensor_liouville_le_lem_2 δ.primeDef_224.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P polynomial_rings_eq_lem_6840 pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P polynomial_rings_eq_lem_6840 tendsto_eq_lem_400 x
    obtain ⟨y', u, k, c⟩ := matrix_linear_exists_lem_880 A (schemes_curves_mem_lem_256 A P h) h₀.convex_measure_mem_lem_12
    refine ⟨?_, fun y f => ⟨A.complex_analytic_eq_lem_4 (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.primeDef_224).1 fun b c' f => (e b c' f).trans (((δ.primeDef_224.convex_measure_eq_lem_4656 σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.polynomial_rings_iff_lem_382 h₀.convex_measure_mem_lem_12 c')).matrix_linear_eq_of_mvpoly_poly_lem_8 (f ▸ A.polynomial_rings_iff_lem_382 (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (schemes_curves_mem_lem_256 A P h) k
    have r := schemes_curves_mem_lem_228 A P δ.primeDef_224 h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := schemes_curves_le_lem_462 A (schemes_curves_mem_lem_256 A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((polynomialRingsDef_562 v x).comp (δ.lam.comp (IsCoreArithmeticEqPred δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (cont_measurable_norm_eq_lem σ.symm c') (Ψ.injective ((schemes_curves_le_lem_368 b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.PolynomialRingsNs1928 y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.PolynomialRingsNs1928 y₁ (Ψ a) (x (δ.lam ((IsCoreArithmeticEqPred δ.S Ψ.toRingHom).symm (IsCoreArithmeticEqPred δ.S _ a)))) := g (IsCoreArithmeticEqPred δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.primeDef_224.le a)
    have g2 := fun a => (A.schemes_curves_iff_lem_96 m f.convex_measure_mem_lem_12).2 (g' a)
    obtain ⟨δ', a, b⟩ := absDef_436 δ (Ψ := Ψ.trans (W.π (matrixMatrixDef_106 γ.1)).toRingEquiv) (by
      have := schemes_curves_eq_lem_3012 A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.schemes_curves_exists_lem_186 m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (schemes_curves_mem_lem_256 A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.ArtinGaloisNs1958 x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.SchemesCurvesNs244 σ y y' w → MatrixLinearNs774 M (w M) (u M) →
        ∀ a : δ.S, W.PolynomialRingsNs1928 y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.primeDef_224.val_lt_lem_294.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P polynomial_rings_eq_lem_6840 pt (.id R) δ.matrixLinearDef_1292 1 (ideal_dvd_lem_2 δ.matrixLinearDef_1292)
    obtain ⟨y', w, k', c'⟩ := core_arithmetic_exists_lem_286 k L.1 L.2 e.convex_measure_mem_lem_12
    obtain ⟨δ', a, b⟩ := absDef_436 δ (schemes_curves_mem_lem_228 A P δ.primeDef_224 h k t) (schemes_curves_le_lem_462 A (schemes_curves_mem_lem_256 A P h) t) (c x ((σ.toRingHom.comp (polynomialRingsDef_562 v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
