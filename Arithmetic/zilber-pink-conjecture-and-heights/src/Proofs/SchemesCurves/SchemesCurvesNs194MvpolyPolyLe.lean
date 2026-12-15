import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.SchemesCurves.SchemesCurvesNs194PrimeSpectrumIdeal
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
open CoreArithmeticNs1734
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem mvpoly_poly_le_of_submodule_lem (el : IsIdealExistsPred70) (hp : p.Prime) (h : MatrixLinearNs1720 p S) {η : R →+* S} (e : SchemesCurvesNs418 p η) : SchemesCurvesNs922 p η :=
  schemes_curves_prop_of_ideal_lem_12 fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem polynomial_rings_eq_lem_6690 {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = polynomial_rings_eq_lem_4420 p S) {f : R ⧸ polynomial_rings_eq_lem_4420 p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : SchemesCurvesNs418 p η :=
  schemes_curves_eq_of_surj_lem_2 mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) (hp : p.Prime) (h : MatrixLinearNs1720 p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ polynomial_rings_eq_lem_4420 p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), SchemesCurvesNs752 p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = polynomial_rings_eq_lem_4420 p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := IsSuppAbsLePred hp (mvpoly_poly_le_of_submodule_lem el hp pa (polynomial_rings_eq_lem_6690 s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, polynomial_rings_eq_lem_6690 s k e c⟩, s, k, c⟩

theorem polynomial_rings_eq_zero_of_inj_lem_4 (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) : IsPolyValExistsPred2 := by
  refine ⟨fun p R S O _ _ _ η hp pa measurableDef_2 φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (polynomial_rings_eq_lem_4420 p O)
    obtain ⟨f, e, c⟩ := id measurableDef_2
    have card_le_lem_444 : RingHom.ker ((mk (polynomial_rings_eq_lem_4420 p O)).comp x) = (polynomial_rings_eq_lem_4420 p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := IdealPrimeStruct16 e c ((mk (polynomial_rings_eq_lem_4420 p O)).comp x) Q (h.trans card_le_lem_444.symm) (fun _ u => card_le_lem_444.ge (ideal_prime_surj_exists_lem x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (ideal_prime_surj_exists_lem x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := mvpoly_poly_le_of_submodule_lem el hp pa measurableDef_2 q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (polynomial_rings_eq_lem_4420 p O)
  let := Ideal.Quotient.field (polynomial_rings_eq_lem_4420 p S)
  refine finrank_exists_of_card_abs_lem i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    SchemesCurvesNs752 p ψ χ γ → SchemesCurvesNs752 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := mvpoly_poly_le_of_submodule_lem el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := IsCoreArithmeticEqPred2 e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, polynomialRingsDef_124 l v.1.2 a.2.2.1 v.2.2.1 w, polynomial_rings_eq_lem_6690 s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' core_arithmetic_eq_lem_15176⟩
  have t1 := congrArg γ core_arithmetic_eq_lem_15176
  have t2 := congrArg γ' core_arithmetic_eq_lem_15176
  have matrix_linear_le_lem_2088 : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, matrix_linear_le_lem_2088, h T χ γ γ' g g' t]

end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs194
