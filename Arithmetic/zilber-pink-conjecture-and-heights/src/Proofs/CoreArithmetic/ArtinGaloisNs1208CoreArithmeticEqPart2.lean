import Proofs.CoreArithmetic.ArtinGaloisNs1208Lt84
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.TensorLiouvilleNs16.T
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

theorem core_arithmetic_eq_lem_19024 (cn : IsConvexMeasureExistsPred152) (artin_galois_le_lem_2234 : IsMatrixLinearEqPred912) (mvpolyPolyAbsDef_78 : AbsStruct34) (eg : IsArtinGaloisExistsPred132) : IsValNeZeroPred4 := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, polynomial_rings_prop_lem_664, tac_step_4⟩ := id G
  obtain ⟨w, u⟩ := tac_step_4.matrix_linear_dvd_of_ideal_prime_lem
  have h1 : ∀ f ∈ m.B V ⊥, IsInjEqZeroPred m V f → ∀ y, m.ArtinGaloisNs1088 V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := cen h
    exact mvpoly_poly_eq_lem_4 G a (T.ev y : T.R →+* ℂ) V (val_lt_lem_84 h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      matrix_linear_eq_lem_8470 (T.ρ g).toRingEquiv f ▸ (val_iff_lem_178 w _ _).1 (n _ (u.tensorLiouvilleDef_10 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, PolynomialRingsNs2168 V Δ x f → IsInjEqZeroPred m V f := fun f a v w u =>
    mvpoly_poly_eq_lem_4 G a T.ι w (u.int (m.val_exists_lem_148.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => core_arithmetic_mem_lem_462 v (le o') η o t r
  refine ⟨h2, fun cp r Δ' primeDef_258 f a f' a' polynomial_rings_eq_lem_4404 v => ?_⟩
  obtain ⟨I, τ, k⟩ := (mvpolyPolyAbsDef_78 T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → m.WittSubspaceNs42 AlgebraicNumbers y → PolynomialRingsNs1006 V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      IsInjEqZeroPred m V f := fun f a polynomial_rings_eq_lem_4404 η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← artin_galois_exists_lem_764]
      exact (matrix_linear_eq_lem_120 artin_galois_le_lem_2234 G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[AlgebraicNumbers] T.R)) (fun f => (k.2.2.1 _).trans (artin_galois_eq_lem_146 ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (polynomial_rings_eq_lem_4404 _ _ _ k' fun i => artin_galois_eq_lem_146 (γ * η) x _ ▸ linear_recurrence_le_lem r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.matrix_linear_eq_lem_3452 η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp polynomial_rings_prop_lem_664 tac_step_4 cp A l.1 l.2.1 e w w' u u' _
      (m.val_exists_lem_148.2 ⟨fx _ (Finset.mem_singleton_self _), (m.val_exists_lem_148.1 b).2⟩) s) _ (((K η o).1.2 _).2 (abelian_heights_le_lem_94 K h o' r))
  have := Subgroup.fintypeOfIndexNeZero primeDef_258
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine core_arithmetic_eq_of_matrix_lem_334 V ?_ (prod_mem fun q _ => val_lt_lem_84 (abelian_heights_le_lem_94 K h o r) (b q))
    rw [artin_galois_eq_lem_146, T.polynomialRingsDef_124, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := prod_mem_of_card_lem_12 w this
  rw [map_mul, map_mul T.ι] at e
  exact (poly_card_lt_of_val_lem w e).imp (h3 f a (fun y I τ k r => (polynomial_rings_eq_lem_4404 y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (polynomial_rings_eq_lem_4404 y I τ k r).2) _ q.out.2)

end PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
