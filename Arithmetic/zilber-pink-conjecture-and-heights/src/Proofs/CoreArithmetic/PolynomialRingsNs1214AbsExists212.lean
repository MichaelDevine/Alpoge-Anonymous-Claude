import Proofs.CoreArithmetic.MatrixLinearNs44SchemesCurvesNs522
import Proofs.MatrixLinear.MatrixLinearNs44Mono
import Proofs.MatrixLinear.MatrixLinearNs44MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.PolynomialRingsNs1214
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_1670)

theorem abs_exists_lem_212 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕) (h : MatrixLinearNs2372.F.Closed2 X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem abs_mem_lem_38 (v : ConvexMeasureNs1330) {E : PolynomialRingsNs280} {Δ} (a : SchemesCurvesGaloisNs E.L E.y₀ Δ) {R} (c : MatrixLinearNs2372.F.Closed2 E.X E.IsNormAbsExistsPred8 R) (i : abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) R = R)
    {S : Set (matrixLinearDef_768 E.n)} (s : S ⊆ Δ) : MatrixLinearNs2372.F.Closed2 E.X (matrixMatrixDef_114 E Δ) (abelian_heights_le_lem_94 Δ {z ∈ R | ∀ g ∈ S, arithmeticAction g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, linear_recurrence_eq_lem_228, nm⟩ := (v.primeDef_258 E).2 Δ a
  obtain ⟨T, t1, t2⟩ := abelian_heights_eq_lem_8 (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := linear_recurrence_iff_lem_94.1 c
  refine ((polynomial_rings_prop_lem_952 v a).cl _).2 ⟨linear_recurrence_iff_lem_94.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ polynomial_rings_mem_lem_578 v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    artin_galois_eq_lem_3646.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, AbelianHeightsNs16.core_arithmetic_eq_lem_24950]⟩⟩
  choose! f g1 g2 coreArithmeticDef_2204 using fun t (w : t ∈ T) => show ∃ f ∈ finrankDef_12 E, f (arithmeticAction t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, arithmeticAction g z ∈ R) → f z = 0 by
    have m := polynomial_rings_mem_lem_578 v.lv (le (t1 t w)) u
    by_cases o : arithmeticAction t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, arithmeticAction g (arithmeticAction t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (AbelianHeightsNs16.matrix_linear_eq_lem_4446 t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (polynomial_rings_mem_lem_578 v.lv (le (s p)) m) q
      exact ⟨_, matrix_linear_mem_lem_348 v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (arithmeticAction t z), card_prod_ne_zero_lem_2 (R := finrankDef_12 E) fun t w => matrix_linear_mem_lem_348 v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← AbelianHeightsNs16.core_arithmetic_eq_lem_24950, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine coreArithmeticDef_2204 t p _ (artin_galois_eq_lem_3646.1 i _ (linear_recurrence_eq_lem_228.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← AbelianHeightsNs16.core_arithmetic_eq_lem_24950, ← inv_mul_cancel_right (g' * l⁻¹) g', AbelianHeightsNs16.core_arithmetic_eq_lem_24950]
  exact artin_galois_eq_lem_3646.1 i _ (linear_recurrence_eq_lem_228.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem core_arithmetic_eq_lem_13212 : IsCoreArithmeticEqPred2556 := fun v matrixDetMatrixDef_20 D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := IsAbsExistsPred14 (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | PolynomialRingsNs64 θ N (Fin.cons p y : Fin (r + 1) → _)} →
      IsMvpolyPolyAbsExistsPred30 D.L D.y₀ Γ C (abelian_heights_le_lem_94 Γ (Z ∩ ⋂ q ∈ s, arithmeticAction (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := tensorPower v D r
  obtain ⟨E, e, h⟩ := matrix_eq_lem_36 P D
  have a3 := fun D => artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := matrix_linear_exists_lem_410 h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, MatrixLinearNs2372.F.Closed2 E.X E.IsNormAbsExistsPred8 R ∧ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      tendstoDef_18 e x p ∈ R ↔ p ∈ D.X ∧ PolynomialRingsNs64 θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((polynomial_rings_prop_lem_952 v (a3 E)).cl _).1 (abs_mem_lem_40 (δ := N) v B (polynomial_rings_prop_lem_952 v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (matrixDef_8 v h).2 fun l => (p1 l).comp (matrixDef_8 v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((core_arithmetic_iff_lem_788 h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (PolynomialRingsNs64 θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [core_arithmetic_exists_lem_1236 (e := e) x p, congrArg (π _) (core_arithmetic_eq_lem_6668 (e := e) x p)]
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := abs_exists_lem_212 (polynomial_rings_prop_lem_952 v a).n (abs_mem_lem_38 v a c i (S := (fun q => mvpoly_poly_eq_lem_28 e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k linear_recurrence_eq_lem_486 using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrixDetMatrixDef_20 D
  have matrixLinearDef_936 : CombinatoricsGraphNs1064.matrixMatrixDef_4 P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have mvpolyPolyDef_950 : P.detDef_26 (artinGaloisDef_1108 ℂ 1) x = 1 := by
    have := (IsAbsPropPred42 v.fr (polynomial_rings_eq_lem_90 v.lv (one_mem (P.core_arithmetic_eq_of_matrix_lem_476 1))) w).2 (CombinatoricsGraphNs1064.tensorKronecker P x)
    rw [AbelianHeightsNs16.core_arithmetic_eq_lem_248, show CombinatoricsGraphNs1064.tensorKronecker P x * IsAbsPropPred2 P 1 = _ from (congrArg _ matrix_eq_lem_1670).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 matrixLinearDef_936)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (polynomial_rings_eq_lem_3516 Γ (polynomial_rings_prop_lem_952 v ar).g1 (k f)).2 (fun p => f (tendstoDef_18 e x p))
    (polynomial_rings_mem_lem_244 h v.ch ((v.mvpolyPolyIdealDef_138 E Δ (polynomial_rings_prop_lem_952 v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (linear_recurrence_eq_lem_486 f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((core_arithmetic_iff_lem_788 h x p).2 ⟨w, q⟩)
      rwa [core_arithmetic_iff_lem_100, AbelianHeightsNs16.core_arithmetic_eq_lem_248, IsAbsPropPred2, mvpoly_poly_supp_eq_lem_38, core_arithmetic_eq_lem_17064 h v.ch w q, mvpolyPolyDef_950, one_mul] at this) ((linear_recurrence_eq_lem_486 f u).2.2.elim fun C o => ⟨C / CombinatoricsGraphNs1064.matrixMatrixDef_4 P x ^ k f, fun p q => by
      have := o _ ((core_arithmetic_iff_lem_788 h x p).2 ⟨w, q⟩)
      rw [CombinatoricsGraphNs1064.matrixMatrixDef_4, CombinatoricsGraphNs1064.tensorKronecker, core_arithmetic_mem_lem_536 h v.ch w q, show -star (tendstoDef_18 e _ _) = _ from core_arithmetic_eq_lem_16482 _ _ fun t : ℂ => -star t, core_arithmetic_mem_lem_314 h, core_arithmetic_eq_lem_17064 h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' matrixLinearDef_936) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ tendstoDef_18 e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 matrix_linear_le_lem_2088 (tendstoDef_18 e x p)).trans
    ((and_congr_left' ((core_arithmetic_iff_lem_788 h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (mvpoly_poly_eq_lem_1986 p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, tendstoDef_18 e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [core_arithmetic_iff_lem_100, AbelianHeightsNs16.core_arithmetic_eq_lem_248, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [core_arithmetic_iff_lem_100, AbelianHeightsNs16.core_arithmetic_eq_lem_248, AbelianHeightsNs16.matrix_linear_eq_lem_4446, ← m]
    obtain ⟨α, matrix_linear_le_lem_2040, β, polynomial_rings_le_lem_1078, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := core_arithmetic_iff_lem_196 e z'
    rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_662] at r
    have n : ∀ t, tendstoDef_18 e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [core_arithmetic_iff_lem_100, AbelianHeightsNs16.core_arithmetic_eq_lem_248, ← r.1] using artin_galois_eq_lem_3646.1 i _ ((matrix_linear_exists_lem_814 h v _).2 ⟨α, matrix_linear_le_lem_2040, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, polynomial_rings_le_lem_1078, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [core_arithmetic_iff_lem_100, AbelianHeightsNs16.core_arithmetic_eq_lem_248] using q.2 _ ⟨j, l, rfl⟩),
      AbelianHeightsNs16.matrix_linear_eq_lem_4446 (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := polynomial_rings_eq_lem_4406 p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end PureShimura.MatrixLinearNs44.PolynomialRingsNs1214
