import Proofs.CoreArithmetic.SchemesCurvesNs948CoreArithmetic1676
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticMem
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticMemPart2
import Proofs.CoreArithmetic.SchemesCurvesNs948DetMem
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs2466
open Lie (MatrixLinearNs34)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)
section
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N k : ℕ} {a b : CoreArithmeticNs3552 e L} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {U V T : mvpolyPolySuppDef_14 e}
  {φ : a.R →+* a.R} {I : matrixLinearDef_1556 a U φ k} {n : ArtinGaloisNs1350 e}
end
def IsAbsExistsPred286 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ (r : PolynomialRingsNs1660 e.toLoc) N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∀ b κ V π y g, PolynomialRingsNs1658 N b κ I n V π y g → ∀ (f : U.S →+* CoreArithmeticNs1734.MatrixLinearNs1250 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    MatrixLinearNs1276 r.ρ (F.comp y) → PolynomialRingsNs922 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem abs_lt_lem_160 (w : IsNcardAbsExistsPred22) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (mvpolyPolyIdealDef_138 : IsInjMemPred) (cn : IsCoreArithmeticIffPred54) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (hc : IsPolynomialRingsExistsPred430) (ld : IsCoreArithmeticMemPred2) : IsAbsExistsPred286 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_2454)) <| core_arithmetic_eq_lem_10648 mvpolyPolyIdealDef_138 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cn)) <| core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 hc <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 ld) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 core_arithmetic_eq_lem_13280)) <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ _ _ core_arithmetic_eq_lem_13280 _ ld _ hc _ polynomial_rings_iff_lem_218 _ cn _ mvpolyPolyIdealDef_138 _ fb _ coreArithmeticDef_926 r N M matrixDef_390 a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, artinGaloisDef_260, F⟩ f Z hf IsConvexMeasureExistsPred82 tensorLiouvilleDef_126 => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := coreArithmeticDef_926 _ b m'
  have ok := ((coreArithmeticDef_926 _ a m).2 _ l).1
  have h_eq_hyp_5822 := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.artinGaloisDef_1360 U (core_arithmetic_eq_lem_20546 w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, artin_galois_mem_lem_526, cm, -⟩ := polynomial_rings_iff_lem_218 M matrixDef_390 a m b m' N κ V _ _ _ F
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := (core_arithmetic_eq_lem_13280 _ (core_arithmetic_eq_lem_20546 w _).2.1).2 _ _ n hn
  have := ArtinGaloisNs2232.matrix_linear_prop_of_mvpoly_poly_lem_2 r
  have := ArtinGaloisNs2232.poly_iff_lem_22 r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have mvpolyPolyIdealDef_138 := mvpolyPolyIdealDef_138 _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M matrixDef_390 a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((mvpolyPolyIdealDef_138 _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((mvpolyPolyIdealDef_138 _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun IsConvexMeasureExistsPred82 _).symm⟩
  have fl := F.fl
  have MatrixLinearNs2338 := schemes_curves_prop_of_det_lem_2 (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((polynomial_rings_not_lem_24 _ ((r.ι.comp f).comp U.j) r.core_arithmetic_dvd_lem_44.1.1).mul ((core_arithmetic_le_lem_1128 I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← IsConvexMeasureExistsPred82, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), IsAbsExistsPred342 hm, ← mul_assoc]
      exact schemes_curves_prop_of_inj_lem_14 i z (A2 s t)
  rw [← pl.2.2.1] at artin_galois_mem_lem_526 cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, G, g1, g2⟩ := I'.fr
  have mvpoly_poly_le_of_submodule_lem := I'.ok.1.pad.2
  obtain ⟨⟨G', coreArithmeticDef_2204, -⟩, -⟩ := fb _ _ _ h_eq_hyp_5822 V.S I'.c.φ y V.pad mvpoly_poly_le_of_submodule_lem
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (core_arithmetic_le_lem_1128 u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok h_eq_hyp_5822 (mvpoly_poly_tot_deg_exists_lem_44 p _ b.R b.t ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ b.measurableDef_2) pl artinGaloisDef_260
    (linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 n1 _) (polynomial_rings_not_lem_24 _ _ V.pad.1) (linear_recurrence_eq_of_det_lem_2 core_arithmetic_le_lem_2850 (core_arithmetic_le_lem_1128 u).isRegular artin_galois_mem_lem_526)) (fun d => q ▸ PureShimura.SchemesCurvesNs588.combinatorics_graph_eq_lem_798 (schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 d)) (fl φ φ₁ d)) coreArithmeticDef_2204
    (q ▸ matrix_eq_lem_252 (matrix_eq_lem_2564 u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad mvpoly_poly_le_of_submodule_lem ⟨φ, l, g1⟩ ⟨φ₁, l₁, coreArithmeticDef_2204⟩)) hf IsConvexMeasureExistsPred82 tensorLiouvilleDef_126
    (fun s => schemes_curves_prop_of_inj_lem_14 i z (A1 s)) MatrixLinearNs2338)
def IsCoreArithmeticMemPred34 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 28)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ N k, IsMatrixLinearEqPred1472 e k fun I => ∀ n b κ V π y g, PolynomialRingsNs1658 N b κ I n V π y g → ∀ z ∈ V.CoreArithmeticStepNs2,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, CoreArithmeticNs3762.SchemesCurvesNs6 b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem abs_lt_lem_284 (w : IsNcardAbsExistsPred22) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (mvpolyPolyIdealDef_138 : IsInjMemPred) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (absDef_436 : IsPolynomialRingsMemPred36) (sp : IsSumExistsPred98) : IsCoreArithmeticMemPred34 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 mvpolyPolyIdealDef_138 <| core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 absDef_436 <| core_arithmetic_eq_lem_10648 sp <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ h3 _ sp _ absDef_436 _ polynomial_rings_iff_lem_218 _ mvpolyPolyIdealDef_138 N k M matrixDef_390 a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := card_prod_le_lem_40 (core_arithmetic_eq_lem_20546 w _) complexAnalyticDef_134 sum_eq_lem_1098 s.2.2.1 s.2.2.1
  have tensorPower := (core_arithmetic_eq_lem_20546 w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' tensorPower.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := core_arithmetic_prop_lem_3674 w sumZmodDef_10 sum_eq_lem_1098 s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := core_arithmetic_prop_lem_3674 w sumZmodDef_10 sum_eq_lem_1098 s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (core_arithmetic_le_lem_1128 u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((mvpolyPolyIdealDef_138 _ 0 b m' b m' _ _ _ _ _ _).2 (absDef_436 M matrixDef_390 a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨witt_subspace_eq_lem_336, _, c, c', core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := sp M matrixDef_390 b m' e.W (v.comp T.j) tensorPower _ (matrix_mem_lem_130 k' (coprime_exists_lem_14 h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.CoreArithmeticStepNs2, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (polynomial_rings_iff_lem_218 M matrixDef_390 a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (abs_exists_lem_388 hz)
      exact inj_eq_lem_368 e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.combinatoricsGraphDef_306 v).trans ((h1.combinatoricsGraphDef_306 v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((witt_subspace_eq_lem_336 b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := matrix_linear_ne_zero_lem_334 _ _ _ P (schemes_curves_eq_lem_1380 tensorPower.2 isUnit_one (expDef_4 core_arithmetic_exists_lem_182 d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl)
def IsCoreArithmeticExistsPred292 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 29)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {_ _ U _} I => U.AbelianHeightsNs490 → ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N,
  ∀ b κ V π y g, PolynomialRingsNs1658 N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, PolynomialRingsNs1658 N b κ I n U (.id _) y g
theorem abs_lt_lem_230 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (core_arithmetic_eq_lem_10620 : IsTotDegExistsPred4) (polynomial_rings_eq_lem_3886 : IsCoreArithmeticEqPred1658) (ar : IsCoreArithmeticExistsPred124) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (hf : IsCoreArithmeticMemPred54) (tensorPower : IsAbsExistsPred286) (submoduleDef_184 : IsCoreArithmeticMemPred34) : IsCoreArithmeticExistsPred292 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 polynomial_rings_eq_lem_3886) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 ar) <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 hf <| core_arithmetic_eq_lem_10648 tensorPower <| core_arithmetic_eq_lem_10648 submoduleDef_184 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_2454)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 core_arithmetic_eq_lem_13280)) <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ _ _ core_arithmetic_eq_lem_13280 _ fb _ submoduleDef_184 _ tensorPower _ hf _ coreArithmeticDef_926 _ ar _ ⟨r⟩ N M matrixDef_390 a m U φ I l nb d n hn b κ V π y g s mvpoly_poly_eq_lem_1152 h => by
  have W := core_arithmetic_eq_lem_20546 w e.toLoc
  have hm := s.2.2.1
  have st := (((sumZmodDef_10 p _ _ U W).2 V π hm).2.2.1 d mvpoly_poly_eq_lem_1152).1
  have inj := inj_ne_lem_6 st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (core_arithmetic_eq_lem_10620 p _ _ U W V π u hm d mvpoly_poly_eq_lem_1152).2 (fun z hz z' e1 => by
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (submoduleDef_184 N _ M matrixDef_390 a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (schemes_curves_dvd_lem_12 z c) (schemes_curves_dvd_lem_12 z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun witt_subspace_eq_lem_336 r, congrFun₂ core_arithmetic_exists_lem_182 i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, linear_recurrence_eq_lem_228⟩ := ar r _ U V π hm d mvpoly_poly_eq_lem_1152 z hz
      refine artin_galois_prop_lem_222 hu (tensorPower r N M matrixDef_390 a m U φ I l nb n hn b κ V π y g s f F f1 linear_recurrence_eq_lem_228 (core_arithmetic_prop_lem_1676.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := schemes_curves_dvd_lem_12 F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun linear_recurrence_eq_lem_228 v] at this
  obtain ⟨y, rfl⟩ := core_arithmetic_eq_lem_1748 π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, artinGaloisDef_260, F⟩ := s
  rw [← IsAbsExistsPred342 hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := sum_eq_lem_1098 p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, core_arithmetic_le_lem_2850, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, mvpoly_poly_le_of_submodule_lem⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', MatrixLinearNs2814.polynomial_rings_eq_lem_6, artin_galois_eq_lem_3544 (core_arithmetic_eq_lem_13280 _ U.pad).1 inj artinGaloisDef_260, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad mvpoly_poly_le_of_submodule_lem l' ⟨φ, l, g1⟩
    (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 _) U.pad.1 ((fb _ _ _ ((coreArithmeticDef_926 _ a m).2 _ l).1 U.S _ I.x U.pad mvpoly_poly_le_of_submodule_lem).2 G g1).1
      (schemes_curves_exists_lem_158 u core_arithmetic_le_lem_2850 (t2 ▸ matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (schemesCurvesDef_654 t1.2)) g2))⟩, abs_mem_lem_92 hm st F.deriv_norm_integral_le_lem_2, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := schemes_curves_eq_lem_2846 W sum_eq_lem_1098 π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact combinatorics_graph_mem_of_zmod_lem_2 inj hd (F.fl φ φ' d'))
theorem core_arithmetic_prop_lem_3852 (w : IsNcardAbsExistsPred22) (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (core_arithmetic_eq_lem_10620 : IsTotDegExistsPred4) (polynomial_rings_eq_lem_3886 : IsCoreArithmeticEqPred1658) (ar : IsCoreArithmeticExistsPred124)
    (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (cn : IsCoreArithmeticIffPred54) (mvpolyPolySuppDef_90 : IsPolynomialRingsExistsPred232) (ch : IsSurjExistsPred10) (tensorPower : IsAbsExistsPred286) (submoduleDef_184 : IsCoreArithmeticMemPred34) (deriv_norm_integral_le_lem_2 : IsCoreArithmeticExistsPred292) : IsIdealExistsPred60 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 polynomial_rings_eq_lem_3886) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 ar) <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cn)) <| core_arithmetic_eq_lem_10648 mvpolyPolySuppDef_90 <| core_arithmetic_eq_lem_10648 ch <| core_arithmetic_eq_lem_10648 tensorPower <| core_arithmetic_eq_lem_10648 submoduleDef_184 <| core_arithmetic_eq_lem_10648 deriv_norm_integral_le_lem_2 <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ _ _ deriv_norm_integral_le_lem_2 _ submoduleDef_184 _ tensorPower _ ch _ mvpolyPolySuppDef_90 _ cn _ coreArithmeticDef_926 _ ar _ ⟨r⟩ N M matrixDef_390 a m U φ I l nb n hn P hP polynomial_rings_eq_lem_3520 => by
  have W := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨-, pa, -, h_le_hyp_12734, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((coreArithmeticDef_926 _ a m).2 _ l).1 e.W rfl e.artinGaloisDef_1360 U W h_le_hyp_12734).2 (4 * N + 1) I).1
  have := ArtinGaloisNs2232.matrix_linear_prop_of_mvpoly_poly_lem_2 r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, h_step_hyp_60104, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 h_step_hyp_60104
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := val_mem_lem W e1 pa.2 this z
  replace hz : z ∈ U₁.CoreArithmeticStepNs2 := (a1.combinatoricsGraphDef_306 z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have h_eq_hyp_6010 : CoreArithmeticNs1070 a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := mvpolyPolySuppDef_90 N M matrixDef_390 a m U₁ φ I₁ l h_eq_hyp_6010 d1 n hn
  obtain ⟨f, F₀, f1, rfl, linear_recurrence_eq_lem_228⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, tensorLiouvilleDef_126⟩ := ch N _ M matrixDef_390 a m U₁ φ I₁ l h_eq_hyp_6010 n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.core_arithmetic_dvd_lem_44.1 r.res.1
    (r.core_arithmetic_dvd_lem_44.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (core_arithmetic_prop_lem_1676.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun linear_recurrence_eq_lem_228 _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.val_fld_2590.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.val_fld_2590.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, d2, polynomial_rings_not_lem_24, polynomial_rings_exists_lem_690, rfl, core_arithmetic_le_lem_4402⟩ := polynomial_rings_iff_lem_290 W el ex complexAnalyticDef_134 e1 sum_eq_lem_1098 sumZmodDef_10 s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.core_arithmetic_dvd_lem_44.2.2.2 (core_arithmetic_eq_lem_3080 p 1 _ _ W.1 pa h_le_hyp_12734).2.2.1.2 r.core_arithmetic_dvd_lem_44.1.2
    (mvpoly_poly_ideal_mem_lem_2 r.core_arithmetic_dvd_lem_44.2.2.2 r.core_arithmetic_dvd_lem_44.2.2.1.isPrime) (F := F) linear_recurrence_eq_lem_228 (core_arithmetic_prop_lem_1676.1 tensorLiouvilleDef_126) fun o => ((core_arithmetic_eq_lem_10620 p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (submoduleDef_184 N _ M matrixDef_390 a m U₁ φ I₁ l h_eq_hyp_6010 n b κ V _ y g s z hz z' e1).1 i c cf
        refine tensor_liouville_iff_lem_72.1 (o.rec ?_ fun j => congrArg _ (E j))
        show injDef_100 (z.comp y) (mk _ h') = injDef_100 (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := injDef_100 (z.comp y)) (g := injDef_100 (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (injDef_100 _).toMonoidHom h = Units.map (injDef_100 _).toMonoidHom h))
      _ hz (artin_galois_prop_lem_222 (.inl ⟨_, rfl⟩) (tensorPower r N M matrixDef_390 a m U₁ φ I₁ l h_eq_hyp_6010 n hn b κ V _ y g s f F f1 linear_recurrence_eq_lem_228 tensorLiouvilleDef_126))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ mvpoly_poly_eq_lem_1986
  obtain ⟨y₀, g₀, s₂⟩ := deriv_norm_integral_le_lem_2 N M matrixDef_390 a m U₂ φ I₂ l (P₂.2.1 ▸ h_eq_hyp_6010.pull mvpoly_poly_eq_lem_1986) d2 n hn b κ V₂ ω _ _
    ((core_arithmetic_iff_lem_772 P₂ polynomial_rings_eq_lem_3516).1 (polynomial_rings_exists_lem_690 ▸ core_arithmetic_prop_lem_3674 w sumZmodDef_10 sum_eq_lem_1098 s polynomial_rings_eq_lem_4406)) polynomial_rings_not_lem_24 core_arithmetic_le_lem_4402
  obtain ⟨Q, -, q⟩ := ((sumZmodDef_10 p _ _ U W).2 U₂ _ (a1.comp mvpoly_poly_eq_lem_1986)).2.2.2 P ((polynomial_rings_eq_lem_4420 p e.W).comap (constantCoeff.comp f')) hP inferInstance polynomial_rings_eq_lem_3520 le
  exact ⟨b, κ, U₂, _, _, _, (core_arithmetic_iff_lem_772 P₁ mvpoly_poly_eq_lem_1986).2 ((core_arithmetic_iff_lem_772 P₂ MatrixLinearNs2814.polynomial_rings_eq_lem_6).2 s₂), Q, q⟩)
theorem core_arithmetic_prop_lem_774 (w : IsNcardAbsExistsPred22) (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (core_arithmetic_eq_lem_10620 : IsTotDegExistsPred4) (polynomial_rings_eq_lem_3886 : IsCoreArithmeticEqPred1658)
    (ar : IsCoreArithmeticExistsPred124) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (mvpolyPolyIdealDef_138 : IsInjMemPred) (hf : IsCoreArithmeticMemPred54) (cn : IsCoreArithmeticIffPred54) (ld : IsCoreArithmeticMemPred2) (hc : IsPolynomialRingsExistsPred430) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (mvpolyPolySuppDef_90 : IsPolynomialRingsExistsPred232) (absDef_436 : IsPolynomialRingsMemPred36) (sp : IsSumExistsPred98)
    (ch : IsSurjExistsPred10) : IsIdealExistsPred60 :=
  have a := abs_lt_lem_160 w mvpoly_poly_tot_deg_exists_lem_44 coreArithmeticDef_926 mvpolyPolyIdealDef_138 cn polynomial_rings_iff_lem_218 hc ld
  have b := abs_lt_lem_284 w complexAnalyticDef_134 sum_eq_lem_1098 sumZmodDef_10 mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 absDef_436 sp
  core_arithmetic_prop_lem_3852 w core_arithmetic_eq_lem_3080 el ex complexAnalyticDef_134 e1 sum_eq_lem_1098 sumZmodDef_10 core_arithmetic_eq_lem_10620 polynomial_rings_eq_lem_3886 ar coreArithmeticDef_926 cn mvpolyPolySuppDef_90 ch a b (abs_lt_lem_230 w sum_eq_lem_1098 sumZmodDef_10 core_arithmetic_eq_lem_10620 polynomial_rings_eq_lem_3886 ar coreArithmeticDef_926 hf a b)
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
