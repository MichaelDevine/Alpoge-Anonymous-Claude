import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.ArtinGalois.CoreArithmeticNs3748SchemesCurvesNs32
import Proofs.CoreArithmetic.PSumEqDeriv

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring ArtinGaloisNs530 PolynomialRingsNs2190
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} (W : ArtinGaloisNs530 D C s K) {p : ℕ} (v : CoreArithmeticNs226 p) (j : Fin W.n) (𝓗 : Set (CoreArithmeticNs1920 D.n ℚ))

def CombinatoricsGraphNs820 (Ψ : W.F ≃+* W.F) (β β' : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ σ y y' u u', ArtinGaloisNs78 v.V σ ∧ C.SchemesCurvesNs244 σ y y' u ∧ C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 β y) (mvpoly_poly_eq_lem_4 β' y') u' ∧
  CoreArithmeticNs2200 u u' β β' ∧ W.ConvexMeasureNs1594 σ u Ψ
def schemesCurvesDef_258 : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), CombinatoricsGraphNs820 W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def matrix_linear_eq_zero_lem_310 : Subring (𝓗 → W.F) := schemesCurvesDef_258 W v 𝓗 ⊓ ⨅ β, (W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u w : ℕ → CoreArithmeticNs1920 D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : CoreArithmeticNs1920 D.n ℚ} {β β' : 𝓗} {γ : matrixLinearDef_768 D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem schemes_curves_iff_lem_84 : q ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗 ↔ q ∈ schemesCurvesDef_258 W v 𝓗 ∧ ∀ β, q β ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤) := and_congr_right' mem_iInf
theorem schemes_curves_iff_lem_244 : z ∈ artinGaloisDef_584 v ↔ ∀ σ, ArtinGaloisNs78 v.V σ → σ z = z := by simp [artinGaloisDef_584, mem_iInf]
variable (W v) in
def matrixLinearDef_2 : Subfield W.F := { IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, schemes_curves_iff_lem_244.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (schemes_curves_iff_lem_244.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem schemes_curves_mem_lem_424 (h : C.SchemesCurvesNs244 σ x x' w) (h' : C.SchemesCurvesNs244 σ y y' u) (c : MatrixLinearNs774 M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : MatrixLinearNs774 M' (w M') (u M') :=
  core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_17568 h m l) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 l c) (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 h' m l)))
theorem schemes_curves_mem_lem_40 {O} (m : a ∈ IsAbelianHeightsLePred24 W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (ideal_mem_lem_20 c).algHom (algebraMap AlgebraicNumbers W.F).toIntAlgHom
theorem schemes_curves_eq_zero_lem_126 (t : Stab v C e 𝓗) (h : CombinatoricsGraphNs820 W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem polynomial_rings_eq_lem_1074 {r : IsPolynomialRingsEqPred490 D.n ℚ} (h : D.artinGaloisDef_152 y *ᵥ (Rat.cast ∘ r) = 0) : MatrixLinearNs806.CoreArithmeticNs3214 D y r := Complex.ofReal_injective.comp_left (by
  have := MatrixLinearNs2048.P.sum_eq_lem_322 Complex.ofRealHom (ad D.L ℝ y) (matrix_linear_prop_of_prime_lem_26 r)
  rw [MatrixLinearNs2048.P.matrix_sum_eq_lem_132] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
include A
theorem abs_eq_lem_1142 (t : W.ConvexMeasureNs1594 σ u Ψ) (m : C.SchemesCurvesNs244 σ y y' u) (k : ConvexMeasureNs412 M) (h : W.CoreArithmeticNs3204 σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.polynomial_rings_prop_lem_952 b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := core_arithmetic_exists_lem_286 m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (schemes_curves_mem_lem_424 g m c o (dvd_mul_right _ _)) e).matrix_linear_eq_of_mvpoly_poly_lem_8 ((t.lv M' k' b).2 n _ _ _ _ g (schemes_curves_mem_lem_424 g m c o (dvd_mul_left _ _)) e')
theorem matrix_linear_prop_lem_2160 (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (k : ArtinGaloisNs3002 D D d α) (k' : ArtinGaloisNs3002 D D d α') (m : CombinatoricsGraphNs820 W v Ψ α α') (h : ∀ σ x x' w w' z, ArtinGaloisNs78 v.V σ → C.SchemesCurvesNs244 σ x x' w →
    C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α x) (mvpoly_poly_eq_lem_4 α' x') w' → CoreArithmeticNs2200 w w' α α' → W.PolynomialRingsNs1928 x a z → W.PolynomialRingsNs1928 x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine abs_eq_lem_1142 A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (complex_analytic_iff_lem_66.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (complex_analytic_iff_lem_66.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (polynomial_rings_eq_lem_5700 D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' val_le_lem_48 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (core_arithmetic_eq_lem_17568 m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (core_arithmetic_dvd_lem_168 (((polynomial_rings_eq_lem_5700 D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (artin_galois_prop_lem_720 artin_galois_eq_lem_6518 (matrix_eq_lem_450 b)))
  exact h σ x x' w w' z c n n' g'
theorem schemes_curves_mem_lem_66 (f : ConvexMeasureConeNs2 K σ) (t : W.ConvexMeasureNs1594 σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.ackermannBound a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.convex_measure_le_lem_3748 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (core_arithmetic_le_lem_10 k (t.fx _) _))⟩
theorem schemes_curves_exists_lem_102 (k : ArtinGaloisNs3002 D D d α) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ Ψ, CombinatoricsGraphNs820 W v Ψ α (matrixMatrixDef_106 γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := core_arithmetic_mem_lem_414 (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (complex_analytic_iff_lem_66.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (matrix_eq_lem_1324 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using artin_galois_eq_lem_6518⟩, t⟩, fun a => ?_⟩
  · rw [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192]; exact core_arithmetic_mem_lem_414 m (core_arithmetic_mem_lem_966 k n)
  obtain ⟨M, o, i⟩ := A.polynomial_rings_prop_lem_952 a
  refine abs_eq_lem_1142 A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.schemes_curves_mem_lem_206 (core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 f).1, core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (c M o.1)) b⟩) i h
theorem schemes_curves_exists_lem_52 (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.polynomial_rings_iff_lem_290 T t i i0
  have MatrixLinearNs996 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := core_arithmetic_le_lem_10 (fun a => (A.convex_measure_eventually_lem_58 m a).convex_measure_mem_lem_12) fun l => (A.schemes_curves_le_lem_308 m n l).convex_measure_mem_lem_12
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.schemes_curves_le_lem_312.ge.trans (A.schemes_curves_le_lem_126 complex_analytic_ne_zero_lem_18 i0
    (fun a => (A.convex_measure_eventually_lem_58 m a).convex_measure_mem_lem_12) (A.core_arithmetic_eq_lem_90 (schemes_curves_eq_lem_3454 m N) MatrixLinearNs996).convex_measure_mem_lem_12 (fun l => (A.schemes_curves_le_lem_308 m n l).convex_measure_mem_lem_12) (A.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_6814 m _) o).convex_measure_mem_lem_12))
  have g : W.PolynomialRingsNs1928 x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.PolynomialRingsNs1928 x) (witt_subspace_eq_lem_1190 m) fun l _ _ h => (A.schemes_curves_le_lem_308 m n l).mul h
  have := (e ▸ ((schemes_curves_eq_lem_3454 m N).pow a).mul (g.pow k)).matrix_linear_eq_of_mvpoly_poly_lem_8 (sum_eq_lem_2100 m _ fun j _ => eval₂_mul W.κ _ ▸ (matrix_linear_eq_lem_6814 m ⟨_, f (b j)⟩).mul (matrix_linear_eq_lem_6814 m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ MatrixLinearNs996) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem schemes_curves_exists_lem_188 (k : ArtinGaloisNs3002 D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (mvpoly_poly_eq_lem_4 α y)) : ∃ z ≠ 0, W.PolynomialRingsNs1928 y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.schemes_curves_eq_lem_188 k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.complex_analytic_ne_zero_lem_72 m l
  have g := matrix_linear_eq_lem_6814 (core_arithmetic_mem_lem_966 k m) ⟨_, l' (A.schemes_curves_mem_lem_284 j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.complex_analytic_ne_zero_lem_72 g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.matrix_linear_ne_zero_of_matrix_lem_2 (A.gen j').2.1 (l' (A.convex_measure_le_lem_3748.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem IsZmodEqPred32 (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.measurableDef_2 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem schemes_curves_mem_lem_312 (β : 𝓗) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : matrixMatrixDef_106 γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := schemes_curves_exists_lem_102 (v := v) A (t _ β.2).1 m; schemes_curves_eq_zero_lem_126 t h
theorem schemes_curves_eq_lem_2276 (h : q ∈ schemesCurvesDef_258 W v 𝓗) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : β'.1 = matrixMatrixDef_106 γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := schemes_curves_exists_lem_102 (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev ConvexMeasureGenNs : Set (schemesCurvesDef_258 W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (schemesCurvesDef_258 W v 𝓗).subtype
theorem card_abs_sum_mem_lem_4 (abs_eq_lem_1206 : IsSchemesCurvesExistsPred14) : (ConvexMeasureGenNs W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (abs_eq_lem_1206 D).2.2.1 (p ^ e) 3 val_le_lem_48
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (schemesCurvesDef_258 W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : matrixMatrixDef_106 γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← core_arithmetic_eq_lem_18252, inv_mul_cancel, Units.val_one, matrix_eq_lem_350, one_mul]
  exact ⟨⟨α, this ▸ schemes_curves_mem_lem_312 A t β (inv_mem k)⟩, m, RingHom.ext fun q => (schemes_curves_eq_lem_2276 A t q.2 k u).symm⟩
theorem matrix_linear_mem_of_mvpoly_poly_lem_212 (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗 := schemes_curves_iff_lem_84.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => schemes_curves_le_lem_360 A.schemes_curves_le_lem_56 (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.PolynomialRingsNs172 N v)
include V
theorem schemes_curves_eq_lem_2278 (h : ArtinGaloisNs78 v.V σ) : ConvexMeasureConeNs2 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (witt_subspace_eq_zero_lem_8 (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := polynomial_rings_mem_of_prime_lem V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem schemes_curves_mem_lem_338 (m : a ∈ W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) : (fun _ => a) ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗 := schemes_curves_iff_lem_84.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (schemes_curves_mem_lem_66 A (schemes_curves_eq_lem_2278 A V c) h) (abelian_heights_le_lem_778 fun z k => h.cs z z (schemes_curves_iff_lem_244.1 k σ c).symm) m,
  fun _ => schemes_curves_le_lem_326 (sup_le_sup_left (schemes_curves_le_lem_304 le_top) _ m)⟩
theorem schemes_curves_mem_lem_182 (reg : LinIndepAbsStruct) (b) (m : q ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗) : (fun β => W.d j b (q β)) ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗 := by
  refine schemes_curves_iff_lem_84.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((schemes_curves_iff_lem_84.1 m).2 β)⟩
  have k : PolynomialRingsNs448 Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := schemes_curves_mem_lem_66 (j := j) A (schemes_curves_eq_lem_2278 A V c) g
  have l : W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤ ≤ tensorKronecker k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (IsZmodEqPred32 A b u)])) fun a u => artin_galois_eq_zero_lem_674 k (schemes_curves_mem_lem_40 u)
  exact (sub_eq_zero.1 (k.mvpoly_poly_exists_of_ideal_prime_lem (A := ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((schemes_curves_iff_lem_84.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem finrank_exists_of_card_abs_lem (reg : LinIndepAbsStruct) (m : a ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤)) (h : ∀ σ y y' u Ψ, ArtinGaloisNs78 v.V σ → C.SchemesCurvesNs244 σ y y' u → W.ConvexMeasureNs1594 σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v) := by
  have core_arithmetic_le_lem_1308 : a ∈ W.ConvexMeasureSitesNs 3 := schemes_curves_iff_lem_6.2 fun γ k => (A.ext fun y z e => (A.schemes_curves_iff_lem_96 k e.1).2 (by
    have g := core_arithmetic_mem_lem_414 (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.polynomial_rings_prop_lem_952 a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g artin_galois_eq_lem_6518 e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 complex_analytic_ne_zero_lem_18
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨core_arithmetic_le_lem_1308, schemes_curves_le_lem_360 (sup_le_sup_right le_sup_left _) m⟩
  refine card_le_lem_14 (G := ArtinGaloisNs78 v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => schemes_curves_iff_lem_244.2) (schemes_curves_ne_zero_lem_34 (le_sup_left (a := W.S j) (A.schemes_curves_mem_lem_284 j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.convex_measure_le_lem_3748.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.norm_integral_eq_of_measurable_lem _).trans A.schemes_curves_le_lem_56) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := schemes_curves_eq_lem_2278 A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, schemes_curves_mem_lem_66 A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem schemes_curves_mem_lem_78 (j') : (fun β => W.h (W.i j) j' β.1) ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => schemes_curves_mem_lem_338 A V (le_sup_left (a := W.S j) (A.schemes_curves_mem_lem_20 _)))
    (matrix_linear_mem_of_mvpoly_poly_lem_212 A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (abs_eq_lem_1206 : IsSchemesCurvesExistsPred14) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218) (reg : LinIndepAbsStruct) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34)
include abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220
theorem schemes_curves_mem_lem_130 (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ artinGaloisDef_260 (schemes_curves_mem_lem_78 (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    artinGaloisDef_260 (schemes_curves_mem_lem_78 (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ artinGaloisDef_260 (schemes_curves_mem_lem_78 (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := schemes_curves_iff_lem_84.1 (schemes_curves_mem_lem_78 (j := j) A t V j')
  have k : ∀ q ∈ schemesCurvesDef_258 W v 𝓗, (∀ β, q β ∈ W.ConvexMeasureSitesNs (3 * (p ^ e) ^ 2) ⊓ W.artinGaloisDef_822 (W.S j ⊔ W.pS β.1 (W.S j') ⊔ IsAbelianHeightsLePred24 W.F ⊤)) →
      q ∈ artinGaloisDef_260 (schemes_curves_mem_lem_78 (j := j) A t V j') := fun q m i => by
    have := (card_abs_sum_mem_lem_4 A t abs_eq_lem_1206).to_subtype
    obtain ⟨n, o⟩ := artin_galois_mem_lem_1276 (L := W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤)) (h := fun b : ConvexMeasureGenNs W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans schemes_curves_le_lem_326) (inf_le_right.trans (schemes_curves_le_lem_360 A.schemes_curves_le_lem_56)) o⟩)
    exact ⟨n, schemes_curves_iff_lem_84.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ schemesCurvesDef_258 W v 𝓗 := fun a b Ψ β β' m => matrix_linear_prop_lem_2160 A polynomial_rings_eq_lem_5700 (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (schemes_curves_eq_lem_220 _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (schemes_curves_eq_lem_2278 A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => matrix_linear_prop_lem_2160 A polynomial_rings_eq_lem_5700 (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((sum_iff_lem_76 Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (schemes_curves_eq_lem_2278 A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (schemes_curves_mem_lem_66 A (schemes_curves_eq_lem_2278 A V c) o a m ▸
    (o.lv 3 val_le_lem_48 a).2 (A.schemes_curves_le_lem_446 dvd_rfl m) _ _ _ _ n' artin_galois_eq_lem_6518 ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem core_arithmetic_exists_lem_1248 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗, ∀ z, W.PolynomialRingsNs1928 y (q β) z → W.PolynomialRingsNs1928 y (q β') z)
    (e : mvpoly_poly_eq_lem_4 (D' := D) β.1 y = mvpoly_poly_eq_lem_4 β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := schemes_curves_exists_lem_52 A (core_arithmetic_mem_lem_966 k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := schemes_curves_exists_lem_188 A k m l l'
  have u := (schemes_curves_mem_lem_130 (j := j) A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n polynomial_rings_lt_lem_158)
    ((h _ o _ ((abelianHeightsDef_260.pow n).mul (c1 a b))).matrix_linear_eq_of_mvpoly_poly_lem_8 (((h _ (schemes_curves_mem_lem_78 A t V j') _ abelianHeightsDef_260).pow n).mul (matrix_linear_eq_lem_12938 a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    schemes_curves_ne_zero_lem_34 abelianHeightsDef_260.convex_measure_mem_lem_12 (A.schemes_curves_ne_zero_lem_90 k (A.prod_ne_zero_lem_6 j)) le_rfl (A.core_arithmetic_eq_lem_90 abelianHeightsDef_260 polynomial_rings_lt_lem_158).convex_measure_mem_lem_12 ⟨n, A.val_le_lem_98 m l ((schemes_curves_iff_lem_84.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| PolynomialRingsNs1928.matrix_linear_eq_of_mvpoly_poly_lem_8
    (sum_eq_lem_2100 m Finset.univ fun r _ => (matrix_linear_eq_lem_6814 m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [witt_subspace_eq_lem_1190 m, polynomial_rings_iff_lem_318 m])
  have E : W.E j y * coeff_deg_sum_mem_lem (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← matrix_eq_lem_2252, ← mul_assoc, core_arithmetic_eq_lem_13728 k,
      one_mul, c2, e, combinatoricsGraphDef_634]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (artin_galois_eq_of_prime_lem_122 m l)
  have := (abs_eq_lem_1206 D).2.2.2 _ _ (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 k) k') (fun r x n => polynomial_rings_eq_lem_1074 (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← core_arithmetic_eq_lem_13728 k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from MatrixLinearNs2048.P.sum_eq_lem_322 (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.PolynomialRingsNs1928 y r r := fun r => by simpa using A.polynomial_rings_iff_lem_382 m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).matrix_linear_eq_of_mvpoly_poly_lem_8 (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (schemes_curves_iff_lem_84.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : IsPolynomialRingsEqPred490 D.n ℚ => (x i : W.F)) (((polynomial_rings_eq_lem_5700 D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => schemes_curves_le_lem_326 (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, core_arithmetic_eq_lem_21856 k, one_mulVec]
theorem sum_exists_lem_6 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ matrix_linear_eq_zero_lem_310 W v j 𝓗, ∀ z, W.PolynomialRingsNs1928 y (q β) z → W.PolynomialRingsNs1928 y (q β') z) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β'.1 = matrixMatrixDef_106 γ.1 * β.1 := by
  have n := A.complex_analytic_ne_zero_lem_72 m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (core_arithmetic_mem_lem_966 (t _ β.2).1 m) _ (core_arithmetic_mem_lem_966 (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (matrix_linear_mem_of_mvpoly_poly_lem_212 A t i) _ ((k β i).2 n).1).matrix_linear_eq_of_mvpoly_poly_lem_8 ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, core_arithmetic_exists_lem_1248 (β := ⟨_, schemes_curves_mem_lem_312 A t β g⟩) A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 m l (fun q o z => 
    (schemes_curves_eq_lem_2276 (β' := ⟨_, schemes_curves_mem_lem_312 A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512])⟩
omit A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 in
structure IdealIdealStruct (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  measurableDef_2 : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ artinGaloisDef_260 m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ artinGaloisDef_260 m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ artinGaloisDef_260 m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.ArtinGaloisNs1088 y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.PolynomialRingsNs1928 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β'.1 = matrixMatrixDef_106 γ.1 * β
theorem artin_galois_eq_lem_1714 (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (mvpoly_poly_eq_lem_2624 : PolyNatDegStruct) (pt : ArtinGaloisNs26) : ∃ Q μ G, IdealIdealStruct (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (card_abs_sum_mem_lem_4 A t abs_eq_lem_1206).fintype
  let μ : ↥(W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v)) →+* matrix_linear_eq_zero_lem_310 W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => schemes_curves_mem_lem_338 A V a.2
  let pr : ConvexMeasureGenNs W v 𝓗 → matrix_linear_eq_zero_lem_310 W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have matrix_linear_eq_of_matrix_lem_1332 : ∀ b q, pr b q ∈ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (schemes_curves_iff_lem_84.1 q.2).2 β
  have c : ∀ q n, (computable_eq_lem_48 (pr · q)).coeff n ∈ W.S j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v) := fun q n => finrank_exists_of_card_abs_lem A V reg (artin_galois_mem_lem_308 (matrix_linear_eq_of_matrix_lem_1332 · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : ConvexMeasureGenNs W v 𝓗, Ψ.toRingHom.comp b.1 ∈ ConvexMeasureGenNs W v 𝓗 from coeff_eq_of_inj_lem_2 (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := core_arithmetic_exists_lem_286 b three_pos dvd_rfl (core_arithmetic_mem_lem_966 (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (polynomial_rings_eq_lem_5700 D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : CombinatoricsGraphNs820 W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', schemes_curves_eq_zero_lem_126 t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.measurableDef_2 j).2.2.2.1, ((A.measurableDef_2 j).2.1.dt a b).1]; split_ifs <;> rfl
  have IsHasSumEqPred : ∀ b, ∀ a ∈ matrixLinearDef_2 W v, W.d j b a = 0 := fun b a m => artin_galois_eq_zero_lem_674 (artin_galois_eq_lem_7452 _) (schemes_curves_mem_lem_40 m)
  have e0 := artin_galois_le_lem_3414 schemes_curves_exists_lem_148 (matrixLinearDef_2 W v) (A.measurableDef_2 j).1 dt IsHasSumEqPred
  have measurableDef_2 := mvpoly_poly_eq_lem_2624 _ _ _ _ μ pr _ _ _ _ (matrixLinearDef_2 W v) _ e0 dt IsHasSumEqPred e i (fun b q => ⟨⟨_, schemes_curves_mem_lem_182 A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (witt_subspace_eq_of_mvpoly_poly_lem e i c q).imp fun _ h => h.1
  have IsMvpolyPolyCoeffNeZeroPred : ∀ y (z : matrix_linear_eq_zero_lem_310 W v j 𝓗 →+* ℂ), W.ArtinGaloisNs1088 y (z.comp μ) → ∃ β, ∀ q, W.PolynomialRingsNs1928 y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := matrix_linear_exists_of_poly_lem e i c h.le (fun b q => A.val_le_lem_98 h.convex_measure_mem_lem_12 (le_sup_left.trans h.le) (matrix_linear_eq_of_matrix_lem_1332 b q)) (W.ev y) z (h.matrix_linear_eq_of_mvpoly_poly_lem_8 (artin_galois_eq_of_prime_lem_122 h.convex_measure_mem_lem_12 _))
    exact ⟨β, fun q => ⟨h.convex_measure_mem_lem_12, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, matrix_linear_mem_of_mvpoly_poly_lem_212 A t l⟩, fun _ _ => rfl, measurableDef_2, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => schemes_curves_mem_lem_182 A V reg b,
    fun j' => ⟨_, schemes_curves_mem_lem_130 A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := deriv_val_exists_of_mvpoly_poly_lem i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.val_le_lem_98 m l ((schemes_curves_iff_lem_84.1 q.2).2 β), fun z h => let ⟨β, k⟩ := IsMvpolyPolyCoeffNeZeroPred y z h; ⟨β, fun β' => ⟨fun k' =>
      sum_exists_lem_6 A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 m l fun q o w f => (k ⟨q, o⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (schemes_curves_eq_lem_2276 A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have h_eq_hyp_4270 : ∀ y ∈ D.X, IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v) ≤ W.L y := fun y m => abelian_heights_le_lem_778 fun c _ => (A.polynomial_rings_iff_lem_382 m c).convex_measure_mem_lem_12
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := matrixLinearDef_2 W v) (f := μ.comp (inclusion le_sup_right)) (measurableDef_2.2.finiteType.comp (by
    have := (MvpolyPolyStruct366 e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (matrixLinearDef_2 W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (h_eq_hyp_4270 x m))) n
  have a' : ∀ y ∈ D.X, W.ArtinGaloisNs1088 y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.polynomial_rings_iff_lem_382 m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.polynomial_rings_iff_lem_382 o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.ackermannBound r
    subst f
    exact (a' x m ⟨_, c, schemes_curves_iff_lem_244.2 fun σ h => schemes_curves_eq_lem_2278 A V h c.1 (g ▸ (r : K).2), g'.symm⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 m r)
  obtain ⟨β, k⟩ := IsMvpolyPolyCoeffNeZeroPred y z (o.abs_eq_lem_14 (a' y o.convex_measure_mem_lem_12))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (core_arithmetic_mem_lem_966 (t _ β.2).1 o.convex_measure_mem_lem_12) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.convex_measure_mem_lem_12
  have n := A.complex_analytic_ne_zero_lem_72 o.convex_measure_mem_lem_12 o.le
  exact (div_eq_zero_iff.1 (((g n).1.matrix_linear_eq_of_mvpoly_poly_lem_8 (k ⟨_, matrix_linear_mem_of_mvpoly_poly_lem_212 A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem MatrixLinearSizeNs (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (mvpoly_poly_eq_lem_2624 : PolyNatDegStruct) (pt : ArtinGaloisNs26) : IsMeasurableAbsEqZeroPred2 := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := artin_galois_eq_lem_1714 (j := j) A t V abs_eq_lem_1206 polynomial_rings_eq_lem_5700 reg schemes_curves_eq_lem_220 schemes_curves_exists_lem_148 mvpoly_poly_eq_lem_2624 pt
  refine ⟨Q, μ, G, h.mu, h.measurableDef_2.1, h.measurableDef_2.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := artin_galois_mem_lem_1276 (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs3748
