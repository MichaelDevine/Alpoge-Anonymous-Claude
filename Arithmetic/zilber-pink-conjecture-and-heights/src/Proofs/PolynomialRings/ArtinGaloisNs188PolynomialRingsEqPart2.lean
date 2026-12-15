import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.WittSubspace.KAbs16

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.ArtinGaloisNs188
open PureShimura PureShimuraBounds.K MvPolynomial PureShimura.CombinatoricsGraphNs1064.P PureShimura.PolynomialRingsNs1568.K Function
open TensorLiouvilleNs194 (ArtinGaloisNs2926)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem polynomial_rings_eq_lem_1758 (h : ConvexMeasureNs736 Φ j x u) {s : ℂ} (s0 : s ≠ 0) : ConvexMeasureNs736 Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem inj_ne_zero_lem_30 (h : ConvexMeasureNs736 Φ j x u) : CoreArithmeticInjNs2 Φ x u := by simpa using h 1 one_ne_zero
theorem inj_eq_lem_546 (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def CoreArithmeticNs3006 (p : (CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := CoreArithmeticInjNs2 (combinatorics_graph_eq_lem_5482 p.1) p.2.1 p.2.2
def PolynomialRingsNs96 (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → CoreArithmeticNs3006 (c, s • x, s ^ j • u)
def sumDef_212 (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ) × (CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : CoreArithmeticNs2062 (κ ⊕ Option (μ ⊕ μ)) d → ℂ, PolynomialRingsNs96 Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, CoreArithmeticNs3006 (c, x, w) →
    CoreArithmeticNs3006 (p.1, x, fun q a => w q (.inl a)) ∧ CoreArithmeticNs3006 (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [ArtinGaloisNs1484 artinGaloisDef_1422 s] [CoreArithmeticNs1070 s (Fintype.card κ) 2] [CoreArithmeticNs1070 s d 2] [CoreArithmeticNs1070 s N 2]
theorem sum_prod_eq_of_card_lem [CoreArithmeticNs1070 s (Fintype.card μ) 3] : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 40) (CoreArithmeticNs3006 (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 40) fun p : (CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (combinatorics_graph_eq_lem_5482 p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := polynomial_rings_mem_lem_620 s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (combinatorics_graph_eq_lem_5482 p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 0) Y) [CoreArithmeticNs1070 s j 2]
include h
theorem polynomial_rings_eq_of_card_lem_2 [CoreArithmeticNs1070 s (Fintype.card μ) 3] : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 50) (PolynomialRingsNs96 (μ := μ) (d := d) Y j N) := by
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) h).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) (sum_prod_eq_of_card_lem (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold PolynomialRingsNs96
  exact polynomial_rings_mem_lem_620 s 50
theorem polynomial_rings_eq_of_card_lem_6 [n : CoreArithmeticNs1070 s (Fintype.card μ) 2] : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 60) (sumDef_212 (μ := μ) (d := d) Y j N) := by
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) h).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) (polynomial_rings_eq_of_card_lem_2 (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) (sum_prod_eq_of_card_lem (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : CoreArithmeticNs1070 s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) (sum_prod_eq_of_card_lem (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold sumDef_212
  exact polynomial_rings_mem_lem_620 s 60
end
variable {D : PolynomialRingsNs280} {M k N b : ℕ} {μ : Type} {u : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → μ → ℂ} {γ : matrixLinearDef_768 D.n} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred)
include cn
theorem core_arithmetic_iff_lem_104 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (i : Injective (u D.y₀)) {q a : Fin N} (h : CombinatoricsGraphNs820 D k u γ q a) (q' : Fin N) : CombinatoricsGraphNs820 D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 g) mvpoly_poly_coeff_le_lem_62).1) ((h _ mvpoly_poly_coeff_le_lem_62).symm.trans (e _ mvpoly_poly_coeff_le_lem_62))), fun e => e ▸ h⟩
theorem polynomial_rings_prop_lem_544 (ge : IsAbsExistsPred132 D M b) (h : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs1282 b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, CombinatoricsGraphNs820 D k u γ q (e q)) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, CombinatoricsGraphNs820 D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, CombinatoricsGraphNs820 D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [core_arithmetic_eq_lem_248, show CombinatoricsGraphNs1064.IsAbsPropPred2 D 1 = 1 from L.matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [core_arithmetic_eq_lem_24950, p q _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 a') m), p' _ y m, smul_smul, ← mul_pow, matrix_eq_lem_372, (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem ExpStruct28 (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (abs_lt_lem_418 : ContainsSpecialLinear b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, PolynomialRingsNs96 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ sumDef_212 Y j N (a i, a l)) {a : CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : PolynomialRingsNs96 Y j N a) :
    ∃ a', PolynomialRingsNs96 Y j N a' ∧ PolynomialRingsNs8 (A 20 b) (combinatorics_graph_eq_lem_5482 a') ∧ (sumDef_212 Y j N (a, a') ∨ sumDef_212 Y j N (a', a)) := by
  have e0 : (witt_subspace_le_lem_560 abs_lt_lem_418).convex_measure_le_lem_54 0 = b := rfl
  have nn : ∀ a i, a ≤ b → CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) a i := fun a i h => ⟨(h.trans e0.ge).trans (witt_subspace_le_lem_560 abs_lt_lem_418).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨absDef _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) c 9 := ⟨t1.trans (absDef _ _ _)⟩
  have l1 : Fintype.card (CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have sqrtNormIntegralDef : N.factorial ^ c ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have core_arithmetic_le_lem_1308 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have d0 : IsArtinGaloisEqPred1512 ((witt_subspace_le_lem_560 abs_lt_lem_418).convex_measure_le_lem_54 0) Y := P.matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 e0.ge
  have d2 := P.matrix_linear_eq_lem_5486 (polynomial_rings_eq_of_card_lem_6 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (witt_subspace_le_lem_560 abs_lt_lem_418) d0) (polynomial_rings_le_lem_248 abs_lt_lem_418 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.matrix_linear_eq_lem_5486 (polynomial_rings_eq_of_card_lem_2 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (witt_subspace_le_lem_560 abs_lt_lem_418) d0) (polynomial_rings_le_lem_248 abs_lt_lem_418 50)
  obtain ⟨a', p, q, e⟩ := mvpoly_poly_log_height_le_lem_8 _ (A 1 b) _ (PolynomialRingsNs96 Y j N) (sumDef_212 Y j N) (abs_lt_lem_418.trans (P.matrix_linear_le_lem_576 1 b)) l1 sqrtNormIntegralDef d1 d2 h a g
  exact ⟨a', p, polynomial_rings_mem_of_card_lem_2 (fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (q (i, ())) ((PolynomialRingsNs1402.mono_eq_lem_66 9 1 b).trans_le (PolynomialRingsNs1402.core_arithmetic_le_lem_4240 (by omega) b))) (core_arithmetic_le_lem_1308.trans (PolynomialRingsNs1402.core_arithmetic_le_lem_4240 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k)
theorem core_arithmetic_le_lem_1694 {y} (hy : y ∈ D.X) : θ y ∈ ArtinGaloisNs2926 D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem absDef_20 (sym : IsMvpolyPolyAbsExistsPred12) {v : _ → Fin N → ν → ℂ} (s : PolynomialRingsNs1658 D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : CoreArithmeticNs2062 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, PolynomialRingsNs96 (· ∈ ArtinGaloisNs2926 D.X θ) j N c ∧ ∀ y ∈ D.X, ConvexMeasureNs736 (combinatorics_graph_eq_lem_5482 c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : CoreArithmeticNs2062 _ (N * (j + 1)) → ℂ, combinatorics_graph_eq_lem_5482 c = Φ := ⟨_, mvpoly_poly_coeff_mem_lem_2 d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => inj_eq_lem_546 (i y hy) (pow_ne_zero j t0) e, fun s s0 => polynomial_rings_eq_lem_1758 (h y hy) t0 s s0⟩
variable (diff_on_diff_exists_of_poly_lem : IsPolyExistsPred36) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include diff_on_diff_exists_of_poly_lem n0
theorem matrix_linear_eq_lem_4104 {c : CoreArithmeticNs2062 (Fin r ⊕ Option ν) d → ℂ} (h : PolynomialRingsNs96 (· ∈ ArtinGaloisNs2926 D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, PolynomialRingsNs1658 D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ ArtinGaloisNs2824 (combinatorics_graph_eq_lem_5482 c) D v θ j :=
  diff_on_diff_exists_of_poly_lem D M k _ _ θ j N (combinatorics_graph_eq_lem_5482 c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (core_arithmetic_le_lem_1694 hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, CoreArithmeticInjNs2 Φ x u → Injective u →
  ∀ u', CoreArithmeticInjNs2 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem sum_le_of_card_lem_18 (sym : IsMvpolyPolyAbsExistsPred12) (ge : IsAbsExistsPred132 D M b) {T : Finset (matrixLinearDef_768 D.n)} (t2 : ∀ g, g ∈ T ↔ MatrixLinearNs1282 b g)
    (a : Fin (N.factorial ^ T.card + 1) → CoreArithmeticNs2062 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, PolynomialRingsNs96 (· ∈ ArtinGaloisNs2926 D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ sumDef_212 (· ∈ ArtinGaloisNs2926 D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => matrix_linear_eq_lem_4104 W diff_on_diff_exists_of_poly_lem n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have IsIdealIffPred14 : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := absDef_20 W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    polynomial_rings_prop_lem_544 cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ IsIdealIffPred14
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (inj_eq_lem_546 (IsIdealIffPred14 y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (inj_eq_lem_546 (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (inj_eq_lem_546 (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) {u : _ → Fin N → Fin m → ℂ} {Γ o} (IsNormLePred22 : ConvexMeasureNs1758 D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, ConvexMeasureNs736 Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ CoreArithmeticInjNs2 Φ (θ y) v) (g g' : Fin m → ν) {c : CoreArithmeticNs2062 (Fin r ⊕ Option ν) d → ℂ}
    (gc' : PolynomialRingsNs96 (· ∈ ArtinGaloisNs2926 D.X θ) j N c) (h : ∀ x ∈ ArtinGaloisNs2926 D.X θ, ∀ w : Fin N → ν → ℂ, CoreArithmeticInjNs2 (combinatorics_graph_eq_lem_5482 c) x w →
      CoreArithmeticInjNs2 Φ₀ x (fun q => w q ∘ g) ∧ CoreArithmeticInjNs2 Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', ConvexMeasureNs1758 D M (k * j) u' Γ o' ∧ ArtinGaloisNs2824 Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := IsNormLePred22
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, ch⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, -, complexAnalyticDef_128, C, complexAnalyticDef_66⟩ := matrix_linear_eq_lem_4104 W diff_on_diff_exists_of_poly_lem n0 gc'
  obtain ⟨y₀, m₀, polynomial_rings_eq_of_inj_prod_lem⟩ := ch.polynomial_rings_eq_of_inj_prod_lem (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (submoduleMatrixDef D).sub_mem (abelianHeightsDef_260 _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (inj_ne_zero_lem_30 (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (core_arithmetic_le_lem_1694 m₀) _ (inj_ne_zero_lem_30 (complexAnalyticDef_128 y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (polynomial_rings_eq_of_inj_prod_lem (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (core_arithmetic_le_lem_1694 hy) _ (inj_ne_zero_lem_30 (complexAnalyticDef_128 y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, CombinatoricsGraphNs820 D (k * j) w γ q q' → CombinatoricsGraphNs820 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ q q', CombinatoricsGraphNs820 D (k * j) u γ (f q) (f q') ↔ CombinatoricsGraphNs820 D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := complexAnalyticDef_38 γ a
    have t : CombinatoricsGraphNs820 D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 a) hy), p q y hy]; rfl
    exact (core_arithmetic_iff_lem_104 cn a (inj _ mvpoly_poly_coeff_le_lem_62) t _).trans (f.injective.eq_iff.trans (core_arithmetic_iff_lem_104 cn a (i' _ mvpoly_poly_coeff_le_lem_62) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => abelianHeightsDef_260 q _, fun γ a => (complexAnalyticDef_38 γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (complexAnalyticDef_128 y hy t t0)).2, C, fun y hy => le_trans ?_ (complexAnalyticDef_66 y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] combinatorics_graph_eq_lem_5482 A
theorem core_arithmetic_le_lem_2380 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) {u : _ → Fin N → Fin m → ℂ} {Γ o} (IsNormLePred22 : ConvexMeasureNs1758 D M (k * j) u Γ o) {c₀ c : CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, ConvexMeasureNs736 (combinatorics_graph_eq_lem_5482 c₀) j (θ y) (u y)) (gc : PolynomialRingsNs96 (· ∈ ArtinGaloisNs2926 D.X θ) j N c)
    (e : sumDef_212 (· ∈ ArtinGaloisNs2926 D.X θ) j N (c₀, c) ∨ sumDef_212 (· ∈ ArtinGaloisNs2926 D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', ConvexMeasureNs1758 D M (k * j) u' Γ o' ∧ ArtinGaloisNs2824 (combinatorics_graph_eq_lem_5482 c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ CoreArithmeticInjNs2 (combinatorics_graph_eq_lem_5482 c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (core_arithmetic_le_lem_1694 hy)
    exact ⟨v, fun _ _ => a _ _, inj_ne_zero_lem_30 (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W diff_on_diff_exists_of_poly_lem n0 @pm matrix_linear_le_of_matrix_lem_2 IsNormLePred22 p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W diff_on_diff_exists_of_poly_lem n0 @pm matrix_linear_le_of_matrix_lem_2 IsNormLePred22 p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem mvpoly_poly_exists_lem_120 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (sym : IsMvpolyPolyAbsExistsPred12) (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) {u : _ → Fin N → Fin m → ℂ} {Γ o} (abs_lt_lem_418 : ContainsSpecialLinear b) (l : D.n + r + j + N + m ≤ b)
    (ge : IsAbsExistsPred132 D M b) (supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ)) (IsNormLePred22 : ConvexMeasureNs1758 D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', PolynomialRingsNs8 (A 20 b) Φ ∧ ConvexMeasureNs1758 D M (k * j) u' Γ o' ∧ ArtinGaloisNs2824 Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := absDef_20 W sym IsNormLePred22.1 IsNormLePred22.2.1
  obtain ⟨T, t1, t2⟩ := PolynomialRingsNs1194.inj_card_iff_lem D.n b
  have logSuppCoeffDef := sum_le_of_card_lem_18 (j := j) (ν := Fin m) cn W diff_on_diff_exists_of_poly_lem n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := ExpStruct28 (Y := (· ∈ ArtinGaloisNs2926 D.X θ)) mvpoly_poly_log_height_le_lem_8 abs_lt_lem_418 l t1 supp_coeff_eq_lem_16 logSuppCoeffDef g₀
  obtain ⟨u', o', h⟩ := core_arithmetic_le_lem_2380 cn W diff_on_diff_exists_of_poly_lem n0 @pm matrix_linear_le_of_matrix_lem_2 IsNormLePred22 p₀ gc e
  exact ⟨combinatorics_graph_eq_lem_5482 c, u', o', al, h⟩
omit W n0 pm
theorem mvpoly_poly_matrix_eq_lem_12 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (sym : IsMvpolyPolyAbsExistsPred12) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) : IsPolynomialRingsEventuallyPred22 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact mvpoly_poly_exists_lem_120 cn W diff_on_diff_exists_of_poly_lem B.model.ne (fun h i => ((deriv_sum_eq_of_coeff_lem _ _ _ _ _ _ h).2.1 i).2) matrix_linear_le_of_matrix_lem_2 sym mvpoly_poly_log_height_le_lem_8

end PureShimuraBounds.PolynomialRingsNs2102.ArtinGaloisNs188
