import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
namespace MatrixLinearNs1284
abbrev CoreArithmeticNs146 (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → CombinatoricsGraphNs8 N ℂ) (q : CoreArithmeticNs146 N p a → CombinatoricsGraphNs8 N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def fourCycleEndpoints (u u' : CoreArithmeticNs146 N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def WittSubspaceNs1172 : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : CoreArithmeticNs146 N p a × CoreArithmeticNs146 N p a, fourCycleEndpoints e q x w v.1 v.2 = fourCycleEndpoints e q x w v.2 v.1
def SchemesCurvesNs650 : Prop := ArtinGaloisNs1088 G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, WittSubspaceNs1172 e G q x w
def CoreArithmeticNs626 (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, SchemesCurvesNs650 e G q x
end
theorem abelianHeightsDef_12 {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → CombinatoricsGraphNs8 N ℂ) : IsMatrixDetDerivExistsPred2 n a b e G ↔
    ∃ q : CoreArithmeticNs146 N (n + 1) a → CombinatoricsGraphNs8 N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ CoreArithmeticNs626 e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure PolynomialRingsNs2228 (Γ : CoreArithmeticNs2664) {J : Γ.α → Type} [∀ z, InjTypeclass (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → CombinatoricsGraphNs8 (N z) ℂ) (q : ∀ z, CoreArithmeticNs146 (N z) (p z) (a z) → CombinatoricsGraphNs8 (N z) ℂ) : Prop where
  t : SchemesCurvesNs588 Γ J
  N : PolynomialRingsNs1072 Γ N
  p : PolynomialRingsNs1072 Γ p
  a : PolynomialRingsNs1072 Γ a
  e : PolynomialRingsNs1072 Γ e
  G : CombinatoricsGraphNs812 Γ G
  q : CombinatoricsGraphNs812 Γ q
variable (K : ArtinGaloisNs206) (M : IsFinrankLePred56) {Γ Δ : CoreArithmeticNs2664} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, InjTypeclass (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → CombinatoricsGraphNs8 (N z) ℂ}
  {q : ∀ z, CoreArithmeticNs146 (N z) (p z) (a z) → CombinatoricsGraphNs8 (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem witt_subspace_eq_lem_2512 (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ G) {j : ∀ b, J (σ b)} (hj : PolynomialRingsNs280 Δ j) : CoreArithmeticNs1462 Δ fun b => G (σ b) (j b) := (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem polynomial_rings_eq_lem_5226 (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ G) : CombinatoricsGraphNs812 Δ fun b => G (σ b) := (witt_subspace_eq_lem_2512 K (polynomial_rings_eq_of_matrix_lem_166 K m (polynomial_rings_eq_lem_68 K Δ fun b => J (σ b))) h (polynomial_rings_eq_lem_96 K Δ fun b => J (σ b)) :)
theorem polynomial_rings_eq_lem_2220 (h : CombinatoricsGraphNs812 Γ G) {j : ∀ b, J b} (hj : PolynomialRingsNs280 Γ j) : CoreArithmeticNs1462 Γ fun b => G b (j b) := (witt_subspace_eq_lem_2512 K (K.mor Γ J).1 h hj :)
theorem polynomial_rings_eq_lem_1622 (hN : PolynomialRingsNs1072 Γ N) (hp : PolynomialRingsNs1072 Γ p) (ha : PolynomialRingsNs1072 Γ a) : SchemesCurvesNs588 Γ fun z => CoreArithmeticNs146 (N z) (p z) (a z) := mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hN) (polynomial_rings_eq_lem_2716 K (polynomial_rings_eq_lem_2716 K (artinGaloisDef_1050 K hN) hp) ha)
theorem PolynomialRingsNs2228.polynomialRingsDef_2 (h : PolynomialRingsNs2228 Γ e G q) (m : ArtinGaloisNs82 Γ Δ σ) : PolynomialRingsNs2228 Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨polynomial_rings_eq_lem_6492 K m h.t, mvpoly_poly_eq_lem_1152 K m h.N, mvpoly_poly_eq_lem_1152 K m h.p, mvpoly_poly_eq_lem_1152 K m h.a, mvpoly_poly_eq_lem_1152 K m h.e, (polynomial_rings_eq_lem_5226 K m h.G :), (polynomial_rings_eq_lem_5226 K m h.q :)⟩
theorem submoduleMvpolyPolyDef (h : PolynomialRingsNs2228 Γ e G q) (hx : IsPolynomialRingsEqPred490 Γ x) (hw : IsPolynomialRingsEqPred490 Γ w) {v : ∀ z, Fin (p z) × J z} (core_arithmetic_eq_lem_15176 : PolynomialRingsNs280 Γ v) : PolynomialRingsNs1076 Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : CoreArithmeticNs1462 Γ fun z => G z (v z).2 := polynomial_rings_eq_lem_2220 K h.G (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).2
  have r : IsPolynomialRingsEqPred490 Γ fun z m => w z ((v z).1, m) := polynomial_rings_ne_zero_lem_414 K hw (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).1
  have s : IsPolynomialRingsEqPred490 Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := polynomial_rings_eq_lem_6780 K fun _ _ m _ hi => by
    have y := artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m h.N)
    have g' := polynomial_rings_eq_lem_3520 K m g
    have x' := polynomial_rings_eq_lem_934 K m hx
    have d := deriv_eq_lem_552 K y g' hi
    exact (poly_eq_of_mvpoly_lem_20 K y d x' :)
  exact eq K (K.core_arithmetic_eq_lem_20320.2.2.2 Γ _ (artinGaloisDef_1050 K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (core_arithmetic_le_lem_90 K s r)).1 (absDef_12 K Γ)
include M
theorem matrix_det_eq_lem_378 (hp : PolynomialRingsNs1072 Γ p) (hw : IsPolynomialRingsEqPred490 Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : PolynomialRingsNs280 Γ S) : WittSubspaceNs282 Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (polynomial_rings_eq_lem_6780 K fun _ _ m _ hu => (polynomial_rings_eq_lem_1446 K m hw (coeffDef_30 K (polynomial_rings_eq_lem_5398 K hu).1 (complexAnalyticDef_4 K (coeffDef_22 K m hS) (polynomial_rings_eq_lem_5398 K hu).2)) :))
theorem sd (h : PolynomialRingsNs2228 Γ e G q) (hx : IsPolynomialRingsEqPred490 Γ x) (hw : IsPolynomialRingsEqPred490 Γ w) {u u' : ∀ z, CoreArithmeticNs146 (N z) (p z) (a z)} (hu : PolynomialRingsNs280 Γ u) (hu' : PolynomialRingsNs280 Γ u') : WittSubspaceNs282 Γ fun z => fourCycleEndpoints (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : PolynomialRingsNs280 Γ fun z => (u' z).2 := (polynomial_rings_eq_lem_5398 K hu').2
  have s : IsPolynomialRingsEqPred490 Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := polynomial_rings_eq_lem_6780 K fun _ _ m _ ht => (matrix_det_eq_lem_378 K M (mvpoly_poly_eq_lem_1152 K m h.p) (polynomial_rings_eq_lem_934 K m hw) (complexAnalyticDef_4 K (coeffDef_22 K m r) ht) :)
  exact core_arithmetic_le_lem_90 K (core_arithmetic_le_lem_90 K (tensorPower K (core_arithmetic_eq_lem_4396 K hx (polynomial_rings_eq_lem_5398 K hu').1) h.e) (K.core_arithmetic_eq_lem_20320.2.2.2 Γ _ (artinGaloisDef_1050 K h.a) _ s).2.1) (poly_eq_of_mvpoly_lem_20 K (artinGaloisDef_1050 K h.N) (polynomial_rings_eq_lem_2220 K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem mvpoly_poly_eq_lem_1986 (h : PolynomialRingsNs2228 Γ e G q) (hx : IsPolynomialRingsEqPred490 Γ x) (hw : IsPolynomialRingsEqPred490 Γ w) : PolynomialRingsNs1076 Γ fun z => WittSubspaceNs1172 (e z) (G z) (q z) (x z) (w z) := by
  have y := polynomial_rings_eq_lem_1622 K h.N h.p h.a
  have s : PolynomialRingsNs1076 Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    polynomial_rings_eq_lem_3548 K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.p) h.t) fun _ _ m _ core_arithmetic_eq_lem_15176 => (submoduleMvpolyPolyDef K (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_934 K m hx) (polynomial_rings_eq_lem_934 K m hw) core_arithmetic_eq_lem_15176 :)
  have r : PolynomialRingsNs1076 Γ fun z => ∀ v : CoreArithmeticNs146 (N z) (p z) (a z) × CoreArithmeticNs146 (N z) (p z) (a z), fourCycleEndpoints (e z) (q z) (x z) (w z) v.1 v.2 = fourCycleEndpoints (e z) (q z) (x z) (w z) v.2 v.1 :=
    polynomial_rings_eq_lem_3548 K (mvpolyPolyIdealDef_200 K y y) fun _ _ m _ core_arithmetic_eq_lem_15176 => (eq K (sd K M (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_934 K m hx) (polynomial_rings_eq_lem_934 K m hw) (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).1 (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).2)
      (sd K M (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_934 K m hx) (polynomial_rings_eq_lem_934 K m hw) (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).2 (polynomial_rings_eq_lem_5398 K core_arithmetic_eq_lem_15176).1) :)
  exact IsSubmoduleAbsExistsPred2 K s r
theorem polynomial_rings_eq_lem_4406 (pf : IsMvpolyPolyEqPred120) (h : PolynomialRingsNs2228 Γ e G q) (hx : IsPolynomialRingsEqPred490 Γ x) : PolynomialRingsNs1076 Γ fun z => SchemesCurvesNs650 (e z) (G z) (q z) (x z) := by
  have s : PolynomialRingsNs1076 Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_1622 K h.N h.p h.a) fun Δ _ m _ hu => (eq K (poly_eq_of_mvpoly_lem_20 K (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m h.N)) (witt_subspace_eq_lem_2512 K m h.q hu) (polynomial_rings_eq_lem_934 K m hx)) (absDef_12 K Δ) :)
  have r : PolynomialRingsNs1076 Γ fun z => ∀ w, WittSubspaceNs1172 (e z) (G z) (q z) (x z) w := IsIntegralExistsPred K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K h.p) (artinGaloisDef_1050 K h.N)) fun _ _ m _ hw => (mvpoly_poly_eq_lem_1986 K M (h.polynomialRingsDef_2 K m) (polynomial_rings_eq_lem_934 K m hx) hw :)
  have c : PolynomialRingsNs1076 Γ fun z => ArtinGaloisNs1088 (G z) (x z) := convex_measure_mem_lem_12 K (artinGaloisDef_1050 K h.N) (S := fun z => {x | ArtinGaloisNs1088 (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact IsSubmoduleAbsExistsPred2 K c (matrix_linear_eq_lem_6810 K (matrix_linear_not_lem K s) r)
theorem polynomial_rings_eq_lem_3516 (supp_coeff_eq_lem_2 : IsMvpolyPolyCoeffEqZeroPred) (pf : IsMvpolyPolyEqPred120) (h : PolynomialRingsNs2228 Γ e G q) {D : Γ.α → ℕ} (hD : PolynomialRingsNs1072 Γ D) : PolynomialRingsNs1076 Γ fun z => CoreArithmeticNs626 (e z) (G z) (q z) (D z) := by
  have s : PolynomialRingsNs1076 Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_1622 K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := supp_coeff_eq_lem_2.1 Δ _ (artinGaloisDef_1050 K (mvpoly_poly_eq_lem_1152 K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (absDef_12 K _)) (witt_subspace_eq_lem_2512 K m h.q hu) (mvpoly_poly_eq_lem_1152 K m hD)).2.2.1 :)
  have r : PolynomialRingsNs1076 Γ fun z => ∀ x, SchemesCurvesNs650 (e z) (G z) (q z) x := IsIntegralExistsPred K (artinGaloisDef_1050 K h.N) fun _ _ m _ hx => (polynomial_rings_eq_lem_4406 K M pf (h.polynomialRingsDef_2 K m) hx :)
  exact matrix_linear_eq_lem_6810 K s r
end MatrixLinearNs1284
open MatrixLinearNs1284 in
theorem polynomial_rings_eq_lem_234 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred → IsMvpolyPolyEqPred120 → IsPolynomialRingsEqPred442 := fun f supp_coeff_eq_lem_2 pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.toArtinGaloisNs206
  have hp : PolynomialRingsNs1072 Γ fun z => n z + 1 := polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1)
  have hD : PolynomialRingsNs1072 Γ fun z => e z + a z * (n z + 1) + b z := polynomial_rings_eq_lem_2428 K (polynomial_rings_eq_lem_2428 K he (polynomial_rings_le_lem_1772 K ha hp)) hb
  exact polynomial_rings_eq_lem_78 (supp_coeff_eq_lem_2.2.2 Γ _ (polynomial_rings_eq_lem_1622 K hN hp ha) N _ (fun z q => CoreArithmeticNs626 (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (polynomial_rings_eq_lem_3516 K f.more supp_coeff_eq_lem_2 pf ⟨polynomial_rings_eq_lem_6492 K m t, mvpoly_poly_eq_lem_1152 K m hN, mvpoly_poly_eq_lem_1152 K m hp, mvpoly_poly_eq_lem_1152 K m ha, mvpoly_poly_eq_lem_1152 K m he, (polynomial_rings_eq_lem_5226 K m hG :), hq⟩ (mvpoly_poly_eq_lem_1152 K m hD) :)) fun z => abelianHeightsDef_12 _ _ _ _ _
end ProjectiveVarieties.E
