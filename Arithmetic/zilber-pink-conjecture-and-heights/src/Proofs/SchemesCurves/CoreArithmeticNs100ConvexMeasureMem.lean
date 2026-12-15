import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280
import Proofs.ArtinGalois.CoreArithmeticNs100Iff160

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open Subring (inclusion)
open MatrixLinearNs2048 (MatrixLinearNs62 ArtinGaloisNs2926)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M' R'} {a : ComplexAnalyticNs64 v C s M} {b : ComplexAnalyticNs64 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem convex_measure_mem_lem_12 (h : ConvexMeasureNs74 a δ ι) : a ∈ W.IsAbsExistsPred2 v M := ⟨R, _, δ, ι, h⟩
theorem matrix_linear_exists_lem_586 (h : ConvexMeasureNs74 a δ ι) {x} (t : a.ArtinGaloisNs2186 x y E) : δ.ArtinGaloisNs1958 (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem schemes_curves_exists_lem_282 (h : ConvexMeasureNs74 a δ ι) {x : a.R →+* v.V} (t : δ.ArtinGaloisNs1958 (x.comp ι) y) : ∃ E, a.ArtinGaloisNs2186 x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (h : ConvexMeasureNs74 a δ ι) {T : Type} [CommRing T] (c : CoreArithmeticNs782 p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((tendsto_eq_lem_400 p _ R _ hp.out δ.matrixLinearDef_1292).2 _ ι h.cp).2.2.2.2.1 T f c
theorem cont_eq_zero_lem (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (h : ConvexMeasureNs74 a δ ι) {T : Type} [CommRing T] (c : CoreArithmeticNs782 p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift tendsto_eq_lem_400 h c _).unique e rfl
theorem on (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (P : W.PolynomialRingsNs172 N v) (h : ConvexMeasureNs74 a δ ι) {x₀} (t : δ.ArtinGaloisNs1958 x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.ArtinGaloisNs2186 x y E := by
  obtain ⟨x, rfl, -⟩ := lift tendsto_eq_lem_400 h P.pr.2.2.1 x₀
  exact ⟨x, rfl, schemes_curves_exists_lem_282 h t⟩
omit hp in
def push (δ : W.ArtinGaloisNs2300 v M R) (η : R →+* R') (matrixLinearDef_1292 : PolynomialRingsNs712 p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.ArtinGaloisNs1958 (x.comp η) y) : W.ArtinGaloisNs2300 v M R' :=
  ⟨δ.j, δ.S, δ.primeDef_224, δ.core_arithmetic_eq_of_prime_lem_4, η.comp δ.lam, δ.g.map η, matrixLinearDef_1292, MatrixLinearNs2048.artin_galois_prop_of_mvpoly_poly_lem_202 δ.iso η, x, y, t⟩
omit hp in
theorem schemes_curves_le_lem_142 {O} {S T : Subring W.F} (o : W.CoreArithmeticNs112 O M i S) (z : W.artinGaloisDef_822 (W.Z O i) ≤ T) (l : S ≤ W.artinGaloisDef_822 T) : S ≤ T := by
  obtain ⟨-, -, k, -, linear_recurrence_eq_lem_476, matrix_linear_eq_lem_7212, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := core_arithmetic_exists_of_coprime_lem_14 (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (schemes_curves_le_lem_132 (sup_le l ((le_sup_left.trans (schemes_curves_le_lem_326.trans z)).trans schemes_curves_le_lem_326)) matrix_linear_eq_lem_7212)
  exact fun a m => (op a m).elim fun _ u => artin_galois_mem_lem_852 linear_recurrence_eq_lem_476 this (z u)
omit hp in
theorem schemes_curves_exists_lem_176 {S : Subring W.F} {ε : S →+* v.V} (t : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)) : S ≤ W.MatrixLinearNs1510 y v.V.toSubring := fun a m =>
  (schemes_curves_iff_lem_132 t.convex_measure_mem_lem_12).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem matrixLinearDef_1116 (abs_exists_lem_488 : SchemesCurvesStruct180) {𝒢} (ok : W.IsArtinGaloisExistsPred202 N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : CoreArithmeticNs1920 s.N R)
    (x : R →+* v.V), φ.Etale ∧ MatrixLinearNs62 (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := artin_galois_eq_lem_8920 v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (abs_exists_lem_488 _ _ φ h.measurableDef_2.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.measurableDef_2.1, h.measurableDef_2.2, u.1⟩
theorem core_arithmetic_eq_of_prime_lem_4 (P : W.PolynomialRingsNs172 N v) (c : M.Coprime p) : ConvexMeasureNs412 (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.SchemesCurvesNs726 H N)
include A
omit hp
theorem schemes_curves_le_lem_452 (m : y ∈ D.X) {O} : IsAbelianHeightsLePred24 W.F O ≤ W.MatrixLinearNs1510 y O := abelian_heights_le_lem_778 fun c u => (schemes_curves_iff_lem_132 m).2 ⟨_, u, A.polynomial_rings_iff_lem_382 m c⟩
theorem schemes_curves_le_lem_74 (c : CoreArithmeticNs812 v C i y) : W.artinGaloisDef_822 (W.Z v.V.toSubring i) ≤ W.MatrixLinearNs1510 y v.V.toSubring := fun a m =>
  have e := matrix_linear_eq_lem_6814 c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (schemes_curves_le_lem_360 (schemes_curves_ne_zero_lem_72 le_top) m)⟩
  (schemes_curves_iff_lem_132 c.1).2 ⟨_, e.int (fun _ u => (schemes_curves_iff_lem_132 c.1).1 (schemes_curves_le_lem_160 (schemes_curves_le_lem_452 A c.1) (fun l => (schemes_curves_iff_lem_132 c.1).2 ⟨_, c.2.2.1 l, A.schemes_curves_le_lem_308 c.1 c.2.1 l⟩) u)) m, e⟩
theorem schemes_curves_eq_lem_1506 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (δ : W.ArtinGaloisNs2300 v M R) : δ.φ.Etale := ((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.matrixLinearDef_1292.1
theorem schemes_curves_eq_lem_1150 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (δ : W.ArtinGaloisNs2300 v M R) : δ.lam.Etale :=
  ((schemes_curves_eq_lem_1186 _ _ _ (((schemes_curves_eq_lem_1186 _ _ _ (A.measurableDef_2 δ.j).1).2.2.2.1 _ _).1.2 δ.primeDef_224.measurableDef_2)).2.2.2.1 R δ.lam).1.1 δ.matrixLinearDef_1292.1
theorem schemes_curves_mem_lem_324 {ε : W.S j →+* ℂ} (t : W.ArtinGaloisNs1088 y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ A.schemes_curves_le_lem_308 t.convex_measure_mem_lem_12 (A.complex_analytic_ne_zero_lem_72 t.convex_measure_mem_lem_12 t.le) l)
theorem schemes_curves_mem_lem_372 (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.schemes_curves_mem_lem_20 a⟩ ∈ T) (f : ∀ l, ⟨_, A.schemes_curves_mem_lem_286 l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.schemes_curves_mem_lem_284 j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := core_arithmetic_le_lem_10 k' f' (W.U j)
  obtain rfl : c = ⟨_, A.schemes_curves_mem_lem_284 j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.convex_measure_le_lem_3748.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.PolynomialRingsNs172 N v)
include P
theorem matrix_le_lem_204 (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.PolynomialRingsNs1928 y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.matrix_linear_eq_of_mvpoly_poly_lem_8 (A.convex_measure_eventually_lem_58 e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (δ : W.ArtinGaloisNs2300 v M R) : ∃ a ι, ConvexMeasureNs74 a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (tendsto_eq_lem_400 p _ R _ hp.out δ.matrixLinearDef_1292).1
  obtain ⟨a, e, h⟩ := core_arithmetic_eq_lem_1822 _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem schemes_curves_exists_lem_20 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) (h' : ConvexMeasureNs74 b δ' ι') {h_eq_hyp_66} (m : δ.ArtinGaloisNs82 δ' α h_eq_hyp_66) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp h_eq_hyp_66 = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := matrix_linear_mem_lem_1994 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_eq_hyp_66 h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, cont_eq_zero_lem tendsto_eq_lem_400 h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem statement_type_bridge (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) (h' : ConvexMeasureNs74 b δ' ι') {h_eq_hyp_66} (m : δ.CoreArithmeticNs3798 δ' h_eq_hyp_66) (k : ∀ x y, δ.ArtinGaloisNs1958 x y → δ'.ArtinGaloisNs1958 (x.comp h_eq_hyp_66) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp h_eq_hyp_66) : CombinatoricsGraphNs772 a b η :=
  ((matrix_linear_mem_lem_1994 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' h_eq_hyp_66 h').2 η e).2 m k

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
