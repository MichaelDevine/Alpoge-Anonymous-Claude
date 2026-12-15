import Mathlib.Data.Matrix.ColumnRowPartitioned
import Proofs.TensorLiouville.AffineTensorLiouvilleNs166
import Proofs.ArtinGalois.AbelianVarietyArtinGaloisEq
import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurvesEq
import Proofs.WittSubspace.ArtinGaloisNs2366WittSubspaceEq
import Proofs.ArtinGalois.CombinatoricsGraphNs38ArtinGaloisMem

section

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : artinGaloisDef_782 →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : artinGaloisDef_1604}

theorem schemes_curves_prop_lem_1304 (h : SchemesCurvesNs270 e Λ f) {g : RingAut artinGaloisDef_782}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, IsSchemesCurvesExistsPred74 f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', IsSchemesCurvesExistsPred74 f σ z w ∧ IsSchemesCurvesExistsPred74 f σ z' w' ∧
        IsSchemesCurvesExistsPred74 f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, IsSchemesCurvesPropPred30 f σ φ := by
  have ex : ∀ z, ∃ w, IsSchemesCurvesExistsPred74 f σ z w :=
    fun z => h.schemes_curves_exists_of_mvpoly_poly_lem_12 (fun n =>
    schemes_curves_ne_zero_lem_148 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have val_lt_lem_128 : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.abs_exists_lem_46 (cont_eq_of_mvpoly_poly_lem_20
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← val_lt_lem_128, hc, polynomial_rings_eq_of_mvpoly_poly_lem_1042 e hp, k, mul_zero, map_zero])
      rw [val_lt_lem_128, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, IsSchemesCurvesExistsPred74 f σ (z 0) (w 0) →
    IsSchemesCurvesExistsPred74 f σ (z 1) (w 1) →
      IsSchemesCurvesExistsPred74 (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine schemes_curves_prop_lem_876 h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := schemes_curves_prop_lem_638 (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (schemes_curves_iff_lem_186 h core_arithmetic_eq_lem_15176).2
    ((schemes_curves_iff_lem_186 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) core_arithmetic_eq_lem_15176 b)).1 k 0
      trivial)

theorem schemes_curves_exists_lem_278 (h : SchemesCurvesNs270 e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (combinatorics_graph_eq_lem_462 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : primeDef_158 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : primeDef_158 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      IsSchemesCurvesExistsPred74 f σ (r a) (r a')) :
    ∃ (A : SchemesCurvesPointsNs K) (c u : _) (π : Q ⧸ L →+ SchemesCurvesStruct92 A), SchemesCurvesNs624 e A c Λ f u ∧
      (∀ a : Q, SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.surj_exists_lem_12 K fun σ s => by
    obtain ⟨g₀, h₀⟩ := artin_galois_eq_lem_152 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : primeDef_158 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine schemes_curves_prop_lem_1304 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := combinatorics_graph_eq_lem_462 w n n0 m
      obtain ⟨b', rfl⟩ := combinatorics_graph_eq_lem_462 w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.schemes_curves_iff_lem_224 (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ SchemesCurvesStruct92 A := .mk' j fun a b => schemes_curves_eq_of_inj_lem_12 A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have ideal_zmod_eventually_lem : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (schemes_curves_eq_of_inj_lem_12 A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (ideal_zmod_eventually_lem a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      schemes_curves_eq_of_inj_lem_12 A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((ideal_zmod_eventually_lem a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P)
    obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, schemes_curves_eq_of_inj_lem_12 A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := artin_galois_eq_lem_8552 e g.1
    rw [← q]
    exact (hj a').trans ((k.schemes_curves_eq_lem_2074 s (hj a) _).2 (co g σ s a a' q.symm)).symm

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

open Matrix
variable {g : ℕ} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782} {L : artinGaloisDef_1604}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : WittSubspaceStruct296 (Fin g) → artinGaloisDef_782} {Φ : ArtinGaloisNs1422.matrixLinearDef_868 L (Fin g)}

noncomputable def IsMatrixMatrixIffPred (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => matrixDef_640 Ω (wittSubspaceDef_170 l)) fun l l' => by
    rw [core_arithmetic_lt_lem_298, matrix_linear_eq_lem_7166]).range

theorem schemes_curves_eq_lem_1366 (h : MatrixStruct30 e Ω c ε θ) (a : WittSubspaceStruct296 (Fin g))
    (b : CoreArithmeticStruct10 (Fin g) 4) :
    combinatoricsGraphDef_348 4 Ω (wittSubspaceDef_998 a) b = c * e (wittSubspaceDef_944 4 ε θ a b) := by
  rw [← witt_subspace_eq_lem_1398, wittSubspaceDef_944, wittSubspaceDef_944, map_mul, h.ex, h.mvpolyPolyDef_720, mul_left_comm]

theorem schemes_curves_ne_zero_lem_38 (h : MatrixStruct30 e Ω c ε θ)
    (a : WittSubspaceStruct296 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    matrixDef_642 4 Ω (matrixDef_640 Ω (wittSubspaceDef_998 a)) = t • fun b =>
      e (wittSubspaceDef_944 4 ε θ a b) := by
  have k := h.sg.complex_analytic_eq_lem_366 4 (wittSubspaceDef_998 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_250 _)) fun z : c = 0 =>
    h.sg.complex_analytic_ne_zero_lem_2 (m := 4) (by decide)
    four_ne_zero (wittSubspaceDef_998 a) (funext fun b => by
      rw [schemes_curves_eq_lem_1366 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (schemes_curves_eq_lem_1366 h a)

theorem schemes_curves_exists_lem_8 (h : ComplexAnalyticNs12 Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ IsMatrixMatrixIffPred Ω) :
    ∃ a, matrixDef_640 Ω (wittSubspaceDef_998 a) = z := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := complex_analytic_exists_lem_112 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem schemes_curves_prop_lem_1386 (h : MatrixStruct30 e Ω c ε θ) :
    SchemesCurvesNs270 e (IsMatrixMatrixIffPred Ω) (matrixDef_642 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨Λ, m, k⟩ := witt_subspace_iff_lem_132 h.sg
  obtain rfl : Λ = IsMatrixMatrixIffPred Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((IsMatrixMatrixIffPred Ω).comap (P : MatrixStruct42 (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.core_arithmetic_eq_lem_19028, k.matrix_linear_exists_lem_198, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := schemes_curves_exists_lem_8 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := schemes_curves_ne_zero_lem_38 h a
  exact ⟨t, _, ht⟩

theorem inj_exists_lem_6 (h : MatrixStruct30 e Ω c ε θ)
    (co : ArtinGaloisNs1422.IsMatrixLinearPropPred112 ε θ Φ) :
    ∃ (A : SchemesCurvesPointsNs L) (d u : _) (π : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef
      (Fin g) →+ SchemesCurvesStruct92 A),
      SchemesCurvesNs624 e A d (IsMatrixMatrixIffPred Ω) (matrixDef_642 4 Ω) u ∧
        (∀ a : WittSubspaceStruct296 (Fin g),
        SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (π a) = u (matrixDef_640 Ω (wittSubspaceDef_998 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  refine schemes_curves_exists_lem_278 (schemes_curves_prop_lem_1386 h) (.mk' (fun a =>
    matrixDef_640 Ω (wittSubspaceDef_998 a)) fun a b => by
    rw [← matrix_linear_eq_lem_7166]
    refine congrArg (matrixDef_640 Ω) ?_
    ext <;> simp [wittSubspaceDef_998]) (fun a =>
      ?_) (schemes_curves_exists_lem_8 h.sg) complex_analytic_ne_zero_lem_14 Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans complex_analytic_iff_lem_10.symm
    change matrixDef_640 Ω _ = matrixDef_640 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := schemes_curves_ne_zero_lem_38 h a
    obtain ⟨t', t0, ht'⟩ := schemes_curves_ne_zero_lem_38 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (matrixDef_642 4 Ω (matrixDef_640 Ω (wittSubspaceDef_998 a)) b) = _ *
      matrixDef_642 4 Ω (matrixDef_640 Ω (wittSubspaceDef_998 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem schemes_curves_exists_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e} (t : SchemesCurvesNs586 A Ω j)
    (hε : ∀ t, e (ε t) = wittSubspaceDef_304 t) :
      ∃ (M : artinGaloisDef_1604) (_ : NumberField M) (X : MatrixLinearStruct148 M e ε (Fin g)) (π : _),
      ArtinGaloisNs292 A X π ∧ X.Ω = Ω ∧ ∀ a,
        SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (π a) = j (wittSubspaceDef_998 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := algebraMap K artinGaloisDef_782) e rfl
  have inj : Function.Injective io := inj_prop_lem_244 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : schemesCurvesDef_846 A e} (q : n • y = 0) : ∃ P, io P = y :=
    schemes_curves_eq_lem_2704
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl z q
  have tor : ∀ {n} {a : WittSubspaceStruct296 (Fin g)}, n • a ∈ submoduleMatrixPrimeDef _ →
    (m * n) • j (wittSubspaceDef_998 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (schemes_curves_iff_lem_82.2 ha)
  choose π₀ hπ using fun a : WittSubspaceStruct296 (Fin g) => show ∃ y, io y = j (IsSchemesCurvesIffPred g a) by
    obtain ⟨n, n0, hn⟩ := complex_analytic_ne_zero_lem_14 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (wittSubspaceDef_998 a) := hπ
  have fx (σ : artinGaloisDef_994 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ (schemesCurvesDef_846 A e) :=
    { toFun σ := (schemesCurvesDef_560 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 (RingHom.id ℂ) ≫ P.schemesCurvesDef = _
        simp [schemesCurvesDef_794])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemesCurvesDef =
          schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 (τ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef
        simp [schemesCurvesDef_794]) }
  have convexMeasureDef_662 (σ : artinGaloisDef_994 (e '' K)) (ν : primeDef_158 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesPointsNs2.ext (by
    change schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 e ≫ _ =
      schemesCurvesDef_794 e ≫ schemesCurvesDef_794 (ν.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ _
    rw [← Category.assoc, ← Category.assoc, schemes_curves_eq_lem_1108, schemes_curves_eq_lem_1108]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, finrankDef_12, lc, hΦ⟩ :=
    CombinatoricsGraphNs38.MatrixLinearNs1320.artin_galois_eq_lem_6018 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := schemes_curves_mem_lem_392 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2418 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.schemes_curves_prop_lem_22 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((finrankDef_12.ex r).trans (hε r).symm)
  have galois_mem_lem_4 (γ : primeDef_158 M) (σ : primeDef_158 K) (q : σ.1 = γ.1) (a a' : WittSubspaceStruct296 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_3644 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, convexMeasureDef_662 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.tensor_liouville_eq_lem_880 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, CombinatoricsGraphNs38.matrix_linear_prop_lem_1130 finrankDef_12 c0 lc
    ⟨max m' (max m 2), ?_⟩, finrankDef_12⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, galois_mem_lem_4, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, sqrtNormIntegralDef⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine galois_mem_lem_4 γ (core_arithmetic_prop_of_inj_lem le γ) rfl a a (SchemesCurvesPointsNs2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ sqrtNormIntegralDef (π a).schemesCurvesDef_356 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg SchemesCurvesPointsNs2.schemesCurvesDef_356 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact schemes_curves_iff_lem_100.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, MatrixLinearNs996, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := schemes_curves_exists_lem_90 MatrixLinearNs996.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem schemes_curves_eq_of_matrix_lem_12 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    matrixDef_640 Ω (wittSubspaceDef_170 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, matrixDef_640]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem schemes_curves_prop_of_matrix_lem_4 {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ SchemesCurvesPointsNs2 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : schemesCurvesDef_874 A = g) (x : SchemesCurvesStruct122 (U := U) t u) (s : ComplexAnalyticNs12 Ω)
      (MatrixLinearNs996 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : artinGaloisDef_1604) (_ : NumberField M) (X : MatrixLinearStruct148 M e ε (Fin g)) (π : _),
      ArtinGaloisNs292 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K artinGaloisDef_782) = σ ∧ ∀ a ∈ submoduleMatrixPrimeDef _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : artinGaloisDef_782 →+* ℂ, e.comp (algebraMap K artinGaloisDef_782) = σ := by
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K artinGaloisDef_782 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : artinGaloisDef_782 →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => artin_galois_mem_of_ideal_lem_2 e (x := wittSubspaceDef_304 t)
    (let _ := e.toAlgebra; (core_arithmetic_eq_lem_13028 t).tower_top artinGaloisDef_782)
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  let j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ matrixDef_640 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ wittSubspaceDef_940 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := schemes_curves_iff_lem_120.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← schemes_curves_eq_of_matrix_lem_12]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := schemes_curves_exists_of_matrix_lem (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← schemes_curves_eq_of_matrix_lem_12, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, MatrixLinearNs996, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => inj_prop_lem_244 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (schemes_curves_iff_lem_100.2 z)]

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}

theorem schemes_curves_mem_lem_144 [NumberField K] (Y : Finset artinGaloisDef_782) :
    ∃ m, ∀ g : primeDef_158 K, IsPrimeExistsPred10 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := abs_exists_lem_190 (N := (artinGaloisDef_994 (Y : Set artinGaloisDef_782)).comap
    (primeDef_158 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : Place K => (artin_galois_eq_lem_1730 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : SchemesCurvesPointsNs4 (Place.primeSpectrumIdealDef_10 (e.comp (algebraMap K artinGaloisDef_782))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).artin_galois_iff_lem_444 _).1 ((E.artin_galois_iff_lem_444 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem ArtinGaloisNs292.matrix_linear_ne_zero_of_matrix_lem (h : ArtinGaloisNs292 A X π) (σ : primeDef_158 K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := schemes_curves_ne_zero_lem_98 h a
  obtain ⟨a', e⟩ := h.combinatorics_graph_eq_lem_462 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem ArtinGaloisNs292.schemes_curves_exists_lem_214 (h : ArtinGaloisNs292 A X π) {j : ℕ}
    {P : SchemesCurvesStruct92 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem ArtinGaloisNs292.schemes_curves_eq_zero_lem_86 [NumberField K] [NumberField M]
    (h : ArtinGaloisNs292 A X π) : ∃ m, ∀ σ : primeDef_158 K, IsPrimeExistsPred10 m σ.1 →
    ∀ (j : ℕ) (P : SchemesCurvesStruct92 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := artin_galois_mem_lem_1114 M
  obtain ⟨m₁, h₁⟩ := schemes_curves_mem_lem_144 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.IsIntegralExistsPred.polynomial_rings_eq_zero_of_inj_lem_4
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := coprime_exists_lem_8 (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.schemes_curves_exists_lem_214 p
  let D : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine schemes_curves_eq_zero_of_coprime_lem_2 π D hc d (matrix_linear_exists_lem_1340 (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.matrix_linear_ne_zero_of_matrix_lem σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : primeDef_158 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (PolynomialRingsNs24.core_arithmetic_prop_lem_3952 i (le_max_left ..)))⟩, rfl⟩
  have u := h.galois_mem_lem_4 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ PolynomialRingsNs24.core_arithmetic_prop_lem_3952 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}

theorem schemes_curves_exists_lem_258 [NumberField K] (A : SchemesCurvesPointsNs K) (hε : ∀ t,
    e (ε t) = wittSubspaceDef_304 t) (h : schemesCurvesDef_874 A = g) :
    ∃ (M : artinGaloisDef_1604) (_ : NumberField M) (X : MatrixLinearStruct148 M e ε (Fin g)) (π : _),
      ArtinGaloisNs292 A X π := by
  obtain ⟨Ω, j, t⟩ := schemes_curves_exists_lem_178 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := algebraMap K artinGaloisDef_782) e rfl
  have inj : Function.Injective io := inj_prop_lem_244 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : schemesCurvesDef_846 A e} (q : n • y = 0) : ∃ P, io P = y :=
    schemes_curves_eq_lem_2704
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl z q
  have tor : ∀ {n} {a : WittSubspaceStruct296 (Fin g)}, n • a ∈ submoduleMatrixPrimeDef _ →
    (m * n) • j (wittSubspaceDef_998 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (schemes_curves_iff_lem_82.2 ha)
  choose π₀ hπ using fun a : WittSubspaceStruct296 (Fin g) => show ∃ y, io y = j (IsSchemesCurvesIffPred g a) by
    obtain ⟨n, n0, hn⟩ := complex_analytic_ne_zero_lem_14 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (wittSubspaceDef_998 a) := hπ
  have fx (σ : artinGaloisDef_994 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ (schemesCurvesDef_846 A e) :=
    { toFun σ := (schemesCurvesDef_560 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 (RingHom.id ℂ) ≫ P.schemesCurvesDef = _
        simp [schemesCurvesDef_794])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemesCurvesDef =
          schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 (τ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef
        simp [schemesCurvesDef_794]) }
  have convexMeasureDef_662 (σ : artinGaloisDef_994 (e '' K)) (ν : primeDef_158 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesPointsNs2.ext (by
    change schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 e ≫ _ =
      schemesCurvesDef_794 e ≫ schemesCurvesDef_794 (ν.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ _
    rw [← Category.assoc, ← Category.assoc, schemes_curves_eq_lem_1108, schemes_curves_eq_lem_1108]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, finrankDef_12, lc, hΦ⟩ :=
    CombinatoricsGraphNs38.MatrixLinearNs1320.artin_galois_eq_lem_6018 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := schemes_curves_mem_lem_392 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2418 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.schemes_curves_prop_lem_22 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((finrankDef_12.ex r).trans (hε r).symm)
  have galois_mem_lem_4 (γ : primeDef_158 M) (σ : primeDef_158 K) (q : σ.1 = γ.1) (a a' : WittSubspaceStruct296 (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_3644 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, convexMeasureDef_662 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.tensor_liouville_eq_lem_880 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, CombinatoricsGraphNs38.matrix_linear_prop_lem_1130 finrankDef_12 c0 lc
    ⟨max m' (max m 2), ?_⟩, finrankDef_12⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, galois_mem_lem_4, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, sqrtNormIntegralDef⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine galois_mem_lem_4 γ (core_arithmetic_prop_of_inj_lem le γ) rfl a a (SchemesCurvesPointsNs2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ sqrtNormIntegralDef (π a).schemesCurvesDef_356 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg SchemesCurvesPointsNs2.schemesCurvesDef_356 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact schemes_curves_iff_lem_100.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, MatrixLinearNs996, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := schemes_curves_exists_lem_90 MatrixLinearNs996.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

end
