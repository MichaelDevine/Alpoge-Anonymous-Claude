import Proofs.PolynomialRings.XArtinGaloisEq
import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.MatrixLinear.CoreArithmeticNs2402Both
import Proofs.CombinatoricsGraph.CoreArithmeticNs1874MatrixLinearNs44

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem matrix_linear_exists_lem_1078 {Q : ∀ {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → ℕ → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (h : MatrixLinearNs1452.CoreArithmeticNs186 Q) : PolynomialRingsNs1928 fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem polyDef_58 {Q : ∀ (_ : ℕ) {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (h : MatrixLinearStruct116 Q) :
    PolynomialRingsNs1928 fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (matrix_linear_exists_lem_1078 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ combinatorics_graph_prop_lem_2 l (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658)⟩
theorem zmodDef_250 {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : IsMatrixLinearPropPred30 Q) : PolynomialRingsNs1928 fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.toPolynomialRingsNs1658; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem matrix_linear_exists_of_prime_lem_20 {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (h : IsPrimePrimeExistsPred Q) : PolynomialRingsNs1928 fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure WittSubspaceNs754 : Prop where
  k : CoreArithmeticNs3984.WittSubspaceNs754 p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R), a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ → IdealStruct80 p e.H e.μ ⊤ a
  coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ A,
    Lie.MatrixLinearNs34 e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ MatrixLinearNs1452.G e.H ⊤ A, g * g' = 1
theorem linear_recurrence_exists_lem_90 (w : IsNcardAbsExistsPred22) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : MatrixLinearNs1452.ConvexMeasureSitesNs2 c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (combinatorics_graph_prop_lem_2.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (CoreArithmeticNs3984.matrix_det_le_lem_18 (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem mvpolyPolyDef_32 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (w : IsNcardAbsExistsPred22) : PolynomialRingsNs1928 WittSubspaceNs754 := ((polyDef_58 (CoreArithmeticNs3984.mvpolyPolyDef_32 ty nat artinGaloisDef_1108)).core_arithmetic_eq_lem_264 ((polyDef_58 fb).core_arithmetic_eq_lem_264
  (matrix_linear_exists_lem_1078 MatrixLinearNs1452.ArtinGaloisNs688))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (linear_recurrence_exists_lem_90 w l j h)).2.1⟩
variable {L L' d : ℕ} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {b : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : CoreArithmeticNs1920 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : CoreArithmeticNs1920 D.n ℚ}
theorem ideal_le_lem_14 {φ₀} (h : SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 a φ₀) I x x' Y) : IsIdealEqPred28 a I x x' Y := fun _ => CoreArithmeticNs3984.witt_subspace_eq_lem_2896 h _ _
theorem matrix_linear_iff_of_ideal_lem_14 (h : IsIdealEqPred28 a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : IsIdealEqPred28 a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => witt_subspace_eq_of_ideal_lem_12 (h φ) τ l
theorem matrix_linear_iff_lem_1092 : IsIdealExistsPred74 a φ G x k ↔ IsArtinGaloisNeZeroPred6 e.H ⊤ k ∧ CoreArithmeticNs3732 e.H e.μ k ∧ ∃ G₁, MatrixLinearNs1196 e a φ x G₁ ∧ ConvexMeasureCellNs6 φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem matrix_linear_prop_lem_2404 (h : IsIdealExistsPred74 a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    IsIdealExistsPred74 a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, matrix_linear_prop_lem_1016 u τ t⟩
theorem val_iff_lem_160 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.matrixDetDef_36 _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem ideal_exists_lem_86 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((IsMatrixLinearLePred76 e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact val_iff_lem_160 e z (by simpa using t.le)⟩
theorem ideal_mem_lem_164 (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem matrix_linear_le_of_mvpoly_poly_lem_30 {x x' : a.R →+* e.w.V} (m : TensorLiouvilleNs16 (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ TensorLiouvilleNs16 (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.measurableDef_2
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have tensorPower := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), tensorPower, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact ideal_mem_lem_164 _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (ideal_le_lem_20 x (map_natCast x p ▸ tensorPower))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
theorem core_arithmetic_eq_lem_106 : 3 < p := κ.k.hp.2
theorem matrix_eq_lem_36 (P : MatrixLinearNs1720 p A) : MatrixLinearNs1610 p (Ideal.span {(p : A)}) p := CoreArithmeticNs3984.ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 κ.core_arithmetic_eq_lem_106 P
theorem tac_step_4 (P : MatrixLinearNs1720 p A) : ArtinGaloisNs636 e.H e.μ A := κ.k.tac_step_4 A _ P.2 (Ideal.mem_span_singleton_self _)
theorem matrix_linear_eq_lem_7568 : MatrixLinearNs1720 p e.W := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.1
theorem ideal_mem_lem_64 : Lift p e.artinGaloisDef_1360 := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.1
theorem ideal_eq_lem_440 : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem val_mem_lem : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.ideal_eq_lem_440 ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (ideal_le_lem_20 _ (map_natCast e.ι p ▸ ideal_mem_lem_164 _))).symm
theorem convexMeasureDef_680 {g : CoreArithmeticNs1920 e.s.N e.K} (h : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem IsConvexMeasureExistsPred54 {g : CoreArithmeticNs1920 e.s.N e.K} (h : g ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring ∧ ∃ k : CoreArithmeticNs1920 e.s.N e.W, k.map e.W.subtype = g ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : CoreArithmeticNs1920 e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : MatrixLinearNs1610 p I π) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x')
include P m
theorem core_arithmetic_exists_lem_932 : ∃ Y, IsIdealEqPred28 a I x x' Y :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; (κ.k.ty _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) A I π x x' P m).1.exists.imp fun _ => ideal_le_lem_14
theorem matrix_linear_eq_lem_12324 (h : IsIdealEqPred28 a I x x' Y) (h' : IsIdealEqPred28 a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; (κ.k.ty _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem core_arithmetic_dvd_lem_104 (h : IsIdealEqPred28 a I x x' Y) : IsArtinGaloisNeZeroPred6 e.H ⊤ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; ((κ.k.ty _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem matrix_linear_eq_of_ideal_lem_24 (h : IsIdealEqPred28 a I x x' Y) (m' : TensorLiouvilleNs16 (Ideal.span {π}) x' x'') (h' : IsIdealEqPred28 a I x' x'' Y') : IsIdealEqPred28 a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; ideal_le_lem_14 (((κ.k.ty _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem core_arithmetic_eq_lem_5498 (h : IsIdealEqPred28 a I x x' Y) (f : CoreArithmeticNs3732 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  obtain rfl := κ.k.core_arithmetic_eq_lem_5498 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) P m (h _) f
  exact ⟨rfl, κ.matrix_linear_eq_lem_12324 ha P m h (ideal_le_lem_14 (κ.k.mvpoly_poly_eq_lem (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) P x))⟩
theorem IsAbelianHeightsLePred24 {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l
  obtain ⟨Y, t⟩ := κ.core_arithmetic_exists_lem_932 ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.core_arithmetic_eq_lem_5498 ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.core_arithmetic_dvd_lem_104 ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (h : IsIdealEqPred28 a I x x' Y) (h' : IsIdealEqPred28 b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; let ⟨_, l'⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e hb
  κ.k.nat _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) A _ _ _ ⊤ η g.1 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e hb l') (matrix_linear_eq_lem_12010 o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem matrix_linear_eq_lem_10246 (h : IsIdealEqPred28 a I x x' Y) : IsIdealEqPred28 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.core_arithmetic_exists_lem_932 hb P (ideal_le_lem_84 m η)
  rwa [← κ.polynomial_rings_eq_of_mvpoly_poly_lem_4 ha P m hb o h t, mul_assoc, matrix_eq_lem_1006, mul_one]
omit m in
theorem artin_galois_prop_lem_1510 {y} (m : TensorLiouvilleNs16 (Ideal.span {π}) (x.comp η) y) : ∃ x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; let ⟨_, l'⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e hb
  κ.k.artin_galois_prop_lem_1510 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) P (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e hb l') (matrix_linear_eq_lem_2590 o) (matrix_linear_eq_lem_9084 o) (matrix_linear_eq_lem_12010 o _ _) x y m
end
section
variable (P : MatrixLinearNs1720 p A) (l : Lift p φ)
include P l
theorem matrix_linear_exists_lem_1400 (x : a.R →+* A) : ∃ G, MatrixLinearNs1196 e a φ x G :=
  let ⟨φ₀, u⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha; (κ.fb _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem matrix_linear_eq_lem_11320 (h : MatrixLinearNs1196 e a φ x G) {φ₀} (u : CoreArithmeticNs3762.Lift a φ₀) : CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; CoreArithmeticNs3984.witt_subspace_prop_lem_278 e κ.k ha v u P l w
theorem ideal_eq_lem_368 (h : MatrixLinearNs1196 e a φ x G) : coreArithmeticDef_382 p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha v) A φ x P l).2 G w).1
theorem matrix_linear_eq_of_ideal_lem_60 (h : MatrixLinearNs1196 e a φ x G) (h' : MatrixLinearNs1196 e a φ x' G') (t : IsIdealEqPred28 a (Ideal.span {(p : A)}) x x' Y) : ConvexMeasureCellNs6 φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.matrix_linear_eq_lem_11320 ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d α) (o : Over a b η g α)
include hb c h o
theorem matrix_linear_eq_lem_13480 (u : MatrixLinearNs1196 e a φ x G) (v : MatrixLinearNs1196 e b φ (x.comp η) G') : ConvexMeasureCellNs6 φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.val_fld_2590.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.matrix_linear_eq_lem_11320 ha P l u w
  have := κ.polynomial_rings_eq_of_mvpoly_poly_lem_4 ha (κ.matrix_eq_lem_36 P) t.1 hb o (ideal_le_lem_14 t) (by
    have := ideal_le_lem_14 t'; rwa [show (x.comp η).comp (e.complex_analytic_eq_lem_4 b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem matrix_linear_iff_lem_94 : IsIdealExistsPred74 a φ G x (k * g.1.map x) ↔ IsIdealExistsPred74 b φ G (x.comp η) k := by
  have u := polynomial_rings_prop_lem_392 (matrix_linear_eq_lem_2590 o) x
  have f := IsCoreArithmeticEqPred1214 (matrix_linear_eq_lem_9084 o) x
  have i := mul_nonsing_inv_cancel_right _ k (det_eq_of_matrix_lem_126 u)
  simp only [matrix_linear_iff_lem_1092]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ linear_recurrence_eq_lem_954 r (linear_recurrence_eq_lem_872 u), linear_recurrence_eq_of_det_lem_2 f (det_eq_of_matrix_lem_126 u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨linear_recurrence_eq_lem_954 r u, matrix_linear_le_lem_816 s f, ?_⟩⟩
  · exact (κ.matrix_linear_exists_lem_1400 hb P l _).imp fun _ v => ⟨v, i ▸ matrix_det_eq_zero_lem_2 (matrix_eq_lem_2070 (κ.matrix_linear_eq_lem_13480 ha P l hb c h o t v) (det_eq_of_matrix_lem_126 u)) z⟩
  · exact (κ.matrix_linear_exists_lem_1400 ha P l _).imp fun _ v => ⟨v, matrix_det_eq_zero_lem_2 (κ.matrix_linear_eq_lem_13480 ha P l hb c h o v t) z⟩
theorem matrix_det_mem_lem_8 (u : IsIdealExistsPred74 a φ G x k) : IsIdealExistsPred74 b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.matrix_linear_iff_lem_94 ha P l hb c h o).1 (by rwa [mul_assoc, matrix_linear_eq_lem_2140, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem matrix_linear_eq_lem_128 : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  obtain ⟨φ', l'⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e hb
  have P : MatrixLinearNs1720 p a.R := ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : CoreArithmeticNs1920 e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e hb l').measurableDef_2 _ _ a.tendsto_eq_lem_400 m η (fun i => η (b.t i) + p * (1 : CoreArithmeticNs1920 e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.artin_galois_prop_lem_1510 ha (x := .id _) (κ.matrix_eq_lem_36 P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := CoreArithmeticNs3984.polynomial_rings_eq_lem_4466 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.matrix_linear_eq_zero_of_norm_lem_2.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.complex_analytic_eq_lem_4 a φ).t i) - RingHom.id _ ((e.complex_analytic_eq_lem_4 a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v core_arithmetic_eq_lem_15176 using this
  refine val_mem_lem_76 ((Ideal.span_singleton_le_iff_mem _).2 (CoreArithmeticNs2402.matrix_linear_eq_lem_128 P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (core_arithmetic_eq_lem_15176 i j))).symm
theorem schemes_curves_eq_lem_2204 {x x' : a.R →+* e.w.V} (m : TensorLiouvilleNs16 (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha
  obtain ⟨ϖ, w, tensorPower, m⟩ := matrix_linear_le_of_mvpoly_poly_lem_30 m
  have P := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := ideal_exists_lem_86 e.toLoc P.1.ne_zero w
    exact ((CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l).measurableDef_2 _ _ (CoreArithmeticNs3984.witt_subspace_le_lem_1314 P.2 ((Ideal.span_singleton_le_iff_mem _).2 tensorPower) t) tensorPower x _ fun i => m _).unique
      ⟨witt_subspace_eq_lem_886, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := ideal_exists_lem_86 e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.matrix_linear_eq_lem_128 ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := CoreArithmeticNs3984.polynomial_rings_eq_lem_4466 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) tensorPower m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem matrix_linear_exists_lem_774 {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.val_mem_lem.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.val_mem_lem.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((IsMatrixLinearLePred76 _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p _ _ a.t ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ a.measurableDef_2 _ _ κ.matrix_linear_eq_lem_7568.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : TensorLiouvilleNs16 (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.artin_galois_prop_lem_1510 ha (x := y) (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568) hb o (y := x₀) fun f => κ.val_mem_lem.le (by
    have := witt_subspace_eq_lem_3536 (ideal_le_lem_84 m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.schemes_curves_eq_lem_2204 ha hb o (matrixDerivCoeffDef_2 m (matrix_det_deriv_eq_lem_10 s _ κ.val_mem_lem.ge)) (by rw [h, ← t]; rfl)⟩
end WittSubspaceNs754
theorem matrix_linear_eq_lem_3976 (k : PolynomialRingsNs1928 WittSubspaceNs754) : IsIdealCoprimeIffPred2 := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.matrix_linear_iff_lem_94 ha P l hb c h o, fun _ _ _ _ P m => κ.matrix_linear_eq_lem_10246 ha P m hb o⟩

end PureShimura.CoreArithmeticNs1734.X
