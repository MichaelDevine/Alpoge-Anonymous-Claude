import Proofs.CoreArithmetic.YPolynomialRings1002
import Proofs.MatrixLinear.YMatrixEq292

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 (WittSubspaceNs754 witt_subspace_eq_of_ideal_lem_12 witt_subspace_eq_lem_2896 ideal_le_lem_10 ideal_eq_of_prime_lem_26 witt_subspace_eq_lem_834 witt_subspace_exists_lem_64)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p M N L L' : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {y y' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ}
  {u u' v v' κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : ComplexAnalyticNs64 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem polynomial_rings_prop_lem_528 (h3 : 3 < p) (l : 3 ∣ L) {c : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {η g x E} (o : CoreArithmeticNs3762.Over a c η g 1) (h : a.ArtinGaloisNs2186 x y E) :
    c.ArtinGaloisNs2186 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, matrix_mem_lem_142, Matrix.mul_one, ← matrix_linear_eq_lem_11686 h3 l h h1] at q
  rwa [matrix_linear_ne_zero_lem_240, q] at h2
theorem core_arithmetic_eq_lem_482 : e.w.IsValLtPred4 e.v.σ := fun x m => e.toLoc.core_arithmetic_le_lem_36.2 ((e.v.fr x).2 ((e.matrixDetDef_36 x).1 m))
variable (τ' ι u) in
structure CombinatoricsGraphNs618 : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', CoreArithmeticNs740 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', CoreArithmeticNs3762.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.ArtinGaloisNs2186 x y E → CoreArithmeticNs740 𝒞 y y' v e.v.σ → IsNormLePred52 L v u → ∃ E', b.ArtinGaloisNs2186 ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.ArtinGaloisNs2186 z y E ∧ c.ArtinGaloisNs2186 (τ'.comp z) y' E'
theorem matrix_eq_lem_160 (g : CoreArithmeticNs1920 e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem matrix_abs_mem_lem_2 (b h : CoreArithmeticNs1920 e.s.N e.K) : (e.mvpolyPolyMvpolyDef_246 b N h).map e.σ = e.mvpolyPolyMvpolyDef_246 (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.mvpolyPolyMvpolyDef_246, Loc.mvpolyPolyMvpolyDef_246, Matrix.map_mul, ih]
theorem abs_mem_lem_262 {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : CoreArithmeticNs1920 e.s.N e.K} (h : g ∈ MatrixLinearNs1452.G e.H Λ S) : g.map e.σ ∈ MatrixLinearNs1452.G e.H Λ S :=
  polynomialRingsDef_1002 two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.artinGaloisDef_1360 ⟨a, h⟩).2]) le_rfl h
theorem polynomial_rings_eq_lem_3428 {Λ b h G} (w : e.CoreArithmeticNs2910 Λ b h G) : e.CoreArithmeticNs2910 Λ (b.map e.σ) (h.map e.σ) (G.map e.artinGaloisDef_1360) := ⟨abs_mem_lem_262 (.inl rfl) w.1, prime_eventually_lem_4 w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, matrix_eq_lem_392, map_natCast] at this
  exact this⟩
theorem polynomial_rings_eq_lem_222 {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : CoreArithmeticNs1734.MatrixLinearNs100 e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem polynomial_rings_prop_of_bij_lem_2 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (bij : Function.Bijective e.artinGaloisDef_1360) {r : PolynomialRingsNs1660 e.toLoc} {Λ b h h' G G' Γ} (o : IsCoreArithmeticExistsPred56 e.toLoc r Λ N b h h' G G' Γ) :
    IsCoreArithmeticExistsPred56 e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.artinGaloisDef_1360)) (G'.map (MvPowerSeries.map e.artinGaloisDef_1360))
      (Γ.map (MvPowerSeries.map e.artinGaloisDef_1360)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩, n, n'⟩ := o
  have c := core_arithmetic_le_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  generalize hs : MvPowerSeries.map e.artinGaloisDef_1360 = s at c ⊢
  have polynomialRingsDef_1172 : ∀ g : CoreArithmeticNs1920 e.s.N e.W, (g.map e.artinGaloisDef_1360).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.artinGaloisDef_1360 (g i j)).symm
  have hh : ∀ {G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)}, (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ (G.map s) → (p : MatrixLinearNs1250 1 e.W) ∣ artin_galois_exists_of_poly_lem e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show artin_galois_exists_of_poly_lem e.H e.μ (G.map s) = s (artin_galois_exists_of_poly_lem e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.artinGaloisDef_1360 f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), IsArtinGaloisNeZeroPred6 e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨polynomial_rings_prop_lem_392 (a2 k m).1 s, by rw [← prod_eq_lem_6 e.artinGaloisDef_1360, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.artinGaloisDef_1360, polynomial_rings_eq_lem_3428 w, polynomial_rings_eq_lem_3428 w', ?_, ⟨⟨prime_eventually_lem_4 pr.wn.1 _, prime_eventually_lem_4 pr.wn.2 _⟩, core_arithmetic_eq_lem_1586 pr.up _, wittSubspaceDef_846 pr.polynomialRingsDef_124 _ rfl⟩,
    ⟨g₀.map e.artinGaloisDef_1360, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, linear_recurrence_eq_lem_474], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, matrix_eq_lem_392, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [polynomialRingsDef_1172, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [polynomialRingsDef_1172, ← linear_recurrence_eq_lem_474 s, ← Matrix.map_mul, ← Matrix.map_mul, polynomial_rings_le_lem_1128, Matrix.map_mul (L := _ * _)]
  · rw [polynomial_rings_le_lem_1056, polynomialRingsDef_1172, complexAnalyticDef_6 s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (a2 β (by simp)).1 _))]
  · rw [polynomialRingsDef_1172, ← Matrix.map_mul, polynomial_rings_exists_lem_148, Matrix.map_mul]
  · rw [polynomialRingsDef_1172, a7, Matrix.map_mul]
section
variable (K : WittSubspaceNs754 p e.H e.μ ⊤) (T : CombinatoricsGraphNs618 u τ' ι)
include T
theorem CombinatoricsGraphNs618.IsMatrixLinearLePred (φ φ' i) : IsSumEqPred30 e.H (e.complex_analytic_eq_lem_4 a φ) (e.complex_analytic_eq_lem_4 b φ') (a.d i) (.id _) ι.toRingHom (1 : CoreArithmeticNs1920 _ _)⁻¹ := by
  rw [IsSumEqPred30, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : CoreArithmeticNs1920 _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem CombinatoricsGraphNs618.polynomial_rings_eq_lem_72 (P : MatrixLinearNs1720 p A) {x x' Y} (h : IsIdealEqPred28 a (Ideal.span {(p : A)}) x x' Y) :
    IsIdealEqPred28 b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := witt_subspace_exists_lem_64 e T.m.1
  obtain ⟨φ', l'⟩ := witt_subspace_exists_lem_64 e T.m.2
  have := pull K (witt_subspace_eq_lem_834 e T.m.1 l) K (witt_subspace_eq_lem_834 e T.m.2 l') linear_recurrence_eq_lem_854 (T.IsMatrixLinearLePred φ φ') (ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [prod_eq_lem_6, prod_eq_lem_6, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact witt_subspace_eq_lem_2896 this _ _
theorem CombinatoricsGraphNs618.lin_indep_exists_lem (P : MatrixLinearNs1720 p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : IsIdealExistsPred74 a φ G x k) : IsIdealExistsPred74 b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : CoreArithmeticNs3762.Lift b φ' := fun f => by
    have := ideal_le_lem_10 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := witt_subspace_eq_lem_834 e T.m.1 l₀
  have := core_arithmetic_prop_lem_1152 K o K (witt_subspace_eq_lem_834 e T.m.2 l') linear_recurrence_eq_lem_854 (T.IsMatrixLinearLePred φ₀ φ') CoreArithmeticNs3984.witt_subspace_eq_lem_3268 ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.mvpoly_poly_eq_lem (witt_subspace_eq_lem_834 e T.m.2 l') (ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [prod_eq_lem_6, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [prod_eq_lem_6, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : ArtinGaloisNs636 e e.v.σ τ')
include G
theorem polynomial_rings_exists_lem_236 : τ'.comp e.ι = e.ι.comp e.artinGaloisDef_1360 := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem polynomial_rings_eq_lem_1060 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (K : WittSubspaceNs754 p e.H e.μ ⊤) (T : CombinatoricsGraphNs618 u τ' ι) {r : PolynomialRingsNs1660 e.toLoc} {P : ArtinGaloisNs1088 e} {h F f k} (m : CoreArithmeticNs740 𝒞 P.y y' u e.v.σ)
    (polynomialRingsDef_192 : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (t : IsIdealPrimeValExistsPred2 a r P h F f k) : ∃ Q : ArtinGaloisNs1088 e, Q.a = u * P.a ∧ CoreArithmeticNs3204 e.v.σ P Q ∧ IsIdealPrimeValExistsPred2 b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.artinGaloisDef_1360)) (((MvPowerSeries.map e.artinGaloisDef_1360).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.artinGaloisDef_1360)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, polynomial_rings_eq_of_matrix_lem_166, z, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := T.on _ _ _ _ _ o m artin_galois_eq_lem_6518
  obtain ⟨det_eq_lem_170, w, m, l⟩ := m
  have z := mvpolyPolyIdealDef_138 p 1 _ _ combinatorics_graph_prop_lem_2 r.tensorPower.1.1 r.tensorPower.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, matrix_linear_exists_lem_586 (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) polynomial_rings_eq_of_matrix_lem_166
    (by rw [← q]; exact matrix_eq_lem_1000) polynomialRingsDef_192 matrix_linear_le_lem_2040, matrix_linear_exists_lem_586 polynomial_rings_eq_of_matrix_lem_166 matrix_eq_lem_1000 (matrix_mem_lem_130 det_eq_lem_170 polynomialRingsDef_192) polynomial_rings_le_lem_1078, fun f => G.co _,
    y', w, u, _, m, l, matrix_eq_lem_1000⟩, T.lin_indep_exists_lem K z.2.2.1 (z.2.1 _ r.tensorPower.1) ⟨φ₀, l₀, core_arithmetic_eq_lem_11632 t _ (core_arithmetic_le_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, polynomial_rings_exists_lem_236 G] at o'
  · rw [matrix_eq_lem_160, Matrix.map_mul]; rfl
include h3
theorem polynomial_rings_exists_of_coprime_lem_2 (c : M.Coprime p) {a : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} (matrix_eq_lem_2602 : a ∈ e.𝒜 _) (m : CoreArithmeticNs740 𝒞 y y' u e.v.σ) :
    ∃ (b : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), CombinatoricsGraphNs618 u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, coreArithmeticDef_2492, ι, ⟨c₀, polynomial_rings_eq_of_matrix_lem_166, j, s, s'⟩, t⟩ := e.val_fld_2590.core_arithmetic_prop_lem_2488 _ τ' _ _ _ w (.inl core_arithmetic_eq_lem_482) G.co h a matrix_eq_lem_2602
  have c' := (matrix_linear_eq_lem_12938 h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨matrix_eq_lem_2602, coreArithmeticDef_2492⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.val_fld_2590.iso _ a matrix_eq_lem_2602 b coreArithmeticDef_2492 c₀ polynomial_rings_eq_of_matrix_lem_166 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (combinatorics_graph_eq_of_coprime_lem_2 m' c' (core_arithmetic_dvd_lem_168 (l' _ m' c') (core_arithmetic_dvd_lem_168 q (matrix_eq_lem_450 (l _ m' c')))))
  have matrix_linear_le_lem_2040 := polynomial_rings_prop_lem_528 h3 (Dvd.intro M rfl) s'.2 o
  have polynomial_rings_le_lem_1078 := polynomial_rings_prop_lem_528 h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, prod_eq_lem_6, prod_eq_lem_6, Matrix.one_mul] at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  exact ⟨E', o', c₀, polynomial_rings_eq_of_matrix_lem_166, _, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩
variable (fn : IsZetaLseriesExistsPred2) (mkPlacedTensor : IsMatrixLinearEqPred1402) (c : M.Coprime p) {a a' b b' : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : CombinatoricsGraphNs618 u τ' ι) (T' : CombinatoricsGraphNs618 u' τ' ι') (h_mem_hyp_2852 : κ ∈ matrix_linear_exists_lem_1216 D p 3)
include fn mkPlacedTensor
theorem polynomial_rings_prop_lem_1350 (o : AbsVariant e N α y) (m : CoreArithmeticNs740 𝒞 y z v e.v.σ) (m' : CoreArithmeticNs740 𝒞 (mvpoly_poly_eq_lem_4 α y) z' v' e.v.σ) (q : matrix_linear_prop_lem_860 p β * v = v' * matrix_linear_prop_lem_860 p α) :
    AbsVariant e N β z := by
  obtain ⟨d, β₀, h_step_hyp_33922, θ, h, c, k, k', rfl, t, h_step_hyp_15832, s, s', q'⟩ := o
  obtain ⟨w, submodule_eq_lem_196⟩ := (e.prod_mem_of_submodule_lem_12.fix _ (.inl core_arithmetic_eq_lem_482)).2
  obtain ⟨W, core_arithmetic_exists_lem_766, l⟩ := G.matrixLinearDef_800 _ _ _ submodule_eq_lem_196
  have coreArithmeticDef_1512 : CoreArithmeticNs740 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨core_arithmetic_exists_lem_766, w, submodule_eq_lem_196, l⟩
  have f := (matrix_linear_prop_lem_304 t).mul ((matrix_linear_prop_lem_304 e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274).pow N)
  rw [← core_arithmetic_eq_lem_9512, q', core_arithmetic_eq_lem_9512, submodule_eq_zero_lem_42 e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := core_arithmetic_exists_lem_1144 h3 fn k coreArithmeticDef_1512 m
  obtain ⟨β₁', k₁', -, q₁'⟩ := core_arithmetic_exists_lem_1144 h3 fn k' coreArithmeticDef_1512 m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, h_step_hyp_15832, s, s', core_arithmetic_eq_lem_23236 (matrix_linear_exists_lem_978 h3 core_arithmetic_exists_lem_766.1 ?_)⟩
  rw [matrix_eq_lem_1392, matrix_eq_lem_1392 β₁', mul_assoc, mul_assoc, q₁, ← matrix_linear_eq_of_prime_lem_38 h3 mkPlacedTensor e.toCoreArithmeticNs3436 coreArithmeticDef_1512 f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← matrix_eq_lem_1392, ← matrix_eq_lem_1392, q']
include c T T' h_mem_hyp_2852
theorem polynomial_rings_exists_lem_20 {ξ val_fld_48 Γ} (o : AbsVariant e N α y) (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) : ∃ β z, AbsVariant e N β z ∧
    CoreArithmeticNs1322 e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp val_fld_48).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.matrix_linear_prop_of_mvpoly_poly_lem_16 h3 m0 c m₀ (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 s))
  obtain ⟨z', v', m', g2⟩ := G.matrix_linear_prop_of_mvpoly_poly_lem_16 h3 m0 c m₀' (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 s'))
  obtain ⟨β, h_eq_hyp_3810, rfl, w⟩ := core_arithmetic_exists_lem_1144 h3 fn k m m'
  obtain ⟨E₁, matrix_linear_le_lem_2040, c₁, polynomial_rings_eq_of_matrix_lem_166, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, polynomial_rings_le_lem_1078, c₂, mc', ζ', matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (combinatorics_graph_prop_lem_2 (p := p)).ne_zero)
  refine ⟨β, z, polynomial_rings_prop_lem_1350 h3 G fn mkPlacedTensor o m m' w, h_eq_hyp_3810, ?_, E₁, E₂, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, ?_⟩
  · have i := core_arithmetic_iff_lem_468.1 m.1.2.2
    have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 m₀.1.2.2) (matrix_linear_eq_lem_10978 i (matrix_eq_lem_450 g1))
    rw [mul_assoc, core_arithmetic_mem_lem_406 h3 m₀.1.1, core_arithmetic_mem_lem_1310 h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (matrix_linear_prop_lem_860 p β), ← core_arithmetic_mem_lem_406 h3 m.1.1, ← mul_assoc, w]
    exact core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_278 i (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_518 m'.1) g) (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 h_mem_hyp_2852) g2)))
      (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_518 (matrix_mem_lem_130 m₀'.1 h_mem_hyp_2852)) this)
  rw [G.sg c₁ polynomial_rings_eq_of_matrix_lem_166 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 matrix_linear_le_lem_238 m m' w r2 matrix_linear_le_lem_1950
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem polynomial_rings_prop_of_bij_lem (bij : Function.Bijective e.artinGaloisDef_1360) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.artinGaloisDef_1360) {x x' Γ}
    (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ) :
    ArtinGaloisNs2456 e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.artinGaloisDef_1360.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← polynomial_rings_eq_lem_222 (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ val_fld_48 Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := polynomial_rings_exists_lem_20 h3 G fn mkPlacedTensor c T T' h_mem_hyp_2852 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← polynomial_rings_eq_lem_222 (σ := σ) (by rw [polynomial_rings_exists_lem_236 G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.matrixDetDef_36 _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.matrixDetDef_36 _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn mkPlacedTensor c T T' h_mem_hyp_2852
theorem polynomial_rings_prop_lem_70 (fn : IsZetaLseriesExistsPred2) (mkPlacedTensor : IsMatrixLinearEqPred1402) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (grp : IsMatrixLinearExistsPred648) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred470) :
    IsCoreArithmeticExistsPred508 := fun D 𝒞 g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, K⟩ := CoreArithmeticNs3984.mvpolyPolyDef_32 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D 𝒞 g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, ⟨k', linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩, st⟩ mvpoly_poly_eq_lem_1628 IsZmodLePred10 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace core_arithmetic_eq_lem_4600 := fun P => (core_arithmetic_eq_lem_4600 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)
  have h3 := K.hp.2
  simp only [pow_one] at core_arithmetic_eq_lem_4600
  obtain ⟨τ', G⟩ := (deriv_zmod_eq_of_mvpoly_poly_lem_2 h3 fn grp).1
  have bij := (coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, polynomial_rings_prop_of_bij_lem_2 mvpolyPolyIdealDef_138 bij 𝔞.ok⟩, rfl, rfl, ⟨_, abs_mem_lem_262 (.inr rfl) linear_recurrence_eq_lem_486, IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 e.σ.toRingHom,
    ?_⟩, ⟨_, abs_mem_lem_262 (.inr rfl) linear_recurrence_eq_lem_844, IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_372 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (core_arithmetic_eq_lem_4600 P P' mvpoly_poly_eq_lem_1628).2.2.2.2 _ _ linear_recurrence_eq_lem_320
    rwa [Matrix.map_mul] at this
  · have := (core_arithmetic_eq_lem_4600 Q Q' IsZmodLePred10).2.2.2.2 _ _ core_arithmetic_le_of_matrix_zmod_lem
    rwa [Matrix.map_mul, matrix_abs_mem_lem_2] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, matrix_eq_lem_2602, ma', polynomialRingsDef_192, h_eq_hyp_6208, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o.1))
  obtain ⟨b, ι, T⟩ := polynomial_rings_exists_of_coprime_lem_2 h3 G (c.pow_left 2) matrix_eq_lem_2602 m
  obtain ⟨b', ι', T'⟩ := polynomial_rings_exists_of_coprime_lem_2 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, mvpolyPolyDef_950, t1⟩ := polynomial_rings_eq_lem_1060 G mvpolyPolyIdealDef_138 K T m polynomialRingsDef_192 t
  obtain ⟨Q₂, a2, core_arithmetic_eq_lem_9840, t2⟩ := polynomial_rings_eq_lem_1060 G mvpolyPolyIdealDef_138 K T' m' h_eq_hyp_6208 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := core_arithmetic_le_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  rw [matrix_abs_mem_lem_2, ← complexAnalyticDef_6 _ (abs_eq_lem_1032 q N)] at t2
  have ψ' := polynomial_rings_prop_of_bij_lem h3 G fn mkPlacedTensor (c.pow_left 2) T T' (matrix_mem_lem_130 h_eq_hyp_6208 (coprime_exists_lem_14 h3 polynomialRingsDef_192)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.polynomial_rings_eq_lem_72 K r.core_arithmetic_dvd_lem_44.1 fun φ => witt_subspace_eq_of_ideal_lem_12 s (ty φ) (ideal_le_lem_10 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, complexAnalyticDef_6 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.artinGaloisDef_1360), Matrix.map_mul (f := MvPowerSeries.map e.artinGaloisDef_1360),
    sum_iff_lem_76 (det_eq_of_matrix_lem_126 z), core_arithmetic_eq_lem_22916 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((core_arithmetic_eq_lem_4600 P P' mvpoly_poly_eq_lem_1628).1 _ _ mvpolyPolyDef_950).1 e1, ((core_arithmetic_eq_lem_4600 Q Q' IsZmodLePred10).1 _ _ core_arithmetic_eq_lem_9840).1 e2, T.m.2, T'.m.2, a1 ▸ matrix_mem_lem_130 m.1 polynomialRingsDef_192,
    a2 ▸ matrix_mem_lem_130 m'.1 h_eq_hyp_6208, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end PureShimura.CoreArithmeticNs1734.Y
