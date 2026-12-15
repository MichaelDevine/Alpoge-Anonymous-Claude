import Proofs.PolynomialRings.PMatrixLinear1556
import Proofs.CoreArithmetic.PMatrixLinearNs730

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 IsLocalRing Matrix
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem sum_le_lem_1482 (h : PolynomialRingsLemmasNs K L N) (l : N ≤ N') : PolynomialRingsLemmasNs K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem mvpoly_poly_supp_mem_lem_66 (h : PolynomialRingsLemmasNs K L N) : PolynomialRingsLemmasNs (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem val_iff_lem_228 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem artin_galois_prop_lem_186 {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : CombinatoricsGraphNs72 K L (w.comap e.toRingHom) p π t) :
    CombinatoricsGraphNs72 (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (val_iff_lem_228 e _ _).1 (a y k ((TensorLiouvilleNs16.T.val_iff_lem_178 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (TensorLiouvilleNs16.T.val_iff_lem_178 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((TensorLiouvilleNs16.T.val_iff_lem_178 w _ _).2 (by simpa using l))
theorem val_mem_lem_40 {π : Ω} (h : ArtinGaloisNs1148 K (w.comap e.toRingHom) π) : ArtinGaloisNs1148 (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (TensorLiouvilleNs16.T.val_iff_lem_178 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (val_iff_lem_228 e _ _).1 (h.2.2.2.1 y k ((TensorLiouvilleNs16.T.val_iff_lem_178 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem polynomial_rings_eq_of_matrix_lem_20 {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (mvpoly_poly_val_lt_lem_4 x n) y).ne h, by_contra fun n => (small (mvpoly_poly_val_lt_lem_4 y n) x).ne (mul_comm a b ▸ h)⟩
theorem polynomial_rings_eq_lem_18 {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (mvpoly_poly_tot_deg_iff_lem_10.1 x).1 b ▸ mul_mem (mvpoly_poly_tot_deg_iff_lem_10.1 x).2.2 h
def derivCoeffDef_6 {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem deriv_coeff_eq_lem_34 {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : derivCoeffDef_6 Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[AlgebraicNumbers] T.R} {P Q : IntermediateField ℚ ℂ → AlgebraicNumbers → Prop} {f : T.R}
theorem artin_galois_eq_lem_3856 (h : MatrixLinearNs1324 V P) (k : ∀ K π, P K π → Q K π) : MatrixLinearNs1324 V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem artin_galois_eq_lem_1716 (h : MatrixLinearNs1324 V P) (k : MatrixLinearNs1324 V Q) : MatrixLinearNs1324 V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem matrixLinearDef_1624 (G : ArtinGaloisNs636 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.polynomial_rings_eq_zero_of_inj_lem_4.1
abbrev ex (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) := T.ext Φ.toRingEquiv
theorem artin_galois_eq_lem_9816 (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := matrix_linear_eq_lem_8470 _ f
theorem artin_galois_iff_lem_634 (a : AlgebraicNumbers) : ex Φ (combinatoricsGraphDef_36 T a) = combinatoricsGraphDef_36 T a := (artin_galois_eq_lem_9816 _).trans (congrArg _ (Φ.commutes a))
theorem val_iff_lem_326 : T.ι f ∈ matrixLinearDef_962 Φ w ↔ T.ι (Φ f) ∈ w := artin_galois_eq_lem_9816 (Φ := Φ) f ▸ Iff.rfl
theorem val_iff_lem_276 : (matrixLinearDef_962 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := artin_galois_eq_lem_9816 (Φ := Φ) f ▸ TensorLiouvilleNs16.T.val_iff_lem_178 w _ _
theorem artin_galois_mem_lem_528 : matrixLinearDef_962 Φ.symm (matrixLinearDef_962 Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (artin_galois_eq_lem_9816 f)).trans ((artin_galois_eq_lem_9816 _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem artin_galois_prop_of_mvpoly_poly_lem_394 (K) (u : Set T.R) : (SchemesCurvesNs922 T K u).map (ex Φ).toRingHom = SchemesCurvesNs922 T K (Φ '' u) := by
  rw [SchemesCurvesNs922, SchemesCurvesNs922, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => artin_galois_eq_lem_9816 f))
  rintro _ ⟨a, -, rfl⟩
  exact artin_galois_iff_lem_634 a
theorem artin_galois_mem_lem_542 {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ SchemesCurvesNs922 T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem artin_galois_eq_lem_8702 (h : PolynomialRingsNs1260 s g Φ) : PolynomialRingsNs1260 s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.polynomialRingsDef_124, smul_inv_smul, smul_inv_smul]
theorem norm_le_lem_766 : PolynomialRingsNs1260 1 (1 : T.G) .refl := fun x f => by simp
theorem core_arithmetic_eq_lem_25726 (h : PolynomialRingsNs1260 s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.polynomial_rings_exists_lem m'.Γ) : T.ρ γ (Φ f) = Φ f := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
  rw [artin_galois_eq_lem_146, h, h, ← T.matrix_linear_eq_lem_3452 (g * γ * g⁻¹), a _ k, T.polynomialRingsDef_124, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem val_lt_lem_216 (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem val_lt_lem_210 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.coreArithmeticDef_62 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := TensorLiouvilleNs16.T.polynomial_rings_prop_lem_22 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.artin_galois_mem_lem_456 h a a.2
  have : m.coreArithmeticDef_62 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem val_exists_lem_30 (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.matrix_linear_mem_lem_1776 i s x).trans (by rw [pow_one])
theorem val_exists_lem_138 {x : T.X} (h : m.ArtinGaloisNs1088 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.deg_lt_fld_2.1.ne ((map_zero _).symm.trans (m.deg_lt_fld_2.2 _ hc)))
  rw [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (polynomial_rings_eq_of_matrix_lem_20 (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem val_exists_lem_40 (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (complexAnalyticDef_2 m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.polynomial_rings_prop_of_mvpoly_poly_lem_412
  exact ⟨c, hc, (artin_galois_eq_lem_7100 G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.tensor_liouville_prop_lem_2 (a := ⟨_, m.matrix_linear_mem_lem_1684 V c⟩) fun n => (val_lt_lem_210 h n).ne k)⟩
theorem artin_galois_exists_lem_220 (u : m.PolynomialRingsNs106 V w) {a : AlgebraicNumbers} (h : V.valuation a.1 = 1) : w.valuation (combinatoricsGraphDef_36 T a) = 1 :=
  (witt_subspace_le_of_fin_place_ideal_lem_2 ((u.IsAbelianHeightsLePred24 a).2 (mvpoly_poly_tot_deg_iff_lem_10.1 h).2.1)).eq_of_not_lt (mt (u.val_iff_lem_138 a).1 h.not_lt)

theorem sum_eq_zero_lem_174 : combinatoricsGraphDef_36 T 0 = 0 := by simp only [combinatoricsGraphDef_36, map_zero]
theorem val_lt_lem_92 : combinatoricsGraphDef_36 T 1 = 1 := by simp only [combinatoricsGraphDef_36, map_one]
theorem mvpolyPolySumDef_2 (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) : w.valuation p < 1 := by simpa using (u.val_iff_lem_138 p).2 (by simpa using matrixLinearDef_1624 G)
theorem val_iff_of_mvpoly_poly_lem_16 (ge : PolynomialRingsNs1888) (G : ArtinGaloisNs636 m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : MatrixLinearNs1568 m)
    (c : ∀ a (b : AlgebraicNumbers), V.valuation b.1 < 1 → a.1 = algebraMap AlgebraicNumbers T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (zmodZmodDef_140 m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.coreArithmeticDef_62 V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => mvpoly_poly_val_iff_lem_6 _
  have sp : m.coreArithmeticDef_62 V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (zmodZmodDef_140 m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (zmodZmodDef_140 m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem matrix_linear_prop_of_matrix_lem (ge : PolynomialRingsNs1888) (ja : MvpolyPolyMatrixStruct36) (le : CoreArithmeticNs2850) (can : T.IsCompactAbsExistsPred2) (G : ArtinGaloisNs636 m V p) (G' : ArtinGaloisNs636 m' V p) (cp : m.IsDiffMatrixExistsPred6 V) (l : primeDef_258 m' m g ≤ p + 1)
    (b : PolynomialRingsNs1260 s g Φ) {a : AlgebraicNumbers} (ha : a.1 = s.1) (u : m'.PolynomialRingsNs106 V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (combinatoricsGraphDef_36 T a * d ^ T.k) = 1 ∧ MatrixLinearNs1324 V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) ∧ CombinatoricsGraphNs72 (SchemesCurvesNs922 T K (.range m'.z))
        (SchemesCurvesNs922 T K (.range m'.z ∪ submoduleDef_176 m Φ)) w p (combinatoricsGraphDef_36 T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := val_exists_lem_40 G' u
  obtain ⟨Θ, θ⟩ := mvpolyPolyDef_720 T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.core_arithmetic_le_lem_2526 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.IsAbelianHeightsLePred24 c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (artin_galois_eq_lem_7100 G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (artin_galois_eq_lem_7100 G ψ hψ).1 c hc k
  have j : ∀ {m : T.MatrixLinearNs1644} (G : ArtinGaloisNs636 m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, combinatorics_graph_mem_lem_292 G c I⟩) = 1 →
      w.valuation (ψ ⟨_, schemes_curves_mem_lem_16 G I⟩) = 1 := fun {m} G ψ c I h e => (polynomial_rings_eq_of_matrix_lem_20 (h (⟨_, m.matrix_linear_mem_lem_1684 V c⟩ * zmodZmodDef_140 m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can norm_le_lem_766 b rfl ha I' I (derivCoeffDef_6 Θ θ.c0) (Matrix.ext fun i j => by
    simp [deriv_coeff_eq_lem_34, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [val_lt_lem_92, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[AlgebraicNumbers] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have artin_galois_eq_lem_276 : ∀ i (a : m'.A V ⊤), derivCoeffDef_6 Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact polynomial_rings_eq_lem_18 (a := T.ι (complexAnalyticDef_2 m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [deriv_coeff_eq_lem_34, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, artin_galois_eq_lem_3856 (le.2 T m' V p G' _ (val_lt_lem_216 (m' := m) g) (submoduleDef_176 m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact core_arithmetic_eq_lem_25726 b q (m.core_arithmetic_mem_lem_118 i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := abelian_heights_lt_lem_46 T.Ω _ _ w _ p G.1 (sum_le_lem_1482 d l) (q w u).1 (mvpolyPolySumDef_2 G' u) _ (derivCoeffDef_6 Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [deriv_coeff_eq_lem_34, θ.cs, coeff_C], artin_galois_mem_lem_542 (.inr ⟨I i, rfl⟩), h1 _, fun y core_arithmetic_le_lem_1694 y2 => by
      obtain ⟨a, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (q w u).2 y core_arithmetic_le_lem_1694 y2
      have := artin_galois_eq_lem_276 i a
      rw [← polynomial_rings_eq_lem_4406, Derivation.leibniz] at this
      exact polynomial_rings_eq_lem_18 (u.tensor_liouville_prop_lem_2 mvpoly_poly_eq_lem_1986) (by simpa using sub_mem this (mul_mem y2 (artin_galois_eq_lem_276 i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, matrix_linear_le_lem_238⟩, matrix_linear_le_lem_1950⟩ := H' e
  exact ⟨fun a => ⟨val_iff_lem_326.2 (hψ a), val_iff_lem_276.trans (val_iff_of_mvpoly_poly_lem_16 ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.val_iff_lem_138 c).2 l) matrix_linear_le_lem_1950 a)⟩, r1, r2, I b, matrix_linear_le_lem_238⟩

theorem matrix_linear_eq_lem_220 (matrixLinearDef_1292 : IsFinrankEqPred26) (matrixDef_726 : cardSumZmodDef) (ge : PolynomialRingsNs1888) (ja : MvpolyPolyMatrixStruct36) (le : CoreArithmeticNs2850) : IsArtinGaloisEqPred1272 := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := artin_galois_eq_lem_8702 b
  have core_arithmetic_eq_zero_lem_780 : ∀ {P}, MatrixLinearNs1324 V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (matrixLinearDef_1624 G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have schemesCurvesDef_666 : ∀ {w}, m'.PolynomialRingsNs106 V w → ∀ (c : AlgebraicNumbers) d, w.valuation (combinatoricsGraphDef_36 T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (combinatoricsGraphDef_36 T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := artin_galois_exists_lem_220 u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [combinatoricsGraphDef_36, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((matrixDef_726 T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (matrixDef_726 T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [sum_eq_zero_lem_174]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (matrixLinearDef_1292 T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : combinatoricsGraphDef_36 T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap AlgebraicNumbers T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / combinatoricsGraphDef_36 T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, val_exists_lem_30, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := matrix_linear_prop_of_matrix_lem ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ val_iff_lem_160 ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := core_arithmetic_eq_zero_lem_780 d2
    exact (schemesCurvesDef_666 u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := matrix_linear_prop_of_matrix_lem ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (witt_subspace_le_of_fin_place_ideal_lem_2 (u.int (int i))).eq_of_not_lt (by rw [val_iff_lem_276, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((schemesCurvesDef_666 u 1 d d1).symm.trans (by rw [val_lt_lem_92, map_one]))
    refine ⟨(core_arithmetic_eq_zero_lem_780 d2).elim fun _ ⟨_, a⟩ => artin_galois_mem_lem_528 (Φ := Φ) (w := w) ▸ (a.2 d3).1, artin_galois_eq_lem_3856 d2 fun K π a => ?_⟩
    have := artin_galois_prop_lem_186 (ex Φ) (a.2 d3).2
    simp only [artin_galois_prop_of_mvpoly_poly_lem_394, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, artin_galois_eq_lem_9816, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := val_exists_lem_138 h.1
  obtain ⟨N, hN⟩ := ((matrixDef_726 T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.matrix_linear_mem_lem_264 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.artin_galois_mem_lem_456 h.2.1) (((matrixDef_726 T m' V p G').2.1
    (algebraMap AlgebraicNumbers T.R (p : AlgebraicNumbers)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine val_iff_lem_160 ((map_pow _ _ N).trans_le (hN w u (mvpoly_poly_val_lt_lem_4 (u.int (int i)) fun e => H ⟨matrixLinearDef_962 Φ.symm w, ?_, i, ?_⟩)))
      · exact (artin_galois_mem_lem_528 (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (witt_subspace_le_of_fin_place_ideal_lem_2 (val_iff_lem_326.2 (u.int (int i)))).eq_of_not_lt (mt val_iff_lem_276.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (matrixLinearDef_1624 G)

end PureShimura.SchemesCurvesNs.P
