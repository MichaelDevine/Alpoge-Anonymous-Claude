import Proofs.MatrixLinear.ArtinGaloisNs1838MvpolyPolySupp
import Proofs.MatrixLinear.AMatrixLinearExists
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs2678
import Proofs.MatrixLinear.BMatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop}
  {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → Prop}
theorem abelianHeightsDef_230 (h : ∀ D C p [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), Top.IsMvpolyPolyMvpolyExistsPred18 D → 3 < p → Q e) : IsPrimePrimeExistsPred fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem schemes_curves_eq_lem_2998 (h : IsPrimePrimeExistsPred P) (k : IsPrimePrimeExistsPred fun e _ => ∀ c, P e c → Q e) : IsPrimePrimeExistsPred fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem core_arithmetic_le_lem_5074 (s : CoreArithmeticNs1734.PolynomialRingsNs1658) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : IsMatrixLinearPropPred30 P) : IsPrimePrimeExistsPred fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toPolynomialRingsNs1658).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (h : MatrixLinearStruct116 P) :
    IsMatrixLinearPropPred30 fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658)⟩

variable {p : ℕ}
theorem core_arithmetic_eq_lem_20546 (w : IsNcardAbsExistsPred22) (e : Loc p) : SchemesCurvesNs410 p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = polynomial_rings_eq_lem_4420 p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f mvpolyPolyDef_182 d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [mvpolyPolyDef_182.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem inj_eq_lem_368 (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem schemes_curves_dvd_lem_10 (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (inj_eq_lem_368 e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : SchemesCurvesNs794 p W m}
theorem witt_subspace_eq_zero_lem_8 (h : MatrixLinearNs1720 p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem schemes_curves_eq_lem_1380 (h : IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem schemes_curves_eq_lem_502 (h : MatrixLinearNs1720 p A) (m : (polynomial_rings_eq_lem_4420 p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (schemes_curves_eq_lem_1380 h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem computable_dvd_lem_2 (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem schemes_curves_dvd_lem_12 (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem abs_dvd_lem {f : A →+* B} (s : IsSaturated p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem inj_ne_lem_6 {f : A →+* B} (s : IsSaturated p f) (h : MatrixLinearNs1720 p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => witt_subspace_eq_zero_lem_8 h fun i => abs_dvd_lem s r i a (z ▸ dvd_zero _)
theorem ideal_eq_lem_392 (m : (polynomial_rings_eq_lem_4420 p A).IsMaximal) (n : polynomial_rings_eq_lem_4420 p B ≠ ⊤) (f : A →+* B) : IsSaturated p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem f)).ge (mem_span_singleton.2 h))
theorem SchemesCurvesNs418.comp {η : R →+* S} {θ : S →+* A} : SchemesCurvesNs418 p η → SchemesCurvesNs418 p θ → SchemesCurvesNs418 p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem schemes_curves_eq_lem_3090 : SchemesCurvesNs418 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem SchemesCurvesNs752.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : SchemesCurvesNs752 p φ ψ i) (b : SchemesCurvesNs752 p ψ χ k) : SchemesCurvesNs752 p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem SchemesCurvesNs752.self {φ ψ} {i : R →+* S} (a : SchemesCurvesNs752 p φ ψ i) : SchemesCurvesNs752 p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, schemes_curves_eq_lem_3090⟩
theorem SchemesCurvesNs752.IsAbsExistsPred10 {φ ψ} {i : R →+* S} (o : SchemesCurvesNs752 p φ φ (RingHom.id R)) (a : SchemesCurvesNs752 p φ ψ i) : IsSaturated p i := ideal_eq_lem_392 o.2.1 a.2.1.ne_top i
abbrev SchemesCurvesNs794.up (U : SchemesCurvesNs794 p W m) (i : U.S →+* B) (h : MatrixLinearNs1720 p B) (k : SchemesCurvesNs418 p i) : SchemesCurvesNs794 p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.measurableDef_2.comp k⟩
theorem MatrixLinearNs2814.polynomial_rings_eq_lem_6 : MatrixLinearNs2814 U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem MatrixLinearNs2814.comp {π π'} (a : MatrixLinearNs2814 U V π) (b : MatrixLinearNs2814 V T π') : MatrixLinearNs2814 U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem MatrixLinearNs2814.combinatoricsGraphDef_306 {π} (a : MatrixLinearNs2814 U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem SchemesCurvesNs794.CoreArithmeticNs3878.mono {𝒪 𝒪'} (h : U.CoreArithmeticNs3878 𝒪) (k : ∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → z ∈ 𝒪') : U.CoreArithmeticNs3878 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : SchemesCurvesNs410 p W)
include w
theorem artin_galois_le_lem_1608 (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) {𝒪} (h : U.CoreArithmeticNs3878 𝒪) {f g : U.S} (k : ∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 U.pad fun l => (sumZmodDef_10 p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem matrix_exists_lem_240 (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) {𝒪} (h : U.CoreArithmeticNs3878 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => artin_galois_le_lem_1608 w sumZmodDef_10 h fun z s o => congrFun₂ (k z s o) i j
theorem card_prod_le_lem_40 (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) {π π'} (a : MatrixLinearNs2814 U V π) (b : MatrixLinearNs2814 U V' π') : ∃ (T : SchemesCurvesNs794 p W m) (ρ : _) (ρ' : _), MatrixLinearNs2814 V T ρ ∧ MatrixLinearNs2814 V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := complexAnalyticDef_134 p _ _ V.S π' w.1 V'.pad ((sum_eq_lem_1098 p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.combinatoricsGraphDef_306 y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.combinatoricsGraphDef_306 i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem val_mem_lem (sum_eq_lem_1098 : IsAbsSumLePred38) (c : IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A) (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : SchemesCurvesNs794 p W m) (π : _) (z' : V.S →+* A), MatrixLinearNs2814 U V π ∧ V.AbelianHeightsNs490 ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := sum_eq_lem_1098 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ polynomial_rings_eq_lem_4420 p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (schemes_curves_eq_lem_1380 c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (polynomial_rings_eq_lem_4420 p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ PureShimura.SchemesCurvesNs588.matrix_linear_le_lem z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {g g' G G' G'' : CoreArithmeticNs1920 n A} {φ : A →+* A}
theorem polynomial_rings_exists_lem_10 (h : MatrixLinearNs34 H.L g) : IsArtinGaloisNeZeroPred6 H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem core_arithmetic_le_lem_1128 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem matrix_linear_eq_lem_7702 {x : R →+* A} {ψ} {z : A →+* B} (h : CoreArithmeticNs2796 p H a φ x G) (e : z.comp φ = ψ.comp z) : CoreArithmeticNs2796 p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := PureShimura.SchemesCurvesNs588.core_arithmetic_prop_of_ideal_lem_10 z (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem matrix_eq_lem_2914 {ψ} {z : A →+* B} (h : ConvexMeasureCellNs6 φ G G' g) (e : z.comp φ = ψ.comp z) : ConvexMeasureCellNs6 ψ (G.map z) (G'.map z) (g.map z) := by
  rw [ConvexMeasureCellNs6, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem matrix_eq_lem_252 (h : ConvexMeasureCellNs6 φ G G' g) (k : ConvexMeasureCellNs6 φ G' G'' g') : ConvexMeasureCellNs6 φ G G'' (g' * g) := by
  rw [ConvexMeasureCellNs6, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem matrix_eq_lem_2564 (u : IsUnit g) (h : ConvexMeasureCellNs6 φ G G' g) : ConvexMeasureCellNs6 φ G' G g⁻¹ := by
  rw [ConvexMeasureCellNs6, ← mul_nonsing_inv_cancel_right g G' (core_arithmetic_le_lem_1128 u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (core_arithmetic_le_lem_1128 u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem schemes_curves_eq_lem_1126 {d x y} (u : IsUnit g) (h : IsSumEqPred30 H a b d x y g) : IsSumEqPred30 H b a d y x g⁻¹ := by
  have e := PureShimura.SchemesCurvesNs588.ArtinGaloisNs2926.matrix_eq_zero_lem_228 d g⁻¹ g
  have i := nonsing_inv_mul _ (core_arithmetic_le_lem_1128 u)
  have j := mul_nonsing_inv _ (core_arithmetic_le_lem_1128 u)
  rw [i, show (1 : CoreArithmeticNs1920 n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold IsSumEqPred30 at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem schemes_curves_eq_lem_3642 (d : Fin n → A) : CoreArithmeticNs3732 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem schemes_curves_exists_lem_158 (u : IsUnit g) (f : CoreArithmeticNs3732 H μ g) (f' : CoreArithmeticNs3732 H μ G') (h : ConvexMeasureCellNs6 φ G G' g) : CoreArithmeticNs3732 H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (core_arithmetic_le_lem_1128 u), matrix_eq_lem_2564 u h]
  exact matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (det_eq_lem f (core_arithmetic_le_lem_1128 u)) φ) f') f
theorem abs_exists_lem_176 {S : Subring A} (h : g ∈ MatrixLinearNs1452.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem schemes_curves_eq_lem_3718 (f : A →+* B) (N : ℕ) (ν) : (cont_eq_lem_108 p H μ N ν A).map f = cont_eq_lem_108 p H μ N ν B := by
  rw [cont_eq_lem_108, diagonal_map (map_zero f)]; simp [cont_eq_lem_108]
theorem det_abs_le_lem_6 (f : A →+* B) : artin_galois_exists_of_poly_lem H μ (G.map f) = f (artin_galois_exists_of_poly_lem H μ G) := (f.map_det _).symm
theorem schemes_curves_eq_of_abs_lem_8 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : coreArithmeticDef_382 p H μ ⊤ G) (f : CoreArithmeticNs3732 H μ G) : IsUnit (artin_galois_exists_of_poly_lem H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := det_eq_lem (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (det_eq_of_matrix_lem_126 a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (det_eq_of_matrix_lem_126 a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [coeffDef_30, i.2]
end

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_eq_lem_114 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : mvpolyPolyDef_574 e (g * h) = mvpolyPolyDef_574 e g * mvpolyPolyDef_574 e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem artin_galois_eq_lem_8756 (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem submodule_eq_zero_lem_42 (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : mvpoly_poly_eq_lem_4 α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2
theorem schemes_curves_eq_zero_lem_78 (h : ArtinGaloisNs3002 D D d α) {x : IsPolynomialRingsEqPred490 D.n ℂ} (c : ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) : ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ coeff_deg_sum_mem_lem α *ᵥ x = 0 := fun y u => by
  have i := c _ ((core_arithmetic_eq_lem_25606 h).2.1.2 y u)
  have k : ∀ z, coeff_deg_sum_mem_lem α * ad D.L ℂ z = ad D.L ℂ (coeff_deg_sum_mem_lem α *ᵥ z) * coeff_deg_sum_mem_lem α := B.artin_galois_eq_lem_9362 (Rat.castHom ℂ) h.2.1.1
  have t : coeff_deg_sum_mem_lem α⁻¹ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α⁻¹ y) := funext fun i => by simp [coeff_deg_sum_mem_lem, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_10, mulVec, dotProduct]
  rw [PolynomialRingsNs280.artinGaloisDef_152, ← one_mulVec (mvpoly_poly_eq_lem_10 y), ← matrix_linear_eq_lem_3484 h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem schemes_curves_eq_lem_2610 (h : ArtinGaloisNs3002 D D d β) (u : IsDisjointExistsPred12 e.w D α) (v : IsDisjointExistsPred12 e.w D β) : IsDisjointExistsPred12 e.w D (α * β) := fun x c => by
  rw [matrix_eq_lem_2252, ← mulVec_mulVec]
  exact (v x c).trans (u _ (schemes_curves_eq_zero_lem_78 h c))
theorem schemes_curves_eq_lem_2820 (h : CoreArithmeticNs170 D p β) : IsDisjointExistsPred12 e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, ArtinGaloisNs3002 D D d β → ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (coeff_deg_sum_mem_lem β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, coeff_deg_sum_mem_lem β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show coeff_deg_sum_mem_lem β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, matrix_eq_lem_1966 h, one_mulVec] using k _ (core_arithmetic_eq_lem_25606 h) _ u⟩
theorem abs_eq_lem_482 (h : ArtinGaloisNs3002 D D d α) (u : IsDisjointExistsPred12 e.w D α) (N : ℕ) : ArtinGaloisNs3002 D D (d ^ N) (α ^ N) ∧ IsDisjointExistsPred12 e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨complex_analytic_ne_zero_lem_18, schemes_curves_eq_lem_2820 ⟨1, Nat.coprime_one_left p, complex_analytic_ne_zero_lem_18⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨complex_analytic_prop_lem_10 ih.1 h, schemes_curves_eq_lem_2610 h ih.2 u⟩
theorem schemes_curves_eq_lem_658 {β' τ h} (k : CoreArithmeticNs3762.WittSubspaceNs24 e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β D.y₀) = mvpoly_poly_eq_lem_4 β' D.y₀ := by
  rw [← core_arithmetic_eq_lem_9512, u, core_arithmetic_eq_lem_9512, submodule_eq_zero_lem_42 (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.2.1 x m, ih], k.2.1 x m]
theorem coprime_exists_lem_6 {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L) : AbsVariant e N α y → AbsVariant e N (submoduleDef_162 γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, submoduleDef_162 γ * β', τ, h, a, b, one_mul d ▸ complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem IsMatrixLinearMemPred30 {E₀ M} {a a' : CoreArithmeticNs3552 e (3 * M)} {ξ val_fld_48 Γ} (r : ArtinGaloisNs2632 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : AbsVariant e N α y)
    (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) : IsDisjointExistsPred12 e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ IsMeasurableAbsEqZeroPred2 e, ξ = e.ι.comp x ∧ val_fld_48 = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * cont_eq_lem_108 p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (MatrixLinearNs34 e.H.L ε ∧ CoreArithmeticNs3732 e.H e.μ ε ∧ ∀ G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 x G → ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (coeffDef_30 p e.H e.μ e.W) ε) ∧
      MatrixLinearNs34 e.H.L ε' ∧ CoreArithmeticNs3732 e.H e.μ ε' ∧ ∀ G, MatrixLinearNs1196 e a' e.artinGaloisDef_1360 x' G → ConvexMeasureCellNs6 e.artinGaloisDef_1360 G (coeffDef_30 p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩
  obtain ⟨x, ε, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := r M c a' m' β' val_fld_48 E' ⟨d, cd, hb'⟩ (schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ u')
  have k := abs_eq_lem_482 f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (matrix_linear_mem_lem_1272 u ?_), ⟨e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_8308⟩, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_360⟩
  · rw [← mul_one α, ← core_arithmetic_eq_lem_13728 hb, ← mul_assoc, core_arithmetic_le_lem_1704]
    exact schemes_curves_eq_lem_2610 (core_arithmetic_eq_lem_25606 hb) (schemes_curves_eq_lem_2610 (complex_analytic_prop_lem_10 polynomial_rings_le_lem_1078 k.1) (schemes_curves_eq_lem_2820 ⟨d, cd, hb'⟩) (schemes_curves_eq_lem_2610 k.1 q k.2)) (schemes_curves_eq_lem_2820 ⟨d, cd, core_arithmetic_eq_lem_25606 hb⟩)
  obtain ⟨t, rfl⟩ := abs_exists_lem_176 ht
  obtain ⟨s, rfl⟩ := abs_exists_lem_176 hs.1
  have cm : diagonal t * mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) = mvpolyPolyDef_574 e (diagonal s * cont_eq_lem_108 p e.H e.μ N ν e.W) * diagonal t := by
    rw [cont_eq_lem_108, diagonal_mul_diagonal, show mvpolyPolyDef_574 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : mvpolyPolyDef_574 e ε'⁻¹ * mvpolyPolyDef_574 e ε' = 1 := by
    rw [← matrix_eq_lem_114, nonsing_inv_mul _ (core_arithmetic_le_lem_1128 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = mvpolyPolyDef_574 e _ * E
  rw [← w, ← mul_one α, ← core_arithmetic_eq_lem_13728 hb, ← mul_assoc, core_arithmetic_le_lem_1704, ← Matrix.one_mul E', ← i, matrix_eq_lem_2252, matrix_eq_lem_2252, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), linear_recurrence_eq_lem_836, Matrix.mul_assoc _ (mvpolyPolyDef_574 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, matrix_eq_lem_114 _ F, ← Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), cm, Matrix.mul_assoc _ _ (mvpolyPolyDef_574 e F), ← matrix_linear_eq_lem_662, matrix_eq_lem_114 ε'⁻¹, matrix_eq_lem_114 _ ε]
  simp only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 hb, Matrix.mul_one]
theorem schemes_curves_exists_lem_164 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.ArtinGaloisNs2186 ξ y E) :
    ∃ E', b.ArtinGaloisNs2186 (ξ.comp η) (mvpoly_poly_eq_lem_4 α y) E' ∧ E' * coeff_deg_sum_mem_lem α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [matrix_linear_eq_lem_11686 h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem schemes_curves_eq_lem_948 {η g} (o : Over a b η g α) : MatrixLinearNs34 e.H.L g.1 ∧ CoreArithmeticNs3732 e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem schemes_curves_prop_lem_438 {η g φ} (k : (e.complex_analytic_eq_lem_4 a φ).ConvexMeasureSitesNs2 p e.H e.μ ⊤) (o : Over a b η g α) (h : MatrixLinearNs1720 p A) (x : a.R →+* A) :
    CoreArithmeticNs2402 a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (PureShimura.SchemesCurvesNs588.matrix_linear_eq_lem_3778 k).matrix_linear_eq_of_matrix_lem_1364 (b := e.complex_analytic_eq_lem_4 b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [IsSumEqPred30, ConvexMeasureNs1330.complex_analytic_eq_lem_4, a.dt, ite_smul] using this) d

end PureShimura.ArtinGaloisNs1838
