import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.ArtinGalois.CoreArithmeticNs1734CoeffExists34
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
section
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l}
variable (H) in
structure IsPolynomialRingsEqPred380 (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : CoreArithmeticNs1920 n R}, IsUnit (c.factorial : R) → g ∈ MatrixLinearNs1452.G H Λ ⊤ → IsArtinGaloisNeZeroPred6 H Λ g ∧ g⁻¹ ∈ MatrixLinearNs1452.G H Λ ⊤
  sum_ne_zero_of_abs_lem : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : CoreArithmeticNs1920 n R}, IsUnit (c.factorial : R) → IsArtinGaloisNeZeroPred6 H Λ g →
    MatrixLinearNs1452.IsIdealMemPred4 (maximalIdeal R) g 1 → g ∈ MatrixLinearNs1452.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : CoreArithmeticNs1920 n R},
    IsUnit (c.factorial : R) → IsArtinGaloisNeZeroPred6 H ⊤ g → g.map τ ∈ MatrixLinearNs1452.G H ⊤ ⊤ → g ∈ MatrixLinearNs1452.G H ⊤ ⊤
theorem mvpoly_poly_eq_zero_of_prime_val_lem (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (σ : MatrixLinearNs1452.Std H) : ∃ c, IsPolynomialRingsEqPred380 H c := by
  obtain ⟨c, -, h⟩ := σ.submoduleZmodDef_2
  obtain ⟨c', -, h'⟩ := artinGaloisDef_260 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have matrixLinearDef_580 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → MatrixLinearNs1452.ConvexMeasureSitesNs2 c' (⊤ : Subring R) := fun u =>
    (matrixLinearDef_580 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : CoreArithmeticNs1920 n R}, IsUnit ((c + c').factorial : R) → g ∈ MatrixLinearNs1452.G H Λ ⊤ →
      IsArtinGaloisNeZeroPred6 H Λ g ∧ g⁻¹ ∈ MatrixLinearNs1452.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.matrix_linear_prop_lem_1686 m, fun i j z => by_contra fun k => z (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1222 m i j k)⟩,
    ((h _ u).1.matrix_linear_exists_lem_162 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((linear_recurrence_eq_lem_872 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (polynomial_rings_prop_lem_392 a τ).1
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 (h _ u').1.two] at q'
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 t] at q
  obtain ⟨δ, ⟨d1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩, -⟩ := (q 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  have mp : ∀ {δ : CoreArithmeticNs1920 n ℤ} {g k : CoreArithmeticNs1920 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_486, mp linear_recurrence_eq_lem_500⟩ ⟨d2, _, mul_mem (MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_320) m, by
    rw [← mul_assoc, ← mp linear_recurrence_eq_lem_844, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from matrix_eq_lem_2352 (matrixLinearDef_580 u).isRegular (by
    rw [linear_recurrence_eq_lem_500, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, linear_recurrence_eq_lem_844, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (a1 u linear_recurrence_eq_lem_320).1)])]
  exact mul_mem (a1 u linear_recurrence_eq_lem_320).2 linear_recurrence_eq_lem_486
theorem core_arithmetic_eq_of_prime_lem_60 {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : MatrixLinearNs1720 p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (matrix_det_le_lem_18 h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : CoreArithmeticNs812 e.s.N m R} {b : CoreArithmeticNs812 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : CoreArithmeticNs1920 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : CoreArithmeticNs1920 e.s.N R}
theorem matrix_linear_ne_zero_lem_16 (s : e.w.V) : e.v.ν s ≤ 1 := (e.matrixDetDef_36 _).1 s.2
theorem polynomial_rings_iff_of_mvpoly_poly_lem_2 : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (matrix_linear_ne_zero_lem_16 u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.matrixDetDef_36 _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem artin_galois_le_lem_16 (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, polynomial_rings_iff_of_mvpoly_poly_lem_2]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem IsMatrixLinearLePred76 {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, polynomial_rings_iff_of_mvpoly_poly_lem_2.2 (h none), fun i => polynomial_rings_iff_of_mvpoly_poly_lem_2.2 (h (some i))⟩
include e in
theorem submoduleAbsDef_2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem val_le_of_mvpoly_poly_lem : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem tensorLiouvilleDef_20 : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def CoreArithmeticNs3798 (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem CoreArithmeticNs3798.core_arithmetic_le_lem_36 (h : CoreArithmeticNs3798 e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (submoduleAbsDef_2 (e := e))).not_ge (one_le_pow₀ u)
theorem core_arithmetic_eq_lem_21396 (h3 : 3 < p) : CoreArithmeticNs3798 e p := by
  rw [CoreArithmeticNs3798, val_le_of_mvpoly_poly_lem]
  exact pow_lt_self_of_lt_one₀ (by positivity) (submoduleAbsDef_2 (e := e)) (by omega)
variable (e) in
def CoreArithmeticNs2534 (π : e.w.V) (I : Ideal e.w.V) : Prop := CoreArithmeticNs3798 e π ∧ MatrixLinearNs1610 p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : CoreArithmeticNs1920 e.s.N e.w.V) : Prop := ∃ π, CoreArithmeticNs3798 e π ∧ SchemesCurvesNs588 e.H a (Ideal.span {π}) x x' Y
theorem CoreArithmeticNs2534.deriv_norm_integral_le_lem_2 (h : CoreArithmeticNs2534 e π I) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x') (y : SchemesCurvesNs588 e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, ideal_le_lem_8 y m h.2.2.choose_spec⟩
theorem CoreArithmeticNs2534.up (h : CoreArithmeticNs2534 e π I) (d : π ∣ s) (y : SchemesCurvesNs588 e.H a (Ideal.span {s}) x x' Y) : TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ SchemesCurvesNs588 e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), ideal_le_lem_8 y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem ideal_lt_lem (h : e.v.ν π < 1) (m : TensorLiouvilleNs16 (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.core_arithmetic_le_lem_36 (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => ideal_lt_lem k.1.core_arithmetic_le_lem_36 k.2.1 f
variable (e a b η Γ) in
def cont_eq_lem_28 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) x x' → SchemesCurvesNs588 e.H a I x x' Y →
  SchemesCurvesNs588 e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def ArtinGaloisLocNs : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) (x.comp η) y →
  ∃ x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : MatrixLinearNs1720 p e.w.V)
include v
theorem tendsto_eq_lem_400 (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  witt_subspace_le_lem_1314 v.2 (Ideal.span_singleton_le_span_singleton.2 d) (artin_galois_le_lem_16 h tensorLiouvilleDef_20).choose_spec
theorem polynomial_rings_prop_of_surj_lem (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, CoreArithmeticNs3798 e (f i)) :
    ∃ π I, CoreArithmeticNs2534 e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := IsMatrixLinearLePred76 p f
  have matrix_linear_le_lem_2338 : CoreArithmeticNs3798 e π := c.elim (· ▸ core_arithmetic_eq_lem_21396 h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero tensorLiouvilleDef_20 d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.matrixDetDef_36 l).2 (not_lt.1 fun u => (l1.trans_lt (submoduleAbsDef_2 (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have sqrtNormIntegralDef : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (matrix_linear_le_lem_2338.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := polynomial_rings_iff_of_mvpoly_poly_lem_2.2 sqrtNormIntegralDef.le
  have abelianHeightsDef_260 : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt sqrtNormIntegralDef).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have complexAnalyticDef_38 := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨matrix_linear_le_lem_2338, witt_subspace_prop_of_prime_lem_68 e.v.hp.1 v.1 (.of_ne_zero z) (tendsto_eq_lem_400 v abelianHeightsDef_260 complexAnalyticDef_38) (Ideal.mem_span_singleton.2 complexAnalyticDef_38)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, artin_galois_le_lem_16 abelianHeightsDef_260 z⟩, c, d'⟩
variable (K : WittSubspaceNs754 p e.H e.μ Λ)
include K
theorem T.sum_exists_of_lin_indep_lem {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, CoreArithmeticNs2534 e π I ∧
    (TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ SchemesCurvesNs588 e.H a I x x' Y) ∧ TensorLiouvilleNs16 (Ideal.span {π}) y y' ∧ SchemesCurvesNs588 e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := polynomial_rings_prop_of_surj_lem v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.ideal_prime_eq_zero_lem (o : b.ConvexMeasureSitesNs2 p e.H e.μ Λ) (N : cont_eq_lem_28 e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.sum_exists_of_lin_indep_lem v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.deriv_norm_integral_le_lem_2 (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.ConvexMeasureSitesNs2 p e.H e.μ Λ)
include o
theorem T.up (N : cont_eq_lem_28 e a b η Γ) (U : ArtinGaloisLocNs p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.sum_exists_of_lin_indep_lem v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (witt_subspace_eq_lem_3536 m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (witt_subspace_eq_lem_3536 m')).1
  exact ⟨x', Y, rfl, u.deriv_norm_integral_le_lem_2 (witt_subspace_eq_lem_3536 m') y, N _ I π _ _ Y Y' u.2.1 (witt_subspace_eq_lem_3536 m') y y'⟩
theorem T.core_arithmetic_eq_lem_114 (x : R →+* e.w.V) : T e a x x 1 := ⟨p, core_arithmetic_eq_lem_21396 K.hp.2, K.mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 v) x⟩
theorem T.polynomial_rings_eq_lem_90 (h : T e a x x' Y) : IsArtinGaloisNeZeroPred6 e.H Λ Y ∧ MatrixLinearNs1452.IsIdealMemPred4 (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.sum_exists_of_lin_indep_lem v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.core_arithmetic_le_lem_36.2 ((polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.core_arithmetic_le_lem_36))⟩
theorem T.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.sum_exists_of_lin_indep_lem v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.sum_exists_of_lin_indep_lem v K k
  u.deriv_norm_integral_le_lem_2 (matrixDerivCoeffDef_2 m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.sum_exists_of_lin_indep_lem v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (witt_subspace_eq_lem_3536 m)).1
  have z := u.deriv_norm_integral_le_lem_2 (witt_subspace_eq_lem_3536 m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).matrix_linear_eq_of_mvpoly_poly_lem_8 v K o (.core_arithmetic_eq_lem_114 v K o x))]
theorem T.core_arithmetic_eq_lem_5498 (h : T e a x x' Y) (f : CoreArithmeticNs3732 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.sum_exists_of_lin_indep_lem v K h
  obtain rfl := K.core_arithmetic_eq_lem_5498 o u.2.1 m y f
  exact ⟨rfl, h.matrix_linear_eq_of_mvpoly_poly_lem_8 v K o (.core_arithmetic_eq_lem_114 v K o x)⟩
theorem T.artinGaloisDef_1108 (x : R →+* e.w.V) {Z : IsPolynomialRingsEqPred490 e.s.N ℂ} (z : AbelianHeightsNs112 e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, CoreArithmeticNs2534 e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      CoreArithmeticNs3732 e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := polynomial_rings_prop_of_surj_lem v K.hp.2 (f := fun i => ⟨Z i, (e.matrixDetDef_36 _).2 (not_lt.1 fun u =>
    ((h i).trans (submoduleAbsDef_2 (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.artinGaloisDef_1108 _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := IsCoreArithmeticEqPred1214 f e.w.V.subtype
  rw [Matrix.map_mul, (K.tac_step_4 _ _ v.2 (Ideal.mem_span_singleton_self _)).linear_recurrence_eq_lem_504] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.deriv_norm_integral_le_lem_2 m y, this⟩
theorem inj {b : CoreArithmeticNs812 e.s.N m R'} (o' : b.ConvexMeasureSitesNs2 p e.H e.μ Λ) (U : ArtinGaloisLocNs p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : TensorLiouvilleNs16 (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : CoreArithmeticNs1920 m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : CoreArithmeticNs1920 m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, -⟩ := o'.measurableDef_2 _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : CoreArithmeticNs1920 m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 v) core_arithmetic_le_lem_1694
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := polynomial_rings_eq_lem_4466 o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left tensorLiouvilleDef_20).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← matrix_eq_zero_lem_168, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ matrix_det_le_lem_18 v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := IsMatrixLinearLePred76 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.measurableDef_2 _ _ (tendsto_eq_lem_400 v h d) m' x (fun i => x (a.t i)) fun i => witt_subspace_eq_lem_886 x _).unique ⟨witt_subspace_eq_lem_886 x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := polynomial_rings_eq_lem_4466 o m' c (artin_galois_le_lem_16 h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, matrix_eq_zero_lem_168] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := polynomial_rings_iff_of_mvpoly_poly_lem_2.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ ideal_lt_lem h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
