import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.CombinatoricsGraph.KCoreArithmeticMatrix
import Proofs.CoreArithmetic.KCoreArithmeticExistsPart4

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : AlgClosureLoc10}
  {ε : AlgebraicNumbers →+* PadicAlgCl p} {E : ℚ → AlgebraicNumbers} {θ θ' : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ Φ' : ConvexMeasureNs1594 L n} {τ : CoreArithmeticNs92 L}

theorem core_arithmetic_exists_lem_320 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : PolynomialRingsStruct384 n} (h : m • a ∈ MatrixLinearNs2444 n) :
    ∃ (b : MatrixLinearNs1568 n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k}, CombinatoricsGraphNs470 E θ →
      θ a = E s * θ (polynomialRingsDef_1072 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := PolynomialRingsNs458.polynomial_rings_iff_lem_140.1 (show (m * c) • a ∈ MatrixLinearNs2444 n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := PolynomialRingsNs458.polynomial_rings_mem_lem_600 z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.matrixDef_210.convex_measure_exists_lem_240 (polynomialRingsDef_1072 b) _ l)⟩

theorem norm_mem_lem_8 {a a' : PolynomialRingsStruct384 n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ MatrixLinearNs2444 n) : N • a' ∈ MatrixLinearNs2444 n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem norm_eq_lem_146 (h : CombinatoricsGraphNs470 E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem h.matrixDef_210]
    | succ N ih => rw [pow_succ, ih, ← h.matrixDef_210.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h.matrixDef_210] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem core_arithmetic_exists_lem_1366 {k : Type} [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k} (h : CombinatoricsGraphNs470 E θ) (s : IsMultiplicativeSpectrumPoint θ) {a : PolynomialRingsStruct384 n}
    (d : CoreArithmeticNs834 a) : ∃ b, polynomialRingsDef_1212 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := PolynomialRingsNs458.polynomial_rings_iff_lem_140.1 (show 4 • l ∈ MatrixLinearNs2444 n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := PolynomialRingsNs458.polynomial_rings_mem_lem_600 four_ne_zero e
  have := h.matrixDef_210.convex_measure_exists_lem_240 (4 • a + polynomialRingsDef_1072 b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (PolynomialRingsNs458.convex_measure_ne_zero_lem_100 h.matrixDef_210 _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring AlgebraicNumbers} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem norm_exists_lem_34 : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem core_arithmetic_eq_of_norm_lem_18 (h : CombinatoricsGraphNs470 E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : AlgebraicNumbers} (m0 : m ≠ 0)
    (b : ∀ b : MatrixLinearNs1568 n r, ‖ε (θ (polynomialRingsDef_1072 b) / m)‖ ≤ 1) : ∃ ϑ : PolynomialRingsStruct384 n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    norm_exists_lem_34 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := core_arithmetic_exists_lem_320 z ((by norm_num : 2 ∣ 8).trans d) (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, norm_eq_lem_146 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem core_arithmetic_eq_lem_19574 (f : IsNormAbsPrimeLePred ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : AlgebraicNumbers) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem core_arithmetic_exists_lem_558 {ι : Type} (q₀ : q ≠ 0) (f : IsNormAbsPrimeLePred ε q τ.1) {x x' : ι → R} {κ : AlgebraicNumbers}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_mem_hyp_2270 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := core_arithmetic_eq_lem_19574 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_mem_hyp_2270⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := core_arithmetic_eq_lem_19574 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_mem_hyp_2270⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem core_arithmetic_exists_lem_864 {e : ℚ → R} {ϑ : PolynomialRingsStruct384 n → R} {m : AlgebraicNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : CombinatoricsGraphNs470 (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : IsMultiplicativeSpectrumPoint fun a => ρ (ϑ a))
    (c : MatrixLinearNs44 E θ Φ) (q₀ : q ≠ 0) (f : IsNormAbsPrimeLePred ε q τ.1) {a a' : PolynomialRingsStruct384 n} (d : CoreArithmeticNs834 a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, polynomialRingsDef_1212 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * polynomialRingsDef_1212 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : PolynomialRingsStruct384 n → MatrixLinearNs1568 n 4 → R,
      (∀ a b, polynomialRingsDef_1212 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, polynomialRingsDef_1212 4 E θ a b = m * x a b :=
    ⟨fun a b => e (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • a)) * ϑ (4 • a + polynomialRingsDef_1072 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [polynomialRingsDef_1212, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine core_arithmetic_exists_lem_558 hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using core_arithmetic_exists_lem_1366 k s d)
    (by simpa only [v] using core_arithmetic_exists_lem_1366 k s (d.imp fun j => norm_mem_lem_8 u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem core_arithmetic_ne_zero_lem_60 (h : CombinatoricsGraphNs470 E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 n r => θ (polynomialRingsDef_1072 b)) :
    ∃ (m : AlgebraicNumbers) (ϑ : PolynomialRingsStruct384 n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ CoreArithmeticNs1482 fun b : MatrixLinearNs1568 n r => ρ (ϑ (polynomialRingsDef_1072 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, IsMatrixLinearLePred76⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := core_arithmetic_eq_of_norm_lem_18 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact IsMatrixLinearLePred76 b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (polynomialRingsDef_1072 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem core_arithmetic_eq_lem_6714 {R : Subring AlgebraicNumbers} {F : Type} [Field F] (ρ : R →+* F) (h : CombinatoricsGraphNs470 E θ) {e : ℚ → R} {ϑ : PolynomialRingsStruct384 n → R}
    {m : AlgebraicNumbers} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    CombinatoricsGraphNs470 (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  CombinatoricsGraphNs470.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : CombinatoricsGraphNs470 E θ) (c : MatrixLinearNs44 E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : ArtinGaloisNs636 ε fun b : MatrixLinearNs1568 n r => θ (polynomialRingsDef_1072 b))
include h c t d z u

theorem core_arithmetic_eq_lem_11162 (f : IsNormAbsPrimeLePred ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ε
  obtain ⟨m, ϑ, m0, hθ, core_arithmetic_ne_zero_lem_632⟩ := core_arithmetic_ne_zero_lem_60 hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_146 h s).le⟩
  have k := core_arithmetic_eq_lem_6714 ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := norm_exists_lem_34 (F := F) t
  have s := k.coreArithmeticDef_62 t' d z core_arithmetic_ne_zero_lem_632
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, polynomial_rings_lt_lem_158, hw⟩ := core_arithmetic_exists_lem_864 hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := core_arithmetic_eq_lem_5498 k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, norm_mem_lem_8 e'.symm hy⟩).1
    ⟨w, polynomial_rings_lt_lem_158, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end CoreArithmeticNs1650.K

end
