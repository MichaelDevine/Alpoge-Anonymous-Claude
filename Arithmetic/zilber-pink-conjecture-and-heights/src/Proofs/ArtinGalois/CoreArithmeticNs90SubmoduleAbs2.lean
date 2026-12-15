import Proofs.ArtinGalois.ADerivExistsMvpoly
import Proofs.MatrixLinear.GMatrixLinearIff
import Proofs.ArtinGalois.CoreArithmeticNs90MvpolyPolyCoeff
import Proofs.PolynomialRings.CoreArithmeticNs90ArtinGaloisExists

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
open Matrix MvPolynomial Filter IsLocalRing
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 ComplexAnalyticNs64 MatrixDetStruct4 CoreArithmeticNs226 WittSubspaceNs8 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : CoreArithmeticNs3786 p)

theorem submoduleAbsDef_2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem artin_galois_iff_lem_450 {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem ideal_eq_lem_36 : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (submoduleAbsDef_2 (p := p))
  simp only [val_mem_lem, artin_galois_iff_lem_450, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.tendsto_eq_lem_400 (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.sum_le_lem_288 _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem abelianHeightsDef_260 {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), artin_galois_iff_lem_450, pow_one]
  exact ⟨fun h => h.trans_lt submoduleAbsDef_2, u.polynomial_rings_eq_zero_of_inj_lem_4.1 _ ((u.hW x).1 x.2).1⟩
def injDef_42 : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : CoreArithmeticNs3786 p} {w : CoreArithmeticNs226 p}
def idealDef_208 (e : PolynomialRingsNs922 u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem ideal_surj_eq_lem (e : PolynomialRingsNs922 u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (idealDef_208 e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((abelianHeightsDef_260 u).trans ((A.core_arithmetic_le_lem_36 e).symm.trans (val_lt_of_mvpoly_poly_lem_10 (idealDef_208 e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.polynomial_rings_eq_zero_of_inj_lem_4.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((val_lt_of_mvpoly_poly_lem_10 (a - idealDef_208 e ⟨b, t⟩)).1 ((A.core_arithmetic_le_lem_36 e).2 l)))).symm⟩
def artinGaloisDef_188 {τ : LinearRecurrenceNs94} (h : MatrixLinearNs62 u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem artin_galois_eq_lem_7858 {σ : LinearRecurrenceNs94} (h : σ ∈ u.G ∅) : MatrixLinearNs62 u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def IsCombinatoricsGraphIffPred22 (u u' : CoreArithmeticNs3786 p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6}
theorem artin_galois_exists_lem_838 (fn : IsZetaLseriesExistsPred2) {d α τ y y₁ y₂} {a a' : CoreArithmeticNs1920 D.n ℤ_[p]} (hk : ArtinGaloisNs3002 D D d α) (i : IsCoreArithmeticIffPred42 D α) (m : MatrixLinearNs2044 C τ y y₁ a)
    (m' : MatrixLinearNs2044 C τ (mvpoly_poly_eq_lem_4 α y) y₂ a') (un : IsUnit (matrix_linear_prop_lem_28 a)) (k : IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a)) (k' : IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a')) :
    ∃ β, ArtinGaloisNs3002 D D d β ∧ IsCoreArithmeticIffPred42 D β ∧ y₂ = mvpoly_poly_eq_lem_4 β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, sqrtNormIntegralDef, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ mvpoly_poly_eq_lem_4 α y = y := by
    rw [mvpoly_poly_eq_lem_4, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', h_ne_zero_hyp_1888, h_eq_hyp_8362, h_eq_hyp_5744, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := polynomial_rings_eq_lem_1040 n0 l1 sqrtNormIntegralDef l c c'
  have r' := polynomial_rings_eq_lem_1040 h_ne_zero_hyp_1888 h_eq_hyp_8362 h_eq_hyp_5744 l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : CoreArithmeticNs1920 D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨matrix_linear_exists_lem_1246 n0 l1 sqrtNormIntegralDef (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    matrix_linear_exists_lem_1246 h_ne_zero_hyp_1888 h_eq_hyp_8362 h_eq_hyp_5744 (l' n' h_ne_zero_hyp_1888) (hI' n' h_ne_zero_hyp_1888) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => ArtinGaloisNs846.artin_galois_eq_lem_8370 un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 D.n ℤ_[p]) → CoreArithmeticNs1920 D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure CoreArithmeticNs2664 (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  matrixDef_896 : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  artin_galois_iff_lem_86 : ∀ (τ : LinearRecurrenceNs94) y y' v, τ z = z → C.SchemesCurvesNs244 τ y y' v → ∃ a : CoreArithmeticNs1920 D.n ℤ_[p], MatrixLinearNs2044 C τ y y' a ∧ IsUnit (matrix_linear_prop_lem_28 a) ∧ IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a)
  ex : ∀ (u : CoreArithmeticNs3786 p) y, WittSubspaceNs42 C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : CoreArithmeticNs3786 p) τ y y' θ θ' (a : CoreArithmeticNs1920 D.n ℤ_[p]), MatrixLinearNs62 u u' τ → MatrixLinearNs2044 C τ y y' a → IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  log_sum_prod_exists_lem : ∀ (u : CoreArithmeticNs3786 p) j α y θ θ', ArtinGaloisNs3002 D D (p ^ j) α → IsCoreArithmeticIffPred42 D α → Val C S u y θ → Val C S u (mvpoly_poly_eq_lem_4 α y) θ' → aeval θ' Q = aeval θ Q
  abelian_heights_eq_lem_2914 : ∀ (u : CoreArithmeticNs3786 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  matrixDef_332 : ∀ (u : CoreArithmeticNs3786 p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def MatrixLinearNs1510 (u : CoreArithmeticNs3786 p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, ArtinGaloisNs1088 C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem CoreArithmeticNs2664.pm (X : CoreArithmeticNs2664 C S Q z) {τ : LinearRecurrenceNs94} (h : τ z = z) {y y' v v'} (a : ArtinGaloisNs1088 C y v) (a' : ArtinGaloisNs1088 C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : CoreArithmeticNs1920 D.n ℤ_[p], MatrixLinearNs2044 C τ y y' a ∧ IsUnit (matrix_linear_prop_lem_28 a) ∧ IsCoreArithmeticIffPred42 D (matrix_linear_prop_lem_28 a) :=
  (a.core_arithmetic_eq_lem_14220 a' (X.matrixDef_896 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.artin_galois_iff_lem_86 τ y y' v h
theorem CoreArithmeticNs2664.matrix_linear_eq_lem_120 (X : CoreArithmeticNs2664 C S Q z) {τ : LinearRecurrenceNs94} (i : MatrixLinearNs62 u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : MatrixLinearNs1510 C S Q u v q)
    (a' : MatrixLinearNs1510 C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem CoreArithmeticNs2664.val (X : CoreArithmeticNs2664 C S Q z) (h : z ∈ u.K) {y v} (a : ArtinGaloisNs1088 C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.matrixDef_896 _ h, fun i j => by
    have := a.core_arithmetic_eq_lem_300 j i
    rw [IsMvpolyPolyCoeffNeZeroPred] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : WittSubspaceNs8} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (MatrixDetStruct4 C s K N)} {𝔱 : MatrixLinearNs1520 D.n} {𝒜 : Set (ComplexAnalyticNs64 w C s 3)}
  (A : ArtinGaloisNs142 𝒢 𝔱 𝒜) (tensorPower : PolynomialRingsNs922 u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : ComplexAnalyticNs64 w C s 3} (hb : b ∈ 𝒜) {g : MatrixDetStruct4 C s K N} {ι : g.R →+* b.R}
  (matrixLinearDef_1624 : ArtinGaloisNs516 b g ι)
include A tensorPower hK hb matrixLinearDef_1624
theorem ArtinGaloisNs142.matrix_linear_nonempty_lem_12 (complex_analytic_eq_lem_432 : IsCombinatoricsGraphIffPred22 u u') (x : b.R →+* u'.W) : ∃ y E, g.ArtinGaloisNs2186 (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, matrixLinearDef_1624 ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.core_arithmetic_eq_lem_9302 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (core_arithmetic_exists_lem_28.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((tensorPower _).1 (ξ _).2))⟩
  have := IsAbelianHeightsLePred24 (ideal_eq_lem_36 u') (injDef_42 u') (α := α) (r := ι (g.o a)) (fun n => A.abs_dvd_lem_2 hb n fun ξ => by
    have t := map_dvd ((idealDef_208 tensorPower).comp (injDef_42 u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (idealDef_208 tensorPower).comp (injDef_42 u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((complex_analytic_eq_lem_432 β (e.symm ▸ al)).trans e)
variable (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (ideal_surj_exists_lem : IsMvpolyPolyIdealExistsPred36) (fn : IsZetaLseriesExistsPred2) {α : ℤ_[p]} (X : CoreArithmeticNs2664 C S Q (u.j α)) {φ : b.R →+* b.R} {δ : CoreArithmeticNs1920 D.n ℚ} {n : ℕ}
  (mvpoly_poly_le_of_submodule_lem : Lift b φ) (hk : ArtinGaloisNs3002 D D (p ^ n) δ) (h_step_hyp_32790 : IsCoreArithmeticIffPred42 D δ)
  (IsPolynomialRingsIffPred48 : ∀ x y E, b.ArtinGaloisNs2186 x y E → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ E', b.ArtinGaloisNs2186 (x.comp φ) (mvpoly_poly_eq_lem_4 δ (arithmeticAction γ y)) E')
include aut ideal_surj_exists_lem fn X hk h_step_hyp_32790 IsPolynomialRingsIffPred48
omit hK in
theorem ArtinGaloisNs142.artin_galois_eq_lem_7246 (complex_analytic_eq_lem_432 : IsCombinatoricsGraphIffPred22 u u') (x : b.R →+* u'.W) (mvpolyPolyAbsDef_78 : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : MatrixLinearNs1510 C S Q u' (fun l => x (ι (g.f l))) q) (a' : MatrixLinearNs1510 C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := PureShimura.MatrixLinearNs1454.G.ideal_prime_irred_exists_lem u
  obtain ⟨l1, sqrtNormIntegralDef⟩ := ideal_surj_exists_lem p u w tensorPower _ b.R b.t ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ (A.dom b hb) b.measurableDef_2
  obtain ⟨ξ, -⟩ := A.core_arithmetic_eq_lem_9302 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (core_arithmetic_exists_lem_28.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := sqrtNormIntegralDef ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (tensorPower _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := artin_galois_mem_lem_1148 b.tendsto_eq_lem_400 α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := MvpolyPolyStruct148 ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (PureShimura.MatrixLinearNs1454.G.matrix_linear_lt_of_irred_lem u).1) (ideal_eq_lem_36 u) (injDef_42 u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.tendsto_eq_lem_400 F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := schemes_curves_eq_of_mvpoly_poly_lem_130 (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := computable_abs_exists_lem b.tendsto_eq_lem_400 n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (mvpolyPolyAbsDef_78 _ (e.symm ▸ dvd_zero _))))
  have MatrixLinearSizeNs : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (IsAbelianHeightsLePred24 (ideal_eq_lem_36 u) (injDef_42 u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (IsAbelianHeightsLePred24 (ideal_eq_lem_36 u') (injDef_42 u') h₀ x)).trans (complex_analytic_eq_lem_432 _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((idealDef_208 tensorPower).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := IsPolynomialRingsIffPred48 _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm MatrixLinearSizeNs ((matrix_linear_exists_lem_198 matrixLinearDef_1624.mvpolyPolySuppDef_10 o).arithmeticAction hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm MatrixLinearSizeNs (matrix_linear_exists_lem_198 matrixLinearDef_1624.mvpolyPolySuppDef_10 o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := artin_galois_exists_lem_838 fn hk h_step_hyp_32790 m m' un k k'
  exact X.log_sum_prod_exists_lem u' n β y θ θ' h1 h2 v v'
include mvpoly_poly_le_of_submodule_lem
theorem ArtinGaloisNs142.matrix_linear_eq_of_ideal_lem (complex_analytic_eq_lem_432 : IsCombinatoricsGraphIffPred22 u u') (x₀ : b.R →+* u'.W) (mvpolyPolyAbsDef_78 : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', MatrixLinearNs1510 C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have mvpoly_poly_mem_lem_158 : u'.j α = u.j α := complex_analytic_eq_lem_432 _ X.al
  have h_norm_le_hyp_170 : u.j α ∈ u'.K := mvpoly_poly_mem_lem_158 ▸ (u'.hj _).1
  have polynomial_rings_eq_lem_1228 : ∀ x : b.R →+* u'.W, ∃ q, MatrixLinearNs1510 C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.matrix_linear_nonempty_lem_12 tensorPower hK hb matrixLinearDef_1624 complex_analytic_eq_lem_432 x
    obtain ⟨θ, v⟩ := X.val h_norm_le_hyp_170 (IdealPrimeStruct50 o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, IdealPrimeStruct50 o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.matrix_linear_nonempty_lem_12 tensorPower hK hb matrixLinearDef_1624 complex_analytic_eq_lem_432 x
    exact ((artin_galois_ne_zero_lem_762 o).2.2 _).trans (div_self (artin_galois_ne_zero_lem_762 o).2.1)
  choose a ha using polynomial_rings_eq_lem_1228
  have h_step_hyp_48996 : MatrixLinearNs62 u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.core_arithmetic_eq_lem_482⟩
  have IsMatrixLinearExistsPred640 : u'.v.σ (u.j α) = u.j α := mvpoly_poly_mem_lem_158 ▸ ArtinGaloisNs880.A.artin_galois_eq_lem_62 u' u' u'.v.σ.toRingHom h_step_hyp_48996.1 _
  obtain ⟨c1, c2⟩ := CoreArithmeticNs90.matrix_linear_eq_of_ideal_lem (ideal_eq_lem_36 u') (artinGaloisDef_188 h_step_hyp_48996) (fun a => (abelianHeightsDef_260 u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (mvpoly_poly_le_of_submodule_lem f)) u'.v.ν u'.v.σ h_step_hyp_48996.1 a x₀ (fun x h => (X.matrix_linear_eq_lem_120 h_step_hyp_48996 IsMatrixLinearExistsPred640
      (fun l => congrArg Subtype.val ((artinGaloisDef_188 h_step_hyp_48996).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((artinGaloisDef_188 h_step_hyp_48996).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.artin_galois_eq_lem_7246 tensorPower hb matrixLinearDef_1624 aut ideal_surj_exists_lem fn X hk h_step_hyp_32790 IsPolynomialRingsIffPred48 complex_analytic_eq_lem_432 x (fun r d => mvpolyPolyAbsDef_78 r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.abelian_heights_eq_lem_2914 u' y θ g.i η v (fun n => by simpa [IsMvpolyPolyCoeffNeZeroPred, n, one] using pt.core_arithmetic_eq_lem_300 g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (submoduleAbsDef_2 (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', mvpoly_poly_eq_zero_lem_82, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.core_arithmetic_eq_lem_300 g.i j
      have t' := mvpoly_poly_eq_zero_lem_82.core_arithmetic_eq_lem_300 g.i j
      simp only [IsMvpolyPolyCoeffNeZeroPred, one, div_one] at t t'
      rw [t, t']
      exact ((artin_galois_iff_lem_450 u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.matrixDef_332 u' _).2 ((X.matrixDef_332 u' _).1 fun σ h => (X.matrix_linear_eq_lem_120 (artin_galois_eq_lem_7858 h) (h.2.1 _ h_norm_le_hyp_170)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.matrix_linear_eq_lem_120 (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem ArtinGaloisNs142.threeSiteGhzOrWittVar (mvpoly_poly_eq_lem_1512 : IsMvpolyPolyIffPred8) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : CoreArithmeticNs3786 p) s' (x : b.R →+* u'.W) q', PolynomialRingsNs234 u e u' s' →
    IsCombinatoricsGraphIffPred22 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → MatrixLinearNs1510 C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : CoreArithmeticNs3786 p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), PolynomialRingsNs234 u e u₁ s₁ ∧ IsCombinatoricsGraphIffPred22 u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.matrix_linear_eq_of_ideal_lem tensorPower hK hb matrixLinearDef_1624 aut ideal_surj_exists_lem fn X mvpoly_poly_le_of_submodule_lem hk h_step_hyp_32790 IsPolynomialRingsIffPred48 a₁ x₁ i₁
  refine ⟨q, fun tensorLiouvilleDef_56 s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, measurableDef_2, -⟩ := b.measurableDef_2
  obtain ⟨m, t, ht⟩ := complex_analytic_eq_lem_98 measurableDef_2
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : CoreArithmeticNs3786 p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from polynomial_rings_eq_of_mvpoly_poly_lem_438 (u'.W.subtype.comp x) r h, ← abelianHeightsDef_260]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := mvpoly_poly_eq_lem_1512 p u e tensorLiouvilleDef_56 u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((tensorLiouvilleDef_56.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key tensorLiouvilleDef_56 x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (artinGaloisDef_188 iso).toRingHom.comp x₂
  have cg : injDef_100 p x = injDef_100 p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((abelianHeightsDef_260 u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have matrix_linear_mem_of_norm_lem_8 := ArtinGaloisNs880.A.artin_galois_eq_lem_62 tensorLiouvilleDef_56 u₁ τ.toRingHom iso.1
  have := X.matrix_linear_eq_lem_120 iso ((congrArg τ (a₂ _ X.al)).symm.trans ((matrix_linear_mem_of_norm_lem_8 _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (core_arithmetic_eq_lem_20068 p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (matrix_linear_mem_of_norm_lem_8 q).symm)

end PureShimura.ArtinGaloisNs880.CoreArithmeticNs90
