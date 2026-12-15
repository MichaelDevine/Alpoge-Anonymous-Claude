import Mathlib.Algebra.Category.Grp.AB
import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurvesEq
import Proofs.MatrixLinear.CombinatoricsGraphNs38MatrixLinearExists

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}

private theorem matrix_linear_eq_of_inj_lem_44 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem matrix_linear_eq_lem_6508 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, wittSubspaceDef_304 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, wittSubspaceDef_304 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem matrix_linear_exists_lem_348 {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := matrix_linear_eq_of_inj_lem_44 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem matrix_linear_prop_of_matrix_lem_6 {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : MatrixStruct42 (Fin g) →+ G} {φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ G}
      (h : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ)
    (σ : artinGaloisDef_994 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (val_iff_lem_160 : ∀ x : MatrixStruct42 (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, CombinatoricsGraphNs38.IsMatrixLinearExistsPred470 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h polynomial_rings_iff_lem_218 (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (CombinatoricsGraphNs38.matrix_linear_iff_lem_252 polynomial_rings_iff_lem_218 ha _).2 ((val_iff_lem_160 _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, val_iff_lem_160, add_sub_cancel, smul_comm, val_iff_lem_160]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem matrix_linear_prop_of_matrix_lem_220 [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : MatrixStruct42 (Fin g) →+ G} {φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ G}
      (h : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ)
    (σ : artinGaloisDef_994 (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ (IsSchemesCurvesNeZeroPred12 g) σ.1 := by
  have polynomial_rings_iff_lem_218 : ∀ s : artinGaloisDef_994 (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => CombinatoricsGraphNs38.matrix_linear_exists_lem_556 h (polynomial_rings_iff_lem_218 (σ ^ n))
  have pr := fun n => CombinatoricsGraphNs38.matrix_linear_prop_lem_674 (polynomial_rings_iff_lem_218 _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := CombinatoricsGraphNs38.matrix_linear_eq_lem_11992 h
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_2418 e (polynomial_rings_iff_lem_218 σ)
  obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := artin_galois_exists_lem_528 S γ.1
  have tensorPower : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have matrix_linear_eq_lem_4104 := CombinatoricsGraphNs38.matrix_linear_eq_lem_11050 h (polynomial_rings_iff_lem_218 _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (tensorPower 0))
  have matrixLinearDef_962 := CombinatoricsGraphNs38.matrix_linear_eq_lem_11050 h (polynomial_rings_iff_lem_218 _) (pr k) (hS (γ ^ k) hk _ (tensorPower k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (schemesCurvesDef_86 g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (schemesCurvesDef_86 g)))
        (h.ker.1.trans (schemes_curves_le_lem_188
        (G := (Submodule.span ℤ (Set.range (schemesCurvesDef_86 g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => matrix_linear_eq_of_inj_lem_44 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := schemes_curves_eq_lem_1574 β linear_recurrence_eq_lem_476 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [matrixLinearDef_962, ← matrix_linear_eq_lem_4104]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_eq_lem_6508 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at matrix_linear_ne_zero_lem_38
    have val_iff_lem_160 : ∀ x : MatrixStruct42 (Fin g), (8 * m) • c • x = x :=
      hc ▸ CombinatoricsGraphNs38.matrix_linear_eq_lem_13662 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (val_iff_lem_160 _).symm ▸ x.2
    obtain ⟨W, hW⟩ := matrix_linear_prop_of_matrix_lem_6 h σ f val_iff_lem_160
    refine matrix_linear_exists_lem_348 (W := W) (t := t) (hm ▸ fun n x y => matrix_linear_mem_lem_1776 _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h (polynomial_rings_iff_lem_218 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h (polynomial_rings_iff_lem_218 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (CombinatoricsGraphNs38.matrix_linear_iff_lem_252 (polynomial_rings_iff_lem_218 _) ha _).2 (d0 _)
    have matrix_linear_eq_lem_4104 := (CombinatoricsGraphNs38.matrix_linear_iff_lem_252 (polynomial_rings_iff_lem_218 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 matrix_linear_eq_lem_4104 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 matrix_linear_eq_lem_4104 (CombinatoricsGraphNs38.matrix_linear_prop_lem_508 ha (hW x))
      (CombinatoricsGraphNs38.matrix_linear_prop_lem_508 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← matrix_linear_ne_zero_lem_38, ← matrix_linear_ne_zero_lem_38]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, schemes_curves_eq_lem_1558 (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (abs_le_lem_766 r)⟩
    ⟨_, hm _ (abs_le_lem_766 s)⟩).trans (by rw [key, ← hβ]), matrix_linear_eq_lem_4104] at this

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}

variable (ε A) in
def IsMatrixLinearEqZeroPred2 (γ : primeDef_158 K) : Prop :=
  (∀ P : SchemesCurvesStruct92 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def IsMatrixLinearExistsPred104 (γ : primeDef_158 K) : Prop :=
  ∃ F, ComplexAnalyticNs112 X.Ω 1 F ∧
  (∀ l, π l = 0 → complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (wittSubspaceDef_998 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (wittSubspaceDef_194 a b)) = ε (wittSubspaceDef_194 (U a) (U b))

open CategoryTheory in
theorem ArtinGaloisNs292.matrix_linear_prop_lem_606 [NumberField K] (h : ArtinGaloisNs292 A X π)
    {γ : primeDef_158 K} (f : IsMatrixLinearEqZeroPred2 A ε γ) : IsMatrixLinearExistsPred104 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.matrix_linear_eq_lem_6810
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := algebraMap K artinGaloisDef_782) e rfl
  replace hπ : ∀ a, io (π a) = j (wittSubspaceDef_998 a) := hπ
  have inj : Function.Injective io := inj_prop_lem_244 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : schemesCurvesDef_846 A e} (q : n • y = 0) : ∃ P, io P = y :=
    schemes_curves_eq_lem_2704
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl z q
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
  have ga : CombinatoricsGraphNs38.MatrixLinearNs1320 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := schemes_curves_mem_lem_392 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2418 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.schemes_curves_prop_lem_22 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_3644 e γ.1
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := matrix_linear_prop_of_matrix_lem_220 ga ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, convexMeasureDef_662 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.finrankDef_12.ex, wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := CombinatoricsGraphNs38.matrix_linear_exists_lem_556 ga polynomial_rings_iff_lem_218
  obtain rfl :=
    CombinatoricsGraphNs38.matrix_linear_eq_lem_11050 ga polynomial_rings_iff_lem_218
    (CombinatoricsGraphNs38.matrix_linear_prop_lem_674 polynomial_rings_iff_lem_218 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N MatrixLinearNs996 => ?_⟩
  · rw [complex_analytic_eq_lem_352, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : MatrixStruct42 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • wittSubspaceDef_998 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← complex_analytic_eq_lem_352, ← hπ, ha, map_zero]
  have sqrtNormIntegralDef : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := schemes_curves_mem_lem_140 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (sqrtNormIntegralDef _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, wittSubspaceDef_998 (((m : ℚ)⁻¹ • U₁) a) = U (wittSubspaceDef_998 a) := fun a => by
    rw [LinearMap.smul_apply, matrix_linear_eq_lem_9904, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.finrankDef_12.sg.complex_analytic_ne_zero_lem_10
    (X.finrankDef_12.sg.complex_analytic_prop_lem_72.cont_eq_lem_16.ext_on abs_eq_lem_900
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := complex_analytic_exists_lem_112 hx
      exact (X.finrankDef_12.mvpolyPolyDef_720 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (wittSubspaceDef_998 a) (sqrtNormIntegralDef _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← complex_analytic_eq_lem_352, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (convexMeasureDef_662 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.finrankDef_12.mvpolyPolyDef_720, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [IsSchemesCurvesNeZeroPred12, LinearMap.mk₂_apply] at this
    simp only [map_smul, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946] at this
    rw [← hσ, X.finrankDef_12.ex, X.finrankDef_12.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← complex_analytic_eq_lem_938,
      ← complex_analytic_eq_lem_938, v, v]
    convert this using 3 <;> push_cast <;> ring

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end
