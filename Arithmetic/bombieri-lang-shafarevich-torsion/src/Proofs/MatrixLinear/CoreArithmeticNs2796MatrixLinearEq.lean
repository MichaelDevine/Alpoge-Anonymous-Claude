import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.MatrixLinear.JMatrixLinearNs2886
import Proofs.MatrixLinear.JMatrixExistsPred230
import Proofs.CoreArithmetic.CoreArithmeticNs598SumMem1138

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}

theorem matrix_linear_eq_of_inj_lem_18 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R} (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem matrix_linear_eq_lem_14112 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ} (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) = ζ ^ z := by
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
  have r : ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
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

theorem matrix_linear_exists_lem_1064 {L : Type} [AddCommGroup L] {β : ℕ → L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L} {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := matrix_linear_eq_of_inj_lem_18 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

open J.MatrixLinearNs1932 in
theorem matrix_linear_prop_of_matrix_lem_108 {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ G} (h : J.PolynomialRingsNs2238 Ω j φ)
    (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (val_iff_lem_160 : ∀ x : V (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, MatrixLinearNs2886 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (matrix_linear_exists_lem_1026 h polynomial_rings_iff_lem_218 (c • x.1)).2
    have := f (m • a) (by rw [← mul_smul]; exact (matrix_linear_iff_lem_972 polynomial_rings_iff_lem_218 ha _).2 ((val_iff_lem_160 _).symm ▸ x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, val_iff_lem_160, add_sub_cancel, smul_comm, val_iff_lem_160]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

open J.MatrixLinearNs1932 in
theorem matrix_linear_prop_of_matrix_lem_258 [NumberField K] {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ G} (h : J.PolynomialRingsNs2238 Ω j φ)
    (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    J.MatrixLinearNs1932.CoreArithmeticInjNs2 j φ (SchemesCurvesNs546.artin_galois_le_lem_2234 g) σ.1 := by
  have polynomial_rings_iff_lem_218 : ∀ s : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K), ∀ z ∈ K, s.1 (e z) = e z := fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => conj h (polynomial_rings_iff_lem_218 (σ ^ n))
  have pr := fun n => matrix_linear_prop_lem_90 (polynomial_rings_iff_lem_218 _) (a1 n) fun m m0 => let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := matrix_linear_eq_lem_9782 h
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_5200 e (polynomial_rings_iff_lem_218 σ)
  obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := CoreArithmeticNs2384.artin_galois_exists_lem_68 S γ.1
  have tensorPower : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have matrix_linear_eq_lem_4104 := matrix_linear_eq_lem_9200 h (polynomial_rings_iff_lem_218 _) (pr 0) (hS (γ ^ 0) (fun _ _ => rfl) _ (tensorPower 0))
  have matrixLinearDef_962 := matrix_linear_eq_lem_9200 h (polynomial_rings_iff_lem_218 _) (pr k) (hS (γ ^ k) hk _ (tensorPower k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (SchemesCurvesNs546.IsIdealAbsExistsPred g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (SchemesCurvesNs546.IsIdealAbsExistsPred g))) (h.ker.1.trans (SchemesCurvesNs546.prime_le_lem_8
        (G := (Submodule.span ℤ (Set.range (SchemesCurvesNs546.IsIdealAbsExistsPred g))).toAddSubgroup) fun i => Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => matrix_linear_eq_of_inj_lem_18 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := CoreArithmeticNs598.finrank_abs_zmod_ne_zero_lem β linear_recurrence_eq_lem_476 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [matrixLinearDef_962, ← matrix_linear_eq_lem_4104]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_eq_lem_14112 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at matrix_linear_ne_zero_lem_38
    have val_iff_lem_160 : ∀ x : V (Fin g), (8 * m) • c • x = x := hc ▸ J.matrix_linear_eq_lem_13054 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (val_iff_lem_160 _).symm ▸ x.2
    obtain ⟨W, hW⟩ := matrix_linear_prop_of_matrix_lem_108 h σ f val_iff_lem_160
    refine matrix_linear_exists_lem_1064 (W := W) (t := t) (hm ▸ fun n x y => matrix_linear_mem_lem_1776 _ _ ?_)
    obtain ⟨a, ha⟩ := (matrix_linear_exists_lem_1026 h (polynomial_rings_iff_lem_218 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ := (matrix_linear_exists_lem_1026 h (polynomial_rings_iff_lem_218 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (matrix_linear_iff_lem_972 (polynomial_rings_iff_lem_218 _) ha _).2 (d0 _)
    have matrix_linear_eq_lem_4104 := (matrix_linear_iff_lem_972 (polynomial_rings_iff_lem_218 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 matrix_linear_eq_lem_4104 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 := e2 _ _ _ _ _ n0 a0 matrix_linear_eq_lem_4104 (prod_eq_lem_376 ha (hW x)) (prod_eq_lem_376 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← matrix_linear_ne_zero_lem_38, ← matrix_linear_ne_zero_lem_38]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, SchemesCurvesNs546.schemes_curves_eq_lem_3852 (A := B 1) (A' := B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (SchemesCurvesNs546.abs_le_lem_1890 r)⟩
    ⟨_, hm _ (SchemesCurvesNs546.abs_le_lem_1890 s)⟩).trans (by rw [key, ← hβ]), matrix_linear_eq_lem_4104] at this

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
