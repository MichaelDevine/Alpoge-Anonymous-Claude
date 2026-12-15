import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522Disjoint
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart3

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

namespace CoreArithmeticNs3444

noncomputable def coreArithmeticDef_2086 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def coreArithmeticDef_1904 (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (PolynomialRingsStruct384 (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem abs_lt_lem_42 {n : ℕ} (i : Fin n ⊕ Fin n) : linear_recurrence_eq_of_computable_lem (coreArithmeticDef_1904 n i) = coreArithmeticDef_2086 n i := by
  rcases i with i | i <;> ext j <;> simp [coreArithmeticDef_1904, coreArithmeticDef_2086, linear_recurrence_eq_of_computable_lem, Pi.single_apply] <;> split_ifs <;> simp

theorem core_arithmetic_eq_lem_9550 {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (linear_recurrence_eq_of_computable_lem a) = G (linear_recurrence_eq_of_computable_lem a)) : F = G :=
  (coreArithmeticDef_2086 n).ext fun i => by rw [← abs_lt_lem_42, h]

noncomputable def coreArithmeticDef_348 {n m : ℕ} (f : PolynomialRingsStruct384 (Fin n) →ₗ[ℚ] PolynomialRingsStruct384 (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (coreArithmeticDef_2086 n).constr ℝ fun i => linear_recurrence_eq_of_computable_lem (f (coreArithmeticDef_1904 n i))

theorem core_arithmetic_eq_lem_14078 {n m : ℕ} (f : PolynomialRingsStruct384 (Fin n) →ₗ[ℚ] PolynomialRingsStruct384 (Fin m)) (a : PolynomialRingsStruct384 (Fin n)) : coreArithmeticDef_348 f (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (f a) := by
  have : (coreArithmeticDef_348 f).restrictScalars ℚ ∘ₗ matrixLinearDef_536 = matrixLinearDef_536 ∘ₗ f :=
    (coreArithmeticDef_1904 n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change coreArithmeticDef_348 f (linear_recurrence_eq_of_computable_lem _) = linear_recurrence_eq_of_computable_lem _
      rw [abs_lt_lem_42, coreArithmeticDef_348, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def matrixDef_702 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := convex_measure_exists_lem_240 Ω
  map_add' a b := by
    ext i
    simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def matrixLinearDef_920 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def matrixDef_516 {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end CoreArithmeticNs3444

open CoreArithmeticNs3444 in
theorem core_arithmetic_eq_lem_23456 : CoreArithmeticNs3444 := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ MatrixLinearNs2444 (Fin g)) : (c * k) • p l ∈ MatrixLinearNs2444 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    matrix_exists_lem_108 X.absDef_314 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : PolynomialRingsStruct384 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := core_arithmetic_eq_of_inj_lem_68 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.schemes_curves_eq_lem_248 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.matrixLinearDef_40 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ MatrixLinearNs2444 (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (core_arithmetic_mem_lem_446 fun m hm => (core_arithmetic_eq_lem_9014 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, core_arithmetic_eq_lem_14402, hp.adjoint, keep, core_arithmetic_eq_lem_11608]
  let Y : PolynomialRingsNs1366 h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have polynomial_rings_eq_of_matrix_lem_168 : matrixDef_702 X.Ω ∘ₗ coreArithmeticDef_348 φ = matrixDef_516 M ∘ₗ matrixDef_702 W := core_arithmetic_eq_lem_9550 fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, core_arithmetic_eq_lem_14078]
    exact linear b
  let χ : Hom Y X :=
    { nat_deg_ne_zero_of_coeff_lem := φ
      real := coreArithmeticDef_348 φ
      prop_fld_2090 := core_arithmetic_eq_lem_14078 φ
      linear := ⟨M, fun a => LinearMap.congr_fun polynomial_rings_eq_of_matrix_lem_168 a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (matrixLinearDef_920 g).compl₁₂ (coreArithmeticDef_348 φ) (coreArithmeticDef_348 φ) = matrixLinearDef_920 h := core_arithmetic_eq_lem_9550 fun a => core_arithmetic_eq_lem_9550 fun b => by
    rw [LinearMap.compl₁₂_apply, core_arithmetic_eq_lem_14078, core_arithmetic_eq_lem_14078]
    simp only [matrixLinearDef_920, LinearMap.mk₂_apply]
    rw [core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_15624, isometry]
  have cover : coreArithmeticDef_348 φ ∘ₗ coreArithmeticDef_348 ψ = q := core_arithmetic_eq_lem_9550 fun a => by
    simp only [LinearMap.comp_apply, core_arithmetic_eq_lem_14078]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨coreArithmeticDef_348 ψ x, LinearMap.congr_fun cover x⟩⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
