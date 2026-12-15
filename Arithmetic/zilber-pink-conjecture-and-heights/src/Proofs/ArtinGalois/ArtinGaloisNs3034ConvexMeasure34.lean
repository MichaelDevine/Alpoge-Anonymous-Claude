import Proofs.ArtinGalois.CoreArithmeticNs3718PolynomialRingsNs852
import Proofs.PolynomialRings.CoreArithmeticNs2980PolyTotDeg
import Proofs.PolynomialRings.HPolynomialRingsEqPart3
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.ArtinGaloisNs3034
open PureShimura K PolynomialRingsNs2102
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem convexMeasureDef_34 {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : ContainsSpecialLinear b)
    (l : r + m + n ≤ b) (d : IsArtinGaloisEqPred1512 b (· ∈ Y)) (p : PolynomialRingsNs8 b Φ) :
    IsArtinGaloisEqPred1512 (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨show r ≤ b by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) m 0 := ⟨show m ≤ b by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) d).comp
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) p
  exact polynomial_rings_prop_of_abs_lem_6 B
theorem matrix_linear_eq_lem_1810 (lv : PureShimura.F.CanonicalHeights) (de : IsAnalyticDerivExistsPred) : IsArtinGaloisLePred78 := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d mvpolyPolyIdealDef_138 ⟨-, -, -, -, tr⟩ ⟨absDef_232, -⟩
  have lw : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, θ (arithmeticAction γ y) = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have IsMvpolyPolyCoeffNeZeroPred : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, PolynomialRingsNs2102.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (absDef_232 y v s s0)).1
  refine P.matrix_linear_eq_lem_5486 (?_ : IsArtinGaloisEqPred1512 (A 1 b) _) ((coreArithmeticDef_2880 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := convexMeasureDef_34 (n := 0) B (by omega) d mvpolyPolyIdealDef_138 _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((IsMvpolyPolyCoeffNeZeroPred y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [artinGaloisDef_98]⟩
  obtain ⟨q, hq⟩ := (IsMvpolyPolyCoeffNeZeroPred y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (((lv D M).1 γ).1 g).1 hy
  have w : D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨arithmeticAction γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (arithmeticAction γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (arithmeticAction γ y) p ^ 1 * θ (arithmeticAction γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem deriv_eq_lem_18 {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : ContainsSpecialLinear b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : IsArtinGaloisEqPred1512 b (· ∈ Y)) (p : ∀ m, PolynomialRingsNs8 b (a m)) :
    IsArtinGaloisEqPred1512 (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨show r ≤ b by omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) d).comp
  have := fun m => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (p m)
  exact polynomial_rings_prop_of_abs_lem_6 B
theorem matrix_linear_eq_lem_11942 : IsCardLePred100 := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.matrix_linear_eq_lem_5486 (?_ : IsArtinGaloisEqPred1512 (A 1 b) _) ((coreArithmeticDef_2880 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, linear_recurrence_eq_lem_96, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := deriv_eq_lem_18 (Y := {w | IsPolynomialRingsExistsPred280 D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, ideal_zmod_eventually_lem⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have mvpolyPolyDef_950 := pow_ne_zero l ideal_zmod_eventually_lem
  have x0 := mul_ne_zero linear_recurrence_eq_lem_96 (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero ideal_zmod_eventually_lem mvpolyPolyDef_950))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) mvpolyPolyDef_950), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem separable_eq_lem_16 (fl : K.IsPolyDiscrFinrankExistsPred2) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) : CoreArithmeticNs1006 := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | PolynomialRingsNs410 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 3) z} ((coreArithmeticDef_2880 B).abs_lt_lem_418 3) fun _ h => h
  have matrixLinearDef_486 := PolynomialRingsNs274.matrix_linear_le_lem_576 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (PolynomialRingsNs274.polynomial_rings_le_lem_1476 h (PolynomialRingsNs274.matrix_linear_le_lem_576 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have combinatoricsGraphDef_88 := fun G : MvPolynomial (Fin r) ℂ => MatrixLinearNs1644.combinatoricsGraphDef_88 (c := (coreArithmeticDef_2880 B).convex_measure_le_lem_54 4) (G := G) norm_le_lem_130 a3 (absDef (coreArithmeticDef_2880 B) _ 9) (absDef (coreArithmeticDef_2880 B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, MatrixLinearNs466 b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, MatrixLinearNs466 (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Q.H.IsZmodZmodExistsPred B h.card (TensorLiouvilleNs194.PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_444 B p0 p1 p2) u
    (combinatoricsGraphDef_88 G witt_subspace_eq_lem_336).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [core_arithmetic_exists_lem_182])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans matrixLinearDef_486, h.form.imp fun _ u => ⟨u.1, u.2.1.trans matrixLinearDef_486, u.2.2⟩, h.ne, h.sep,
    MatrixLinearNs1644.artin_galois_eq_zero_lem_728 (PolynomialRingsNs274.polynomial_rings_le_lem_1476 a1 ((coreArithmeticDef_2880 B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end PureShimuraBounds.CoreArithmeticNs3718.ArtinGaloisNs3034
