import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.PolynomialRings.HyperbolicMvpolyPoly444Part2
import Proofs.PolynomialRings.HyperbolicTransPart2
import Proofs.ArtinGalois.PolynomialRingsNs1382TransferMatrixLinearEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs1382

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1016 {R L : Type} [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] (φ : R →ₐ[k]
    L)
    {N : ℕ} (S : Fin N → R) (P : MvPolynomial (Fin N) k) : φ (aeval S P) = aeval (fun i => φ (S i))
        P := by
  rw [← AlgHom.comp_apply, comp_aeval]

def mvpolyPolyDef_334 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] K :=
  { mvpolyPolyDef_444 ξ t with
    commutes' := fun c => by
      change mvpolyPolyDef_444 ξ t (algebraMap k _ c) = _
      rw [Polynomial.algebraMap_apply, polynomial_rings_eq_of_mvpoly_poly_lem_1280, poly_eq_of_mvpoly_lem_40]
      exact AlgHom.commutes _ _ }

theorem polynomial_rings_eq_of_mvpoly_poly_lem_326 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_334 ξ t S = mvpolyPolyDef_444 ξ t S := rfl

theorem poly_eq_of_mvpoly_lem_124 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_444 ξ t (Polynomial.C h) = aeval ξ h := poly_eq_of_mvpoly_lem_40 ξ t h

def lift {ι : Type} (a : Fin n → ι) (b : ι) (S : Polynomial (MvPolynomial (Fin n) k)) : MvPolynomial
    ι k :=
  S.eval₂ (rename a).toRingHom (X b)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1150 {ι L : Type} [CommRing L] [Algebra k L] (f : ι → L) (a : Fin n → ι) (b : ι)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aeval f (lift a b S) = S.eval₂ (aeval (f ∘ a)).toRingHom (f b) := by
  change (aeval f).toRingHom (S.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun q => by simp [aeval_rename]
  · simp

variable [Algebra k ℂ]

def mvpolyPolyDef_1434 (p : Space2 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] ℂ :=
  { mvpolyPolyDef_1128 p with
    commutes' := fun c => by
      change mvpolyPolyDef_1128 p (algebraMap k _ c) = _
      simp [mvpolyPolyDef_1128, Polynomial.algebraMap_apply] }

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1392 (p : Space2 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_1434 p S = mvpolyPolyDef_1128 p S := rfl

theorem poly_eq_of_mvpoly_lem_156 (p : Space2 n × ℂ) (h : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_1128 p (Polynomial.C h) = aeval p.1 h := by
  simp [mvpolyPolyDef_1128]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1090 {N : ℕ} (y : Space2 N) (P : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) P) = aeval y P := by
  rw [eval_map, aeval_def]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n}
    (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hdvd⟩, -⟩ := IsConvexMeasureExistsPred82
  intro h0
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact Z.matrix_linear_ne_zero_lem_192 (by rw [hdisc, map_zero])
  have hd : P ∣ Polynomial.C Δ := (hdvd _).1 (by rw [poly_eq_of_mvpoly_lem_40]; exact h0)
  have IsPolyCoeffNatDegLePred6 : P.natDegree = Z.eqn.natDegree := by
    rw [hP, mvpolyPolyMvpolyDef_172, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)]
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hΔ)
  rw [Polynomial.natDegree_C, IsPolyCoeffNatDegLePred6] at h
  exact Z.degree_pos.ne' (Nat.le_zero.mp h)

section CoreArithmeticStruct220

variable {M : ℕ} {C : Cone (M + 1) n} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z :
    CombinatoricsGraphNs30 n}
  {u : ComplexAnalyticNs16 C Z} {x : Fin (M + 1) → K} {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n)
      k)}

omit [Algebra k ℂ] in
theorem polynomial_rings_eq_lem_2684 (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * x i) (i : Fin (M + 1)) :
    mvpolyPolyDef_444 ξ t (S i) = aeval ξ Δ * x i := hS i

omit [Algebra k ℂ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1022 (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * x i) {e : ℕ} {P : MvPolynomial
    (Fin (M + 1)) k}
    (hP : P.IsHomogeneous e) : mvpolyPolyDef_444 ξ t (aeval S P) = aeval ξ Δ ^ e * aeval x P := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_326, polynomial_rings_eq_of_mvpoly_poly_lem_1016]
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_326, polynomial_rings_eq_lem_2684 hS]
  exact matrix_linear_eq_of_mvpoly_poly_lem_186 hP _ x

theorem polynomial_rings_eq_lem_7260 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = mvpolyPolyMvpolyDef_172 (S i)) {p : Space2 n × ℂ} (hp :
    p ∈ Z.matrix_linear_nonempty_lem_12)
    (i : Fin (M + 1)) : mvpolyPolyDef_1128 p (S i) = eval p.1 Z.matrix_linear_eq_lem_10600 * u.core_arithmetic_nonempty_lem p i := by
  have h : u.core_arithmetic_nonempty_lem p i = mvpolyPolyDef_1128 p (S i) / eval p.1 Z.matrix_linear_eq_lem_10600 := by
    simp only [ComplexAnalyticNs16.core_arithmetic_nonempty_lem, CombinatoricsGraphNs30.artin_galois_eq_lem_56, he, pow_one, hnum, polynomial_rings_eq_of_mvpoly_poly_lem_610]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_920 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = mvpolyPolyMvpolyDef_172 (S i)) {p : Space2 n × ℂ}
    (hp : p ∈ Z.matrix_linear_nonempty_lem_12) {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    mvpolyPolyDef_1128 p (aeval S P) = eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) P) := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1392, polynomial_rings_eq_of_mvpoly_poly_lem_1016]
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1392, polynomial_rings_eq_lem_7260 he hnum hp, polynomial_rings_eq_of_mvpoly_poly_lem_1090]
  exact matrix_linear_eq_of_mvpoly_poly_lem_186 hP _ _

end CoreArithmeticStruct220

theorem mvpoly_poly_ne_zero_lem_8 (Y : ArtinGaloisNs80 k K) {C : Cone (Y.M + 1) n} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n} {u : ComplexAnalyticNs16 C Z} (hC : IsMvpolyPolyIffPred36 (k := k) Y.x
        C.matrix_linear_nonempty_lem_12)
    (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = mvpolyPolyMvpolyDef_172 (S i)) (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k} {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1))
        k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (h_ne_zero_hyp_872 : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i))) (ht : t * aeval Y.x B = aeval Y.x (F
        (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : Space2 (Y.M + 1)) (hy : y ∈
        C.matrix_linear_nonempty_lem_12)
    (h_step_hyp_22250 : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) : ∃ p ∈ Z.matrix_linear_nonempty_lem_12, y = y 0 • u.core_arithmetic_nonempty_lem p := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1090] at h_step_hyp_22250
  have hy0 : y 0 ≠ 0 := fun h => h_step_hyp_22250 (by simp [h])
  have h_ne_zero_hyp_662 : aeval y B ≠ 0 := fun h => h_step_hyp_22250 (by simp [h])
  have h_step_hyp_48770 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := Sum.elim F fun i => X
      i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := artin_galois_prop_lem_1834 (Q₁ - Q₂) hG hB1 hC hy (by rw [h_step_hyp_48770]; exact h_ne_zero_hyp_872) h_step_hyp_22250
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : Space2 n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [h_step_hyp_48770, ← hξ i, mul_div_cancel_right₀ _ h_ne_zero_hyp_872]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [h_step_hyp_48770, ← ht, mul_div_cancel_right₀ _ h_ne_zero_hyp_872]
  have h_deriv_hyp_20 : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [h_step_hyp_48770, ← hd, mul_div_cancel_right₀ _ h_ne_zero_hyp_872]
  have zmodDef_48 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = mvpolyPolyDef_778 ξ t P := fun
      P => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1150, hwa, hwb]; rfl
  have matrix_linear_exists_lem_288 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = mvpolyPolyDef_1128 p P := fun
      P => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1150]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := IsConvexMeasureExistsPred82.2.1
  have hD := polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 IsConvexMeasureExistsPred82
  have ha : mvpolyPolyDef_1128 p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [zmodDef_48, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, matrix_linear_exists_lem_288] at h
  have hb' : mvpolyPolyDef_1128 p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, zmodDef_48, aeval_X, h_deriv_hyp_20, poly_eq_of_mvpoly_lem_40, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, matrix_linear_exists_lem_288, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.matrix_linear_eq_lem_10600 ≠ 0 := by
    rw [← IsConvexMeasureExistsPred82.poly_eq_lem_346]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, mvpolyPolyDef_1128 p (S i) = mvpolyPolyDef_1128 p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [h_step_hyp_48770, map_mul, aeval_X, mul_div_cancel_right₀ _ h_ne_zero_hyp_872]
    have h_step_hyp_14044 : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ h_ne_zero_hyp_662
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [zmodDef_48, map_mul, zmodDef_48, aeval_X, hwx, poly_eq_of_mvpoly_lem_40, hS i])
    rwa [matrix_linear_exists_lem_288, map_mul, matrix_linear_exists_lem_288, aeval_X, h_step_hyp_14044] at h
  refine ⟨p, ?_, ?_⟩
  · change abelianHeightsDef_36 Z.eqn p = 0 ∧ eval p.1 Z.matrix_linear_eq_lem_10600 ≠ 0
    exact ⟨by rw [hP, ← polynomial_rings_eq_of_mvpoly_poly_lem_610]; exact ha, hdisc⟩
  · funext i
    have hu : u.core_arithmetic_nonempty_lem p i = y i / y 0 := by
      simp only [ComplexAnalyticNs16.core_arithmetic_nonempty_lem, CombinatoricsGraphNs30.artin_galois_eq_lem_56, he, pow_one, hnum, ← polynomial_rings_eq_of_mvpoly_poly_lem_610, ←
          IsConvexMeasureExistsPred82.poly_eq_lem_346]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [IsConvexMeasureExistsPred82.poly_eq_lem_346])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem norm_le_lem_380 (z : Space2 n) (i : Fin (n + 1)) :
    ‖(Fin.cons 1 z : Fin (n + 1) → ℂ) i‖ ^ 2 ≤ 1 + matrixNormSumDef z := by
  have h0 : 0 ≤ matrixNormSumDef z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa using h0
  · have h := Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
    simp only [Fin.cons_succ]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem witt_subspace_exists_lem_6 (hBD : MvpolyPolyNormStruct) (Y : ArtinGaloisNs80 k K) {C : Cone (Y.M + 1) n}
    {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : CombinatoricsGraphNs30 n} {u : ComplexAnalyticNs16 C Z}
    (IsConvexMeasureExistsPred82 : PolynomialRingsNs1774 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = mvpolyPolyMvpolyDef_172 (S i)) (hS : ∀ i, mvpolyPolyDef_778 ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (h_step_hyp_7254 : AbelianHeightsNs520 k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) A)‖ ^ 2 * matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ^ E ≤
      c * ‖eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + matrixNormSumDef p.1) ^ j := by
  classical
  let h_step_hyp_18122 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let CoreArithmeticNs2796 : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * h_step_hyp_18122 i ^ j)
  have hcons : ∀ i, aeval ξ (h_step_hyp_18122 i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_step_hyp_18122]
  have h_step_hyp_50544 : ∀ (z : Space2 n) i, aeval z (h_step_hyp_18122 i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [h_step_hyp_18122]
  have hdom : ∀ b, Dominates k (fun i => mvpolyPolyDef_444 ξ t (G i)) (mvpolyPolyDef_444 ξ t (CoreArithmeticNs2796 b)) := by
    intro b
    have h := (h_step_hyp_7254 b).polynomial_rings_eq_lem_82 (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1022 hS hB, poly_eq_of_mvpoly_lem_124, map_pow, hcons]
      ring
    · simp only [CoreArithmeticNs2796, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_1022 hS hA, polynomial_rings_eq_lem_2684 hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (CoreArithmeticNs2796 b) G IsConvexMeasureExistsPred82 (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hD : eval p.1 Z.matrix_linear_eq_lem_10600 ≠ 0 := hp.2
  have h_mvpoly_poly_hyp_142 : aeval p.1 Δ = eval p.1 Z.matrix_linear_eq_lem_10600 := by rw [IsConvexMeasureExistsPred82.1, polynomial_rings_eq_of_mvpoly_poly_lem_1090]
  have h_step_hyp_38824 : ∀ b, mvpolyPolyDef_1128 p (CoreArithmeticNs2796 b) = eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ)
      A) *
      (eval p.1 Z.matrix_linear_eq_lem_10600 * u.core_arithmetic_nonempty_lem p b) ^ E := by
    intro b
    simp only [CoreArithmeticNs2796, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_920 he hnum hp hA, polynomial_rings_eq_lem_7260 he hnum hp]
  have h_eq_hyp_2620 : ∀ i, mvpolyPolyDef_1128 p (G i) = eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) B)
      *
      (eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_920 he hnum hp hB, poly_eq_of_mvpoly_lem_156, map_pow, h_step_hyp_50544, h_mvpoly_poly_hyp_142]
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => ‖u.core_arithmetic_nonempty_lem p b‖ ^ 2)
      Finset.univ_nonempty
  have h_step_hyp_46254 : 0 ≤ matrixNormSumDef (u.core_arithmetic_nonempty_lem p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_step_hyp_41780 : matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ≤ (Y.M + 1 : ℝ) * ‖u.core_arithmetic_nonempty_lem p b‖ ^ 2 := by
    calc matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ≤ ∑ _i : Fin (Y.M + 1), ‖u.core_arithmetic_nonempty_lem p b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← polynomial_rings_eq_of_mvpoly_poly_lem_610, h_step_hyp_38824, h_eq_hyp_2620, matrixNormSumDef] at h1
  have hX : ‖eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) A) * (eval p.1 Z.matrix_linear_eq_lem_10600 *
      u.core_arithmetic_nonempty_lem p b) ^ E‖ ^ 2
      = (‖eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ 2) ^ (e + E) * (a * (‖u.core_arithmetic_nonempty_lem p b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * eval (u.core_arithmetic_nonempty_lem p) (map (algebraMap k ℂ) B) *
      (eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ 2) ^ (e + E) := by positivity
  have h2 : a * (‖u.core_arithmetic_nonempty_lem p b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + matrixNormSumDef p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + matrixNormSumDef p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (norm_le_lem_380 p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg
      _)
    (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + matrixNormSumDef p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ h_prod_ne_zero_hyp_6)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have h_le_hyp_7024 : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + matrixNormSumDef p.1) ^ j := pow_nonneg (by linarith) _
  calc a * matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖u.core_arithmetic_nonempty_lem p b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_hyp_46254 h_step_hyp_41780 E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖u.core_arithmetic_nonempty_lem p b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + matrixNormSumDef p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + matrixNormSumDef p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + matrixNormSumDef p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end Arithmetic2.Hyperbolic.PolynomialRingsNs1382

namespace Arithmetic2.Hyperbolic

open PolynomialRingsNs1382 in
theorem polynomial_rings_eq_lem_1052 : IsCoreArithmeticEqPred1836 := by
  intro hBD h_finrank_le_hyp_28 k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC h_step_hyp_61474 hm hj hs h_step_hyp_7254
  classical
  obtain ⟨IsConvexMeasureExistsPred82, he, hnum⟩ := h_step_hyp_61474
  choose S h_step_hyp_55936 hS using hnum
  obtain ⟨e, B, F, hB, hF, h_ne_zero_hyp_872, hz⟩ := mvpoly_poly_exists_lem_122 Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have h_step_hyp_48770 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [h_step_hyp_48770]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := witt_subspace_exists_lem_6 hBD Y IsConvexMeasureExistsPred82 he S h_step_hyp_55936 hS h_step_hyp_7254 (hF (.inr 2)) hB1 hsA
  have matrix_linear_exists_lem_288 := mvpoly_poly_ne_zero_lem_8 Y hC IsConvexMeasureExistsPred82 he S h_step_hyp_55936 hS hB hF h_ne_zero_hyp_872 (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, h_step_hyp_48770]
    exact mul_ne_zero (mul_ne_zero hs h_ne_zero_hyp_872) h_ne_zero_hyp_872
  obtain ⟨S₀, h₀, hh₀, h_eq_hyp_2056⟩ := IsConvexMeasureExistsPred82.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have h_eq_hyp_2282 : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀, fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by
      simpa using h)),
    fun p hp hph => h_finrank_le_hyp_28 Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj matrix_linear_exists_lem_288 hc p hp
        ?_⟩
  have zmodDef_48 : mvpolyPolyDef_444 ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      mvpolyPolyDef_444 ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1022 hS h_eq_hyp_2282, polynomial_rings_eq_of_mvpoly_poly_lem_1280 ξ t S₀, ← h_eq_hyp_2056, poly_eq_of_mvpoly_lem_124, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have h_step_hyp_36812 := IsConvexMeasureExistsPred82.polynomial_rings_eq_of_mvpoly_poly_lem_1086 zmodDef_48 hp
  rw [map_mul (mvpolyPolyDef_1128 p), polynomial_rings_eq_of_mvpoly_poly_lem_920 he h_step_hyp_55936 hp h_eq_hyp_2282, poly_eq_of_mvpoly_lem_156, map_mul (aeval p.1),
      map_pow (aeval p.1),
    show aeval p.1 Δ = eval p.1 Z.matrix_linear_eq_lem_10600 by rw [IsConvexMeasureExistsPred82.1, polynomial_rings_eq_of_mvpoly_poly_lem_1090], ← polynomial_rings_eq_of_mvpoly_poly_lem_1090 p.1 h₀,
    map_mul (map (algebraMap k ℂ))] at h_step_hyp_36812
  intro h0
  rw [h0, mul_zero, zero_mul] at h_step_hyp_36812
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph h_step_hyp_36812.symm

end Arithmetic2.Hyperbolic
