import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix MvPolynomial
open CoreArithmeticNs3762 (WittSubspaceNs8)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : WittSubspaceNs8} {n N : ℕ}

theorem artin_galois_eq_lem_6042 (P : MatrixLinearNs1610 A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : IsPolynomialRingsEqPred490 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [MatrixLinearNs1610.ad, cont_eq_lem_14, Matrix.sum_apply, map_sum]

theorem matrix_eq_lem_380 (L : MatrixMatrixSumStruct N) (ψ : B →+* B') (x : IsPolynomialRingsEqPred490 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem artin_galois_lt_lem_908 (ψ : B →+* B') : (convexMeasureDef_422 s B).map ψ = convexMeasureDef_422 s B' := by
  ext i j; by_cases h : i = j <;> simp [convexMeasureDef_422, diagonal_apply, h]

theorem sum_eq_lem_1354 (g : CoreArithmeticNs1920 N B) (x : IsPolynomialRingsEqPred490 N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem sum_eq_lem_1538 (L : MatrixMatrixSumStruct N) (g : CoreArithmeticNs1920 N B) (x : IsPolynomialRingsEqPred490 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem artin_galois_prop_lem_1306 {P : MatrixLinearNs1610 A s.N n} {φ : A →+* B} {g : CoreArithmeticNs1920 s.N B} (h : ArtinGaloisNs1534 P φ g) (ψ : B →+* B') :
    ArtinGaloisNs1534 P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, matrix_eq_lem_380] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [MatrixLinearNs1610.ad, cont_eq_lem_14, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [MatrixLinearNs1610.ad, cont_eq_lem_14, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [sum_eq_lem_1538, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, artin_galois_eq_lem_6042, artin_galois_lt_lem_908] at e
    simpa [Function.comp_def] using e

theorem mvpoly_poly_eq_lem_1036 (g : CoreArithmeticNs1920 N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (artin_galois_le_lem_2234 (Int.castRingHom B) g Q) = artin_galois_le_lem_2234 (Int.castRingHom B') (g.map ψ) Q := by
  unfold artin_galois_le_lem_2234
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem artin_galois_prop_of_mvpoly_poly_lem_202 {P : MatrixLinearNs1610 A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : CoreArithmeticNs1920 s.N B}
    (h : MatrixLinearNs62 P 𝒬 φ g) (ψ : B →+* B') : MatrixLinearNs62 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨artin_galois_prop_lem_1306 h.1 ψ, fun Q hQ => ?_⟩
  rw [← mvpoly_poly_eq_lem_1036, h.2 Q hQ, MvPolynomial.map_map]

theorem artin_galois_eq_of_mvpoly_poly_lem_218 (a b : CoreArithmeticNs1920 N B) (Q : MvPolynomial (Fin N) ℤ) :
    artin_galois_le_lem_2234 (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (artin_galois_le_lem_2234 (Int.castRingHom B) a Q) := by
  unfold artin_galois_le_lem_2234
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem mvpoly_poly_eq_lem_794 (Q : MvPolynomial (Fin N) ℤ) :
    artin_galois_le_lem_2234 (Int.castRingHom B) (1 : CoreArithmeticNs1920 N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold artin_galois_le_lem_2234
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvpoly_poly_eq_lem_1540 (g : CoreArithmeticNs1920 N B) (Q : MvPolynomial (Fin N) ℤ) :
    artin_galois_le_lem_2234 (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold artin_galois_le_lem_2234
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem artin_galois_eq_lem_1806 {P : MatrixLinearNs1610 A s.N n} {φ : A →+* B} {g g' : CoreArithmeticNs1920 s.N B} (hg : ArtinGaloisNs1534 P φ g) (hg' : ArtinGaloisNs1534 P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * convexMeasureDef_422 s B = convexMeasureDef_422 s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with core_arithmetic_eq_lem_15176
    have hy : y = g' *ᵥ v := by rw [core_arithmetic_eq_lem_15176, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← core_arithmetic_eq_lem_15176]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : convexMeasureDef_422 s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * convexMeasureDef_422 s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = convexMeasureDef_422 s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem artin_galois_prop_lem_2432 {P : MatrixLinearNs1610 A s.N n} {φ : A →+* B} {g h : CoreArithmeticNs1920 s.N B} (hg : ArtinGaloisNs1534 P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * convexMeasureDef_422 s B = convexMeasureDef_422 s B * h) :
    ArtinGaloisNs1534 P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem artin_galois_eq_lem_1476 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem artin_galois_iff_lem_732 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : CoreArithmeticNs1920 s.N k) :
    u * convexMeasureDef_422 s k = convexMeasureDef_422 s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [convexMeasureDef_422, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact artin_galois_eq_lem_1476 h2 _ _ this
  · intro hc
    ext i j
    simp only [convexMeasureDef_422, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem artin_galois_eq_lem_8918 : IsSchemesCurvesEqPred146 := by
  intro h_step_hyp_28700 h_step_hyp_49380 h_step_hyp_20490 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_26568, hk⟩ := h_step_hyp_49380 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, h_eq_hyp_5802, hw⟩ := sh.submodule_eq_lem_354
  obtain ⟨⟨artinGaloisDef_324, hI⟩, -, -⟩ := sh.inv
  obtain ⟨artinGaloisDef_1328, -, h_step_hyp_54720⟩ := h_step_hyp_28700 s.N l H h_eq_hyp_5802
  refine ⟨N₁ * 2 * artinGaloisDef_324.factorial * artinGaloisDef_1328.factorial, by positivity, ?_⟩
  intro p e hp h_dvd_hyp_62 he k _ _ _ x hx
  have coeff_ne_zero_of_val_lem : ∀ m : ℕ, m ∣ N₁ * 2 * artinGaloisDef_324.factorial * artinGaloisDef_1328.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact h_dvd_hyp_62 (h0.trans hm)
  have h_ne_zero_hyp_362 : (N₁ : k) ≠ 0 := coeff_ne_zero_of_val_lem _ ⟨2 * artinGaloisDef_324.factorial * artinGaloisDef_1328.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem 2 ⟨N₁ * artinGaloisDef_324.factorial * artinGaloisDef_1328.factorial, by ring⟩
  have h_mem_hyp_3966 : (artinGaloisDef_324.factorial : k) ≠ 0 := coeff_ne_zero_of_val_lem _ ⟨N₁ * 2 * artinGaloisDef_1328.factorial, by ring⟩
  have prop_fld_2202 : (artinGaloisDef_1328.factorial : k) ≠ 0 := coeff_ne_zero_of_val_lem _ ⟨N₁ * 2 * artinGaloisDef_324.factorial, by ring⟩
  have h_step_hyp_54186 : MatrixLinearNs1452.ConvexMeasureSitesNs2 artinGaloisDef_324 (⊤ : Subring k) := ⟨(artinGaloisDef_324.factorial : k)⁻¹, trivial, inv_mul_cancel₀ h_mem_hyp_3966⟩
  have h_step_hyp_19910 : MatrixLinearNs1452.ConvexMeasureSitesNs2 artinGaloisDef_1328 (⊤ : Subring k) := ⟨(artinGaloisDef_1328.factorial : k)⁻¹, trivial, inv_mul_cancel₀ prop_fld_2202⟩
  obtain ⟨hex, huniq⟩ := hk k x h_ne_zero_hyp_362
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set MatrixLinearNs718 : k →+* k := iterateFrobenius k p e with h_step_hyp_29122
  have h_step_hyp_39358 : ∀ a, MatrixLinearNs718 a = a ^ p ^ e := fun a => by simp [MatrixLinearNs718, iterateFrobenius_def]
  have h_ne_zero_hyp_1302 : MatrixLinearNs718.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, h_step_hyp_39358, hx]
  have constantH : MatrixLinearNs62 P 𝒬 x (g.map MatrixLinearNs718) := by
    have := artin_galois_prop_of_mvpoly_poly_lem_202 hg MatrixLinearNs718
    rwa [h_ne_zero_hyp_1302] at this
  obtain ⟨h_eq_hyp_4496, h_abs_le_hyp_170, huG⟩ := artin_galois_eq_lem_1806 hg.1 constantH.1
  have h_eq_hyp_4166 : IsUnit (g.map MatrixLinearNs718).det := (isUnit_iff_isUnit_det _).mp constantH.1.1
  have h_step_hyp_36160 : ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) (g * (g.map MatrixLinearNs718)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [artin_galois_eq_of_mvpoly_poly_lem_218, hg.2 Q hQ, ← constantH.2 Q hQ, ← artin_galois_eq_of_mvpoly_poly_lem_218, mul_nonsing_inv _ h_eq_hyp_4166, mvpoly_poly_eq_lem_794]
  have h_step_hyp_37866 := hI k h_step_hyp_54186 (g * (g.map MatrixLinearNs718)⁻¹)
  have h_step_hyp_33580 : g * (g.map MatrixLinearNs718)⁻¹ ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) ⊤ := by
    rw [h_step_hyp_37866.2 μ]
    refine ⟨h_step_hyp_37866.1.2 ⟨⟨h_eq_hyp_4496, by rw [← hL]; exact h_abs_le_hyp_170⟩, h_step_hyp_36160⟩, fun i j hij => ?_⟩
    have e1 := (artin_galois_iff_lem_732 h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, h_step_hyp_13198, ht⟩ := h_step_hyp_54720 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) k MatrixLinearNs718 (p ^ e) 1 hq h_step_hyp_19910 (fun a => by simp [h_step_hyp_39358])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ h_step_hyp_33580
  have h_le_hyp_15188 := hI k h_step_hyp_54186 t
  obtain ⟨h_le_hyp_7066, h_step_hyp_57022⟩ := (h_le_hyp_15188.2 μ).1 h_step_hyp_13198
  obtain ⟨⟨htU, htA⟩, h_step_hyp_22374⟩ := h_le_hyp_15188.1.1 h_le_hyp_7066
  have h_step_hyp_43536 : t * convexMeasureDef_422 s k = convexMeasureDef_422 s k * t := (artin_galois_iff_lem_732 h2 t).2 fun i j hij => by
    have e1 := h_step_hyp_57022 i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : MatrixLinearNs62 P 𝒬 x (t * g) := by
    refine ⟨artin_galois_prop_lem_2432 hg.1 ⟨htU, by rw [hL]; exact htA, h_step_hyp_43536⟩, fun Q hQ => ?_⟩
    rw [artin_galois_eq_of_mvpoly_poly_lem_218, h_step_hyp_22374 Q hQ, ← mvpoly_poly_eq_lem_1540, hg.2 Q hQ]
  have hfix : (t * g).map MatrixLinearNs718 = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map MatrixLinearNs718 = t * (g * (g.map MatrixLinearNs718)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ h_eq_hyp_4166, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, h_step_hyp_306⟩ := huniq (t * g) hg'
  have polynomial_rings_eq_lem_5492 : MatrixLinearNs718.comp y = y := h_step_hyp_306 _ ⟨by rw [RingHom.comp_assoc, hy1, h_ne_zero_hyp_1302], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have polynomial_rings_eq_lem_3176 : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) polynomial_rings_eq_lem_5492
    simpa [h_step_hyp_39358] using e1
  obtain ⟨R', _, ψ, y', het, hy', h_step_hyp_18586⟩ := h_step_hyp_20490 A R k ι y p e hp he polynomial_rings_eq_of_mvpoly_poly_lem_560 polynomial_rings_eq_lem_3176
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, artin_galois_prop_of_mvpoly_poly_lem_202 h_step_hyp_26568 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], h_step_hyp_18586⟩

end PureShimura.MatrixLinearNs2048
