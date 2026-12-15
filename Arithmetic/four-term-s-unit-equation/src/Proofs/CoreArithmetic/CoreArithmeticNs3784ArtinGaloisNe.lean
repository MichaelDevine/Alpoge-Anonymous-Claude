import Proofs.CoreArithmetic.CoreArithmeticCoreNsCoreAbelianHeights396
import Proofs.CoreArithmetic.CoreArithmeticNs1250CoreArithmeticLe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs3784
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090 Arithmetic2.ArtinGaloisNs780.CoreArithmeticCoreNs

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem artin_galois_ne_zero_lem_628 {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  prod_mem_lem_284 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, matrix_linear_eq_zero_lem_146])
    (by rw [hu.2, norm_eventually_lem_12])

theorem core_arithmetic_ne_zero_lem_592 (S : CoreArithmeticNs212 2 K F D) {t : F} (ht : t ≠ 0) : matrixLinearDef_900 (max 1 (S.polynomial_rings_lt_lem_158 t)) = max 0 (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t)) := by
  have mkPlacedTensor : S.polynomial_rings_lt_lem_158 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.polynomial_rings_lt_lem_158 t) 1 with h | h
  · rw [max_eq_left h, matrix_linear_eq_zero_lem_146, max_eq_left (abs_ne_zero_lem_216 mkPlacedTensor h)]
  · have := CoreArithmeticNs1250.core_arithmetic_le_lem_1328 one_ne_zero mkPlacedTensor h
    rw [matrix_linear_eq_zero_lem_146] at this
    rw [max_eq_right h, max_eq_right this]

theorem abs_ne_zero_lem_128 (S : CoreArithmeticNs212 2 K F D) (t : F) : IsPolynomialRingsIffPred48 (max 1 (S.polynomial_rings_lt_lem_158 t)) = 0 := by
  rcases le_total (S.polynomial_rings_lt_lem_158 t) 1 with h | h
  · rw [max_eq_left h, norm_eventually_lem_12]
  · rw [max_eq_right h, S.prop_fld_810]

theorem core_arithmetic_le_lem_3530 (S : CoreArithmeticNs212 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : val_exists_lem S g t k ≤ 0) :
    S.polynomial_rings_lt_lem_158 g ≤ max 1 (S.polynomial_rings_lt_lem_158 t) ^ k := by
  have mvpolyPolySuppDef_90 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have MatrixLinearNs2886 : max 1 (S.polynomial_rings_lt_lem_158 t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold val_exists_lem at h
  have l : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) ≤ matrixLinearDef_900 (max 1 (S.polynomial_rings_lt_lem_158 t) ^ k) := by rw [card_eq_lem_550 MatrixLinearNs2886, core_arithmetic_ne_zero_lem_592 S ht]; linarith
  refine (artin_galois_le_of_val_lem mvpolyPolySuppDef_90 (pow_ne_zero _ MatrixLinearNs2886)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [abs_ne_zero_lem_230 MatrixLinearNs2886, abs_ne_zero_lem_128, mul_zero, S.prop_fld_810]⟩

section core_arithmetic_prop_of_norm_lem_14
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem norm_ne_zero_lem_60 {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem core_arithmetic_prop_of_norm_lem_14 (C : Complex 2 K F D base sum_eq_lem_2612) (core : Core C) (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158)
    (hs : ConvexMeasureNs30 D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : convex_measure_le_lem_54 (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {sumDef_200 core_arithmetic_le_lem_1694 : F} (hy0 : sumDef_200 ∈ CoreArithmeticNs912 K (a 1) 3)
    (hy1 : core_arithmetic_le_lem_1694 ∈ CoreArithmeticNs912 K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, polynomialRingsDef_1072 D a la i j ∈ base) (hyb : sumDef_200 ∈ base ∧ core_arithmetic_le_lem_1694 ∈ base)
    (hT : ∀ δ, a 1 ∈ sum_eq_lem_2612 δ ∧ (a 1)⁻¹ ∈ sum_eq_lem_2612 δ ∧ ι (8 * κ / π) ∈ sum_eq_lem_2612 δ ∧ (∀ i, a i ∈ sum_eq_lem_2612 δ) ∧
      (∀ i j, polynomialRingsDef_1072 D a la i j ∈ sum_eq_lem_2612 δ) ∧ (ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π ∈ sum_eq_lem_2612 δ ∧
      (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π ∈ sum_eq_lem_2612 δ) :
    ∃ θ < 0, CoreArithmeticNs1250.ConvexMeasureNs1988 C (fun δ => (ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π) (a 1) 3 θ ∧
      CoreArithmeticNs1250.ConvexMeasureNs1988 C (fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) (a 1) 3 θ := by
  have n := hs.IsSubmoduleMatrixMatrixIffPred.ne
  have matrix_linear_exists_lem_1318 := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016 1 3 (by decide) (by
    rw [mvpoly_poly_coeff_ne_zero_lem, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have poly_prop_of_coeff_lem_4 : ∀ z i, (C.S z).polynomial_rings_lt_lem_158 (a i) ≤ max 1 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) := fun z i => by
    have := matrix_linear_prop_of_diff_lem_2 C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (core_arithmetic_mem_lem_514 hs i)
      (fun x hx => abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 (n i)) (core_arithmetic_le_lem_2368 (C.S x) hx hs i)) z
    simpa using core_arithmetic_le_lem_3530 (C.S z) 1 (n i) matrix_linear_exists_lem_1318 this
  have bp : ∀ z i j, (C.S z).polynomial_rings_lt_lem_158 (polynomialRingsDef_1072 D a la i j) ≤ max 1 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show polynomialRingsDef_1072 D a la i i = 0 by simp [polynomialRingsDef_1072, mvpoly_poly_coeff_ne_zero_lem]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : polynomialRingsDef_1072 D a la i j ≠ 0 := div_ne_zero (hs.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016 j i (Ne.symm hij)) hla
    have := matrix_linear_prop_of_diff_lem_2 C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (core_arithmetic_exists_lem_404 hs i j)
      (fun x hx => abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact core_arithmetic_le_lem_3530 (C.S z) 2 p0 matrix_linear_exists_lem_1318 this
  have h_step_hyp_1816 : ∀ u : Valuation F Γ, Place K u → u (ι κ) ≤ 1 := fun u hu => by
    have := CoreArithmeticNs912.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have h_step_hyp_31032 : ∀ δ, (fun δ => (ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π) δ ∈ sum_eq_lem_2612 δ ∧ a 1 ∈ sum_eq_lem_2612 δ ∧
      (a 1)⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have h_step_hyp_14900 : ∀ δ, (fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) δ ∈ sum_eq_lem_2612 δ ∧ a 1 ∈ sum_eq_lem_2612 δ ∧
      (a 1)⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have h_step_hyp_32846 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π) δ ∈ R := fun R hR δ h_lt_hyp_582 => by
    have hm := core_arithmetic_mem_lem_292 R δ h_lt_hyp_582 (fun i => hR _ (hab i)) 3
    exact norm_ne_zero_lem_60 (R.sub_mem (norm_ne_zero_lem_60 (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have h_step_hyp_21610 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) δ ∈ R := fun R hR δ h_lt_hyp_582 => by
    have hm := core_arithmetic_mem_lem_292 R δ h_lt_hyp_582 (fun i => hR _ (hab i)) 1
    show (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π ∈ R
    rw [show -(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) = -(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact norm_ne_zero_lem_60 (R.sub_mem (norm_ne_zero_lem_60 (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have h_step_hyp_28674 : ∀ (δ : F → F) (u : Valuation F Γ), Place K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨core_arithmetic_ne_zero_lem_70, -⟩ := core_arithmetic_le_lem_4992 hs δ u hu hδ
    show u ((ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / ι la - sumDef_200) / ι π) ≤ _
    rw [map_div₀, artin_galois_ne_zero_lem_628 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, artin_galois_ne_zero_lem_628 hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_step_hyp_1816 u hu) core_arithmetic_ne_zero_lem_70
      _ = max 1 (u (a 1)) ^ 3 := by rw [artin_galois_ne_zero_lem_628 hu hs.ne, one_mul, one_mul]
  have h_step_hyp_2648 : ∀ (δ : F → F) (u : Valuation F Γ), Place K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := core_arithmetic_le_lem_4992 hs δ u hu hδ
    show u ((-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) ≤ _
    rw [show -(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) = -(ι κ * (CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, artin_galois_ne_zero_lem_628 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, artin_galois_ne_zero_lem_628 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (h_step_hyp_1816 u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [artin_galois_ne_zero_lem_628 hu hs.ne, one_mul, one_mul]
  by_cases h_le_hyp_5262 : κ = 0
  · subst h_le_hyp_5262
    refine ⟨-1, by norm_num, ⟨h_step_hyp_31032, h_step_hyp_32846, h_step_hyp_28674, fun z d => Or.inl ?_⟩, ⟨h_step_hyp_14900, h_step_hyp_21610, h_step_hyp_2648, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have h_dvd_hyp_98 : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have h_ne_zero_hyp_628 : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero h_dvd_hyp_98 h_le_hyp_5262) hπ
  have hcc : ∀ z, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (ι (8 * κ / π))) = matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (ι (8 * κ / π))) = matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := matrixLinearDef_900 ((C.S C.root).polynomial_rings_lt_lem_158 (ι (8 * κ / π))) with hθ
  have h_step_hyp_21924 : ∀ z, (C.S z).polynomial_rings_lt_lem_158 (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_ne_zero_hyp_628)
  have core_arithmetic_exists_lem_50 : θ < 0 := by
    have core_arithmetic_le_lem_2090 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (core_arithmetic_ne_zero_lem_606 _).le hμ 4
      rwa [core_arithmetic_lt_lem_134 _ 4 1 (by norm_num), pow_one] at this
    have h_ne_zero_hyp_1104 : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), h_ne_zero_hyp_1104]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have abelianHeightsDef_260 := norm_exists_lem_62 (hN C.root) lt
    rw [map_one, Valuation.map_one] at abelianHeightsDef_260
    rcases (abs_ne_zero_lem_216 (h_step_hyp_21924 _) abelianHeightsDef_260.le).lt_or_eq with h | h
    · exact h
    · exact absurd (prod_mem_lem_284 (h_step_hyp_21924 _) one_ne_zero (by rw [h, matrix_linear_eq_zero_lem_146]) (by rw [(C.S C.root).prop_fld_810, norm_eventually_lem_12])) abelianHeightsDef_260.ne
  have h_ne_zero_hyp_1632 : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 h_dvd_hyp_98
  have h_step_hyp_4278 : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).polynomial_rings_lt_lem_158 m ≤ (C.S z).polynomial_rings_lt_lem_158 (ι (8 * la)) * max 1 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) ^ 3 →
      (C.S z).polynomial_rings_lt_lem_158 x = 0 ∨ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 x) ≤ θ + (3 : ℕ) * max 0 (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have CoreArithmeticNs2152 : max 1 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have core_arithmetic_le_lem_5186 : (C.S z).polynomial_rings_lt_lem_158 (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero h_dvd_hyp_98 hs.ne))
    have b : (C.S z).polynomial_rings_lt_lem_158 x ≤ (C.S z).polynomial_rings_lt_lem_158 (ι (8 * κ / π)) * max 1 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) ^ 3 := by
      rw [hx, (C.S z).polynomial_rings_lt_lem_158.map_mul, map_div₀ (C.S z).polynomial_rings_lt_lem_158]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 core_arithmetic_le_lem_5186), mul_comm]; exact hm
    have := CoreArithmeticNs1250.core_arithmetic_le_lem_1328 ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (h_step_hyp_21924 z) (pow_ne_zero _ CoreArithmeticNs2152)) b
    rw [artin_galois_le_lem_1172 (h_step_hyp_21924 z) (pow_ne_zero _ CoreArithmeticNs2152), card_eq_lem_550 CoreArithmeticNs2152, core_arithmetic_ne_zero_lem_592 (C.S z) matrix_linear_exists_lem_1318, hcc z] at this
    exact this
  refine ⟨θ, core_arithmetic_exists_lem_50, ⟨h_step_hyp_31032, h_step_hyp_32846, h_step_hyp_28674, fun z d => ?_⟩, ⟨h_step_hyp_14900, h_step_hyp_21610, h_step_hyp_2648, fun z d => ?_⟩⟩
  · have matrix_linear_exists_of_lin_indep_matrix_lem := (core_arithmetic_le_lem_6078 (C.S z) hs _ (le_max_left _ _) (poly_prop_of_coeff_lem_4 z) (bp z) d).1
    refine h_step_hyp_4278 z _ _ ?_ matrix_linear_exists_of_lin_indep_matrix_lem
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have matrix_linear_exists_of_lin_indep_matrix_lem := (core_arithmetic_le_lem_6078 (C.S z) hs _ (le_max_left _ _) (poly_prop_of_coeff_lem_4 z) (bp z) d).2
    have e := h_step_hyp_4278 z (-((fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * ι la) - core_arithmetic_le_lem_1694) / ι π) (C.S z).δ0)) _ ?_ matrix_linear_exists_of_lin_indep_matrix_lem
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end core_arithmetic_prop_of_norm_lem_14

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs3784
