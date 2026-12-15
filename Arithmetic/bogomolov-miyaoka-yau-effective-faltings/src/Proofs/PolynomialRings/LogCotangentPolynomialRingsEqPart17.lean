module
public import Proofs.MatrixLinear.AbelianHeightsNs116TransferPolynomialRingsEq
public import Proofs.AbelianHeights.AbelianHeightsNs116LogHeightLe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace AbelianHeightsNs116
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem tot_deg_prop_of_mvpoly_poly_lem_2 {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_496 {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (h_step_hyp_28838 : ∀ j, ∃ n, (prod_eq_lem_8 (law j o)).IsHomogeneous n) (h_step_hyp_10824 : ∀ j, (prod_eq_lem_8 (law j o)).totalDegree ≤ g)
    (hσ : Homogeneous2 σ) (h_step_hyp_58976 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (mvpolyPolyTotDegDef_6 g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := h_step_hyp_28838 j
    exact tot_deg_prop_of_mvpoly_poly_lem_2 hn 2 (2 * g) b (by norm_num) (by have := h_step_hyp_10824 j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := tot_deg_prop_of_mvpoly_poly_lem_2 hn 1 (2 * g) l one_pos (by have := h_step_hyp_58976 i; omega)
    simpa [mvpolyPolyTotDegDef_6] using this

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_106 (S : MatrixLinearNs708) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : Homogeneous2 σ) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyExistsPred6 S σ) (hL : IsMvpolyPolyPropPred110 S σ law) {e : Fin (S.r + 1) → S.E}
    {h_eq_hyp_7248 : Fin (S.r + 1)} (he : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (he₀ : e h_eq_hyp_7248 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (mvpolyPolyTotDegDef_6 g h_eq_hyp_7248 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases h_step_hyp_32424 : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 x hx h_step_hyp_32424
    have h_step_hyp_23300 : P.ArtinGaloisNs2186 σ := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hP).2 h_step_hyp_32424
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x h_step_hyp_23300 h_step_hyp_23300 hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, h_step_hyp_13926⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 he h0
    have hg : aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) = u := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_202]
      have := congrFun h_step_hyp_13926 h_eq_hyp_7248
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [mvpolyPolyTotDegDef_6, hg, hu, hl]
  · push Not at h_step_hyp_32424
    obtain ⟨i, hi⟩ := h_step_hyp_32424
    exact ⟨.inr (i, l), by simp [mvpolyPolyTotDegDef_6, hi, hl]⟩

private theorem sum_prop_of_mvpoly_poly_lem_8 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * mvpolyPolyTotDegDef_6 g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (mvpolyPolyIdealDef g o law a j) * aeval x (prod_eq_lem_8 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [mvpolyPolyTotDegDef_6, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    mvpolyPolyIdealDef, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem sum_eq_of_mvpoly_poly_lem_108 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (mvpolyPolyMvpolyDef_400 g o law a i l) * D (x l) =
      ∑ j, aeval x (mvpolyPolyIdealDef g o law a j) * mvpolyPolyDef_214 (law j) o i x D := by
  simp only [mvpolyPolyMvpolyDef_400, mvpolyPolyDef_214, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end AbelianHeightsNs116

open MvPolynomial NumberField Module AbelianHeightsNs116 in
theorem polynomial_rings_eq_lem_2948 : IsPolynomialRingsEqPred1392 := by
  intro G G' matrix_eq_zero_lem_168 h_step_hyp_20032 S g m n σ law hΛ hσ IsConvexMeasureExistsPred82 hL hg h_step_hyp_58976 h_step_hyp_10824
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let matrix_linear_le_lem_2468 : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => abelian_heights_prop_of_mvpoly_poly_lem_38 (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : IsMvpolyPolyPropPred110 S σ matrix_linear_le_lem_2468 := by
    have h := witt_subspace_eq_of_mvpoly_poly_lem_468 S hσ hL h_step_hyp_10824
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, matrix_eq_zero_lem_168⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [matrix_linear_le_lem_2468] using matrix_eq_zero_lem_168⟩, fun J l matrix_eq_zero_lem_168 => ?_⟩
    exact hs (eq.symm J) l matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_7622 : ∀ J l, WittSubspaceLawsNs (matrix_linear_le_lem_2468 J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => witt_subspace_prop_of_mvpoly_poly_lem_200 _ _ _
  obtain ⟨h_eq_hyp_7248, e, heC, he⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 S.E)
  have he₀ : e h_eq_hyp_7248 = 1 := heC.2.1
  have h_finrank_le_hyp_42 : ∀ J l, (matrix_linear_le_lem_2468 J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (h_step_hyp_10824 (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (supp_subset_of_mvpoly_poly_lem_4 _ _ _)
  have h_step_hyp_41226 : ∀ J, (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)).totalDegree ≤ g := fun J => (tot_deg_le_of_mvpoly_poly_lem_194 _).trans (h_finrank_le_hyp_42 J h_eq_hyp_7248)
  let f := mvpolyPolyTotDegDef_6 g h_eq_hyp_7248 matrix_linear_le_lem_2468 σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_496 (fun J => ⟨_, (matrix_linear_eq_lem_7622 J h_eq_hyp_7248).witt_subspace_prop_of_mvpoly_poly_lem_202⟩) h_step_hyp_41226 hσ h_step_hyp_58976
  have witt_subspace_eq_zero_lem_174 : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_106 S hσ IsConvexMeasureExistsPred82 hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => h_step_hyp_20032 ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom witt_subspace_eq_zero_lem_174 b
  choose N a ha using hC
  refine ⟨fun i b l => mvpolyPolyMvpolyDef_400 g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' h_eq_hyp_7248 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x h_step_hyp_7720 hxo h_step_hyp_32424
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J) * aeval y (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) ^ 2 = 1 :=
      fun b y hyb h_step_hyp_1906 => sum_prop_of_mvpoly_poly_lem_8 (ha b).1 hyb h_step_hyp_1906
    refine ⟨⟨h_step_hyp_7720, hxo, matrix_linear_eq_zero_lem_770 S hσ IsConvexMeasureExistsPred82 hx0 h_step_hyp_32424⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.value_2 a' o x D), ← hW o x hxo h_step_hyp_32424, Finset.mul_sum]
      simp only [Algebra.smul_def, sum_eq_of_mvpoly_poly_lem_108]
      calc ∑ J, S.ω.value_2 a' o x D * (aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * aeval x (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) ^ 2)
          = ∑ J, aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * (aeval x (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) ^ 2 * S.ω.value_2 a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' h_eq_hyp_7248 i)) * mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [sum_eq_lem_2446 S hΛ hσ IsConvexMeasureExistsPred82 hL' he he₀ hxo h_step_hyp_32424 D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have polynomial_rings_le_lem_1006 : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have h_step_hyp_1906 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [polynomial_rings_le_lem_1006, AbelianHeightsNs116.polynomial_rings_eq_of_mvpoly_poly_lem_662 hd, h_step_hyp_32424 i, mul_zero]
      rw [hΛ b]
      simp only [mvpolyPolyDef_402, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (mvpolyPolyMvpolyDef_400 g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) i l) * D (y l)
      rw [sum_eq_of_mvpoly_poly_lem_108, sum_eq_of_mvpoly_poly_lem_108]
      set t := (x b)⁻¹
      let artinGaloisDef_1498 : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) = t ^ artinGaloisDef_1498 J * aeval x (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) := fun J => by
        rw [polynomial_rings_le_lem_1006]
        exact witt_subspace_eq_of_mvpoly_poly_lem_464 (matrix_linear_eq_lem_7622 J h_eq_hyp_7248) t x
      have h_step_hyp_36240 : ∀ J, mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i y D = t ^ (2 * artinGaloisDef_1498 J) * mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i x D := fun J => by
        rw [polynomial_rings_le_lem_1006]
        exact witt_subspace_eq_of_mvpoly_poly_lem_428 (matrix_linear_eq_lem_7622 J) D h_eq_hyp_7248 i t x
      have hK := fun J J' => matrix_linear_eq_lem_2372 S hσ IsConvexMeasureExistsPred82 hL' he he₀ hx0 h_step_hyp_32424 D J J' i
      have hWx := hW o x hxo h_step_hyp_32424
      have h_exp_norm_hyp := hW b y hyb h_step_hyp_1906
      calc ∑ J, aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i x D
          = (∑ J, aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i x D) *
              ∑ J', aeval y (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J') * aeval y (prod_eq_lem_8 (matrix_linear_le_lem_2468 J' h_eq_hyp_7248)) ^ 2 := by
            rw [h_exp_norm_hyp, mul_one]
        _ = (∑ J, aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * aeval x (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) ^ 2) *
              ∑ J', aeval y (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J') * mvpolyPolyDef_214 (matrix_linear_le_lem_2468 J') h_eq_hyp_7248 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', h_step_hyp_36240 J']
            linear_combination (aeval x (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a o) J) * aeval y (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J') *
              t ^ (2 * artinGaloisDef_1498 J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have h_le_hyp_11494 : 0 ≤ ∑ i, coeffHeight (σ i) := Finset.sum_nonneg fun i _ => log_height_le_of_mvpoly_poly_lem _
    have h_ne_zero_hyp_608 : 0 ≤ ∑ j, ∑ l, coeffHeight (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => log_height_le_of_mvpoly_poly_lem _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, h_step_hyp_21154⟩ : ∃ s : ℝ, s = ∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← h_step_hyp_21154]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have h_step_hyp_61676 : ∀ j l, coeffHeight (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : coeffHeight (law j l) ≤ ∑ l, coeffHeight (law j l) :=
        Finset.single_le_sum (fun l _ => log_height_le_of_mvpoly_poly_lem _) (Finset.mem_univ l)
      have h2 : ∑ l, coeffHeight (law j l) ≤ ∑ j, ∑ l, coeffHeight (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, coeffHeight (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => log_height_le_of_mvpoly_poly_lem _) (Finset.mem_univ j)
      push_cast
      linarith
    have h_le_hyp_13238 : ∀ i, coeffHeight (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : coeffHeight (σ i) ≤ ∑ i, coeffHeight (σ i) :=
        Finset.single_le_sum (fun i _ => log_height_le_of_mvpoly_poly_lem _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, val_fld_5594⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have h_step_hyp_24358 : ∀ j l, AbelianHeightsNs232 C0 s (law j l) := fun j l => by
      have := card_prop_of_tot_deg_lem (h_step_hyp_10824 j l) (h_step_hyp_61676 j l) hs0
      simpa [val_fld_5594, Fintype.card_sum, Fintype.card_fin] using this
    have h_log_height_hyp_40 : ∀ i, AbelianHeightsNs232 C0 s (σ i) := fun i => by
      refine (card_prop_of_tot_deg_lem (h_step_hyp_58976 i) (h_le_hyp_13238 i) hs0).mono ?_ hs0
      simp only [val_fld_5594, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h_step_hyp_55008 : ∀ J l, AbelianHeightsNs232 C0 s (matrix_linear_le_lem_2468 J l) := fun J l => (h_step_hyp_24358 _ _).abelian_heights_prop_of_mvpoly_poly_lem_38 _ _
    obtain ⟨C1, val_fld_5610⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have h_le_hyp_8532 : (C0 + 1) ^ 2 ≤ C1 := by rw [val_fld_5610]; nlinarith
    have h_le_hyp_9152 : C0 ≤ C1 := le_trans (by nlinarith) h_le_hyp_8532
    have h_step_hyp_20084 : ∀ J, AbelianHeightsNs232 C1 s (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)) := fun J => ((h_step_hyp_55008 J h_eq_hyp_7248).prod_eq_lem_8 hs).mono h_le_hyp_8532 hs0
    have hpS : ∀ J i l, AbelianHeightsNs232 C1 s (prod_eq_lem_8 (pderiv (Sum.inl l) (matrix_linear_le_lem_2468 J i))) := fun J i l => by
      have := (((h_step_hyp_55008 J i).mvpoly_poly_eq_of_computable_lem hs (Sum.inl l)).prod_eq_lem_8 hs)
      rw [val_fld_5610]
      exact this.mono (by nlinarith) hs0
    have h_step_hyp_61422 : ∀ J i, AbelianHeightsNs232 C1 s (prod_eq_lem_8 (matrix_linear_le_lem_2468 J i)) := fun J i => ((h_step_hyp_55008 J i).prod_eq_lem_8 hs).mono h_le_hyp_8532 hs0
    obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ : ∃ ArtinGaloisNs674, ArtinGaloisNs674 = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have h_eq_hyp_92 : C1 ≤ ArtinGaloisNs674 := by
      rw [val_fld_1540]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨MatrixLinearNs1582, val_fld_1626⟩ : ∃ MatrixLinearNs1582, MatrixLinearNs1582 = 2 * (ArtinGaloisNs674 + ArtinGaloisNs674) := ⟨_, rfl⟩
    have h_mem_hyp_2486 : ∀ J i l, AbelianHeightsNs232 MatrixLinearNs1582 s (mvpolyPolyMvpolyDef_120 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (h_step_hyp_20084 J)).core_arithmetic_prop_lem_12 hs ((h_step_hyp_61422 J i).mul hs (hpS J h_eq_hyp_7248 l))
      rw [val_fld_1626, val_fld_1540]
      exact this
    obtain ⟨PolynomialRingsNs1868, val_fld_4990⟩ : ∃ PolynomialRingsNs1868, PolynomialRingsNs1868 = ArtinGaloisNs674 + 2 * g := ⟨_, rfl⟩
    have artin_galois_exists_lem_314 : ∀ κ, AbelianHeightsNs232 PolynomialRingsNs1868 s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((h_step_hyp_20084 J).mul hs (h_step_hyp_20084 J)).polynomial_rings_prop_of_mvpoly_poly_lem_16 b' (2 * g - 2 * (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← val_fld_1540] at h
        exact h.mono (C' := PolynomialRingsNs1868) (by rw [val_fld_4990]; omega) hs0
      · have h := (h_log_height_hyp_40 i').polynomial_rings_prop_of_mvpoly_poly_lem_16 l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := PolynomialRingsNs1868) (by rw [val_fld_4990]; have := h_le_hyp_9152.trans h_eq_hyp_92; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have h_lt_hyp_34 : ∑ κ, coeffHeight (f κ) + finrank ℚ S.k ≤ ((K * PolynomialRingsNs1868 + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, coeffHeight (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (PolynomialRingsNs1868 : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (artin_galois_exists_lem_314 κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * PolynomialRingsNs1868 + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((PolynomialRingsNs1868 : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨CoreArithmeticNs646, hD0⟩ : ∃ CoreArithmeticNs646, CoreArithmeticNs646 = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = CoreArithmeticNs646 * (K * PolynomialRingsNs1868 + 1) := ⟨_, rfl⟩
    obtain ⟨PolynomialRingsNs2338, val_fld_3622⟩ : ∃ PolynomialRingsNs2338, PolynomialRingsNs2338 = CoreArithmeticNs646 + H + (CoreArithmeticNs646 + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, AbelianHeightsNs232 PolynomialRingsNs2338 s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : coeffHeight (a b κ) ≤ (H : ℝ) * s := by
        calc coeffHeight (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, coeffHeight (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * PolynomialRingsNs1868 + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_lt_hyp_34 (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := card_prop_of_tot_deg_lem (hd.trans hD0.symm.le) hh' hs0
      rw [val_fld_3622]
      simpa [Fintype.card_fin] using this
    obtain ⟨PolynomialRingsNs2174, h_le_hyp_4848⟩ : ∃ PolynomialRingsNs2174, PolynomialRingsNs2174 = 2 * (S.r + 1 + 1) ^ 2 * (PolynomialRingsNs2338 + 2 * g) := ⟨_, rfl⟩
    have h_step_hyp_60128 : ∀ b J, AbelianHeightsNs232 PolynomialRingsNs2174 s (mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J) := fun b J => by
      have := AbelianHeightsNs232.core_arithmetic_prop_lem_8 hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)).totalDegree)) (C := PolynomialRingsNs2338 + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).polynomial_rings_prop_of_mvpoly_poly_lem_16 b' (2 * g - 2 * (prod_eq_lem_8 (matrix_linear_le_lem_2468 J h_eq_hyp_7248)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := PolynomialRingsNs2338 + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← h_le_hyp_4848] at this
      exact this
    obtain ⟨ArtinGaloisNs1898, h_eq_hyp_8464⟩ : ∃ ArtinGaloisNs1898, ArtinGaloisNs1898 = (PolynomialRingsNs2174 + MatrixLinearNs1582 + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨ArtinGaloisNs714, h_step_hyp_4288⟩ : ∃ ArtinGaloisNs714, ArtinGaloisNs714 = 2 * (Fintype.card ι₁ + 1) ^ 2 * ArtinGaloisNs1898 := ⟨_, rfl⟩
    have artin_galois_eq_lem_10008 : AbelianHeightsNs232 ArtinGaloisNs714 s (mvpolyPolyMvpolyDef_400 g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) i l) := by
      have := AbelianHeightsNs232.core_arithmetic_prop_lem_8 hs Finset.univ
        (f := fun J => mvpolyPolyIdealDef g h_eq_hyp_7248 matrix_linear_le_lem_2468 (a b) J * mvpolyPolyMvpolyDef_120 (matrix_linear_le_lem_2468 J) h_eq_hyp_7248 i l) (C := ArtinGaloisNs1898) fun J _ => by
          rw [h_eq_hyp_8464]
          exact (h_step_hyp_60128 b J).mul hs (h_mem_hyp_2486 J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← h_step_hyp_4288] at this
      exact this
    have hbound : ArtinGaloisNs714 ≤ G' g := by
      have hG := matrix_eq_zero_lem_168.1
      have sqrtNormIntegralDef : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.core_arithmetic_le_lem_262 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.core_arithmetic_le_lem_2840 g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.log_le_lem_14 (sqrtNormIntegralDef le_rfl) (c2 (by norm_num))
      have coreArithmeticDef_1504 : S.r + 1 ≤ G^[3] g := hG.log_le_lem_14 (sqrtNormIntegralDef (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.log_le_lem_14 coreArithmeticDef_1504 coreArithmeticDef_1504
      have matrix_linear_eq_lem_9940 : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem (up e1 (by norm_num)) e2
      have matrix_linear_eq_lem_662 : C0 ≤ G^[6] g := by
        rw [val_fld_5594]
        exact hG.log_le_lem_14 (up e1 (by norm_num)) matrix_linear_eq_lem_9940
      have matrix_linear_eq_lem_8308 : C1 ≤ G^[10] g := by
        rw [val_fld_5610]
        have a1 : C0 + 1 ≤ G^[7] g := hG.log_le_lem_14 matrix_linear_eq_lem_662 (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.artin_galois_le_of_nat_deg_lem a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.log_le_lem_14 a2 (c 8 (by norm_num) (by norm_num))
        exact hG.artin_galois_le_of_nat_deg_lem a3 (c 9 (by norm_num) (by norm_num))
      have core_arithmetic_eq_lem_18972 : ArtinGaloisNs674 ≤ G^[13] g := by
        rw [val_fld_1540]
        have a1 : C1 + C1 ≤ G^[11] g := hG.log_le_lem_14 matrix_linear_eq_lem_8308 matrix_linear_eq_lem_8308
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.log_le_lem_14 a1 (c 11 (by norm_num) (by norm_num))
        exact hG.artin_galois_le_of_nat_deg_lem a2 (c 12 (by norm_num) (by norm_num))
      have h_eq_hyp_5750 : MatrixLinearNs1582 ≤ G^[15] g := by
        rw [val_fld_1626]
        exact hG.tensor_liouville_le_lem_8 (c 14 (by norm_num) (by norm_num)) (hG.log_le_lem_14 core_arithmetic_eq_lem_18972 core_arithmetic_eq_lem_18972)
      have eg : 2 * g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (c2 (by norm_num)) (sqrtNormIntegralDef le_rfl)
      have witt_subspace_eq_lem_2668 : PolynomialRingsNs1868 ≤ G^[14] g := by
        rw [val_fld_4990]
        exact hG.log_le_lem_14 core_arithmetic_eq_lem_18972 (up eg (by norm_num))
      have coreArithmeticDef_660 : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.artin_galois_le_of_nat_deg_lem (hG.log_le_lem_14 (sqrtNormIntegralDef le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have core_arithmetic_eq_lem_2660 : K ≤ G^[4] g := hKP.trans coreArithmeticDef_660
      have artin_galois_ne_zero_lem_828 : CoreArithmeticNs646 ≤ G^[5] g := by
        rw [hD0]
        exact hG.abelian_heights_le_lem_2 coreArithmeticDef_660
      have h_eq_hyp_3380 : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * PolynomialRingsNs1868 ≤ G^[15] g := hG.tensor_liouville_le_lem_8 (up core_arithmetic_eq_lem_2660 (by norm_num)) witt_subspace_eq_lem_2668
        have a2 : K * PolynomialRingsNs1868 + 1 ≤ G^[16] g := hG.log_le_lem_14 a1 (c 15 (by norm_num) (by norm_num))
        exact hG.tensor_liouville_le_lem_8 (up artin_galois_ne_zero_lem_828 (by norm_num)) a2
      have h_eq_hyp_8098 : PolynomialRingsNs2338 ≤ G^[19] g := by
        rw [val_fld_3622]
        have a1 : CoreArithmeticNs646 + H ≤ G^[18] g := hG.log_le_lem_14 (up artin_galois_ne_zero_lem_828 (by norm_num)) h_eq_hyp_3380
        have a2 : CoreArithmeticNs646 + 1 ≤ G^[6] g := hG.log_le_lem_14 artin_galois_ne_zero_lem_828 (c 5 (by norm_num) (by norm_num))
        have a3 : (CoreArithmeticNs646 + 1) ^ (S.r + 1) ≤ G^[7] g := hG.artin_galois_le_of_nat_deg_lem a2 (up coreArithmeticDef_1504 (by norm_num))
        exact hG.log_le_lem_14 a1 (up a3 (by norm_num))
      have h_step_hyp_31906 : PolynomialRingsNs2174 ≤ G^[21] g := by
        rw [h_le_hyp_4848]
        have a1 : PolynomialRingsNs2338 + 2 * g ≤ G^[20] g := hG.log_le_lem_14 h_eq_hyp_8098 (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.log_le_lem_14 coreArithmeticDef_1504 (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem a2 (c 4 (by norm_num) (by norm_num))
        have polynomial_rings_le_lem_1128 : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.tensor_liouville_le_lem_8 (c 5 (by norm_num) (by norm_num)) a3
        exact hG.tensor_liouville_le_lem_8 (up polynomial_rings_le_lem_1128 (by norm_num)) a1
      have h_le_hyp_2366 : ArtinGaloisNs1898 ≤ G^[24] g := by
        rw [h_eq_hyp_8464]
        have a1 : PolynomialRingsNs2174 + MatrixLinearNs1582 ≤ G^[22] g := hG.log_le_lem_14 h_step_hyp_31906 (up h_eq_hyp_5750 (by norm_num))
        have a2 : PolynomialRingsNs2174 + MatrixLinearNs1582 + 1 ≤ G^[23] g := hG.log_le_lem_14 a1 (c 22 (by norm_num) (by norm_num))
        exact hG.artin_galois_le_of_nat_deg_lem a2 (c 23 (by norm_num) (by norm_num))
      have val_fld_532 : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have h_exp_hyp_20 : ArtinGaloisNs714 ≤ G^[25] g := by
        rw [h_step_hyp_4288]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.log_le_lem_14 (val_fld_532.trans core_arithmetic_eq_lem_2660) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.artin_galois_le_of_nat_deg_lem a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.tensor_liouville_le_lem_8 (c 6 (by norm_num) (by norm_num)) a2
        exact hG.tensor_liouville_le_lem_8 (up a3 (by norm_num)) h_le_hyp_2366
      exact matrix_eq_zero_lem_168.lift.le h_exp_hyp_20 (by norm_num)
    exact ⟨artin_galois_eq_lem_10008.1.trans hbound, artin_galois_eq_lem_10008.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end Corollaries.LogCotangent
