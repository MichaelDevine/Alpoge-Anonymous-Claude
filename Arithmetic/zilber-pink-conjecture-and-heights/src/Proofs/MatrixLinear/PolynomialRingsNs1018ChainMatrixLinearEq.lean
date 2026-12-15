import Proofs.PolynomialRings.PolynomialRingsNs1018ArtinGaloisNs674
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem matrix_linear_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) :
    null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U (j + 1) = null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j ⊔ submodulePrimeDef_4 p n k r τ γ U j :=
  rfl

theorem matrix_linear_eq_of_prime_abs_lem (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (w : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ∀ (j : ℕ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n), F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodulePrimeDef_4 p n k r τ γ U i, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, coeff_ne_zero_of_val_lem => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (coeff_ne_zero_of_val_lem (by rw [h0, map_zero])).elim
  | j + 1, F, hF, coeff_ne_zero_of_val_lem => by
    rw [matrix_linear_eq_of_prime_lem_12] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases polynomial_rings_eq_lem_496 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact coeff_ne_zero_of_val_lem (by rw [map_add, h, polynomial_rings_eq_lem_496, add_zero])
      obtain ⟨i, hi, G, hG, h_ne_zero_hyp_1506⟩ := matrix_linear_eq_of_prime_abs_lem p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_ne_zero_hyp_1506⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, polynomial_rings_eq_lem_496⟩

theorem matrix_linear_prop_of_prime_lem_16 (p : ℕ) [Fact p.Prime] (y : CombinatoricsGraphNs618 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n F) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F := by
  unfold IsCoreArithmeticEqPred10 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_eq_lem_16 (p := p) (S := MatrixLinearNs370.AlgClosureLoc6 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 ht v.1.2 v.2

private theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CombinatoricsGraphNs618 ι κ φ s) : absDef_140 ι κ φ n s l ≤ n := by
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem polynomial_rings_le_lem_560 (k s j : ℕ) : 0 ≤ mvpoly_poly_coeff_le_lem_92 k s j := by
  unfold mvpoly_poly_coeff_le_lem_92 mvpoly_poly_tot_deg_eq_lem_16 polynomialRingsDef_244
  split_ifs
  · exact le_rfl
  · positivity

theorem matrix_linear_le_lem_1268 (k : ℕ) : 0 ≤ polynomialRingsDef_244 k := by
  unfold polynomialRingsDef_244; positivity

theorem matrix_linear_le_lem_734 {k s : ℕ} (hθ : 0 < artinGaloisDef_1422 k s) (j : ℕ) : artinGaloisDef_1422 k s ≤ polynomialRingsDef_974 k s j := by
  unfold polynomialRingsDef_974
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem matrix_linear_le_lem_152 (k s j : ℕ) : artinGaloisDef_1422 k s ≤ sumDef_160 k s j := by
  unfold sumDef_160
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => polynomial_rings_le_lem_560 k s i))
  unfold mvpoly_poly_tot_deg_eq_lem_16; positivity

theorem matrix_linear_le_lem_96 {k s i j : ℕ} (hij : i ≤ j) : polynomialRingsDef_984 k s i ≤ polynomialRingsDef_984 k s j := by
  unfold polynomialRingsDef_984
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (polynomial_rings_le_lem_560 k s 1) (matrix_linear_le_lem_1268 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) := div_nonneg (sq_nonneg _) (by have := matrix_linear_le_lem_1268 k; positivity)
  linarith

private theorem matrix_linear_lt_lem_84 (k : ℕ) : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem abs_eq_lem_234 (hs : 0 < s) : IsAbsLePred118 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrix_linear_ne_zero_lem_760.1.isLt; simp only; omega)
  · trivial


theorem card_le_lem_1220 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : ConvexMeasureNs106 (absDef_140 ι κ φ n s) ≃ Σ l, Fin (absDef_140 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, absDef_140, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_lt_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N := by
    rw [supp_iff_lem_40]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [deg_ne_lem] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem matrix_linear_mem_of_prime_lem_30 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoreArithmeticNs16 K dep} (hR : R ∈ IsSubmoduleAbsLtPred2 p dep K 1 (θ * N)) :
    R ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (μ * N) ∧ R ∈ IsSubmoduleAbsLePred p dep K 1 (μ * N) := by
  have h_le_hyp_15394 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [supp_iff_lem_50]
    intro a ha
    have h1 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a :=
      sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith [(supp_iff_lem_40.1 hR) a ha]
  · rw [supp_iff_lem_50]
    intro a ha
    linarith [(supp_iff_lem_40.1 hR) a ha]
end count

section matrix_linear_prop_lem_442
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_484 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ)
    (hc : TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ IsAbsLePred118 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l] := by
  intro l hl
  have key : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | detDef_26 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [artinGaloisDef_864, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l)) h

theorem matrix_linear_eq_lem_1130 : IsMvpolyPolyPrimeLePred44 := by
  intro h1 h_step_hyp_19634 h1f h2 h_eq_hyp_32 h_step_hyp_48100 ι κ φ _ _ _ n s k hι hκ hφ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    prop_fld_854 hcong core_arithmetic_prop_of_abs_lem_6 val_fld_2332 h_mem_hyp_1694 h_eq_hyp_5914 F hF
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, G, hG, h_ne_zero_hyp_1506⟩ := matrix_linear_eq_of_prime_abs_lem p _ τ γ _ _ s F hF coeff_ne_zero_of_val_lem
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_step_hyp_54720.le
  have hθ := h_step_hyp_54720.pos
  have h_eq_hyp_5494 := h_step_hyp_54720.count
  have h_le_hyp_6952 : (4 * k ^ 2 + 2 * k + 1) * k ≤ PolynomialRingsNs10.sz k := by
    have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le (matrix_linear_lt_lem_84 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_le_hyp_14560 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have h_eq_hyp_8068 := h_eq_hyp_32 ι κ φ n s k hι hκ hφ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 z ρ u g τ γ x p N y' h_eq_hyp_5914 (fun c => (hρ c).1) hu hp hN prop_fld_854
    hcong i' (fun _ => G) (fun _ => hG)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inr (.inl L))))
      (∏ _a : Fin (polynomialRingsDef_1172 k s (i' + 1) N), IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [matrix_linear_prop_of_prime_lem_16 p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_ne_zero_hyp_1506
  have hE := h_step_hyp_19634 p (absDef_140 ι κ φ n s) N y' (.inr (.inl L)) (artinGaloisDef_1422 k s) (polynomialRingsDef_194 κ n x i')
    (∏ _a : Fin (polynomialRingsDef_1172 k s (i' + 1) N), IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n G) matrix_linear_eq_of_mvpoly_poly_lem_12 hθ
    (fun R hR => h_eq_hyp_8068 R
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := φ) κ i') h_le_hyp_1950.le (matrix_linear_le_lem_734 hθ _) hR).1
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := φ) κ i') h_le_hyp_1950.le (matrix_linear_le_lem_152 k s _) hR).2)
  have hL : (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t (.inr (.inl L)) Finset.univ (artinGaloisDef_1422 k s)) :
      ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) = MatrixLinearNs2734 κ n L := by
    simp only [MatrixLinearNs2734, L, abs_eq_lem_234 hs]
  rw [hL] at hE
  have h_eq_hyp_2366 := h_step_hyp_48100 h1 h1f h2 ι κ φ n s k hι hκ hφ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 z ρ u x p N y' dp dq hρ hu hp hN prop_fld_854 hcong
    core_arithmetic_prop_of_abs_lem_6 val_fld_2332 h_mem_hyp_1694 i'
  have h_eq_hyp_822 : submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i') ≤ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n L) := by
    have hsub : IsAbsLePred118 (ι := ι) (φ := φ) κ i' ⊆ IsAbsLePred118 (ι := ι) (φ := φ) κ L := by
      rw [show IsAbsLePred118 (ι := ι) (φ := φ) κ L = Finset.univ from abs_eq_lem_234 hs]; exact Finset.subset_univ _
    have h_eq_hyp_494 := h1f p (absDef_140 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (IsAbsLePred118 (ι := ι) (φ := φ) κ i') (IsAbsLePred118 (ι := ι) (φ := φ) κ L)
      (artinGaloisDef_1422 k s * N) (matrix_linear_prop_of_mvpoly_poly_lem_484 p core_arithmetic_le_lem_1142 z ρ u y' hcong i' L h_le_hyp_14560) hsub
    exact fun Q hQ => h_eq_hyp_494 hQ
  have val_fld_5610 := h1 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n L) (MatrixLinearNs2734 κ n i') (polynomialRingsDef_194 κ n x i')
  have witt_subspace_eq_zero_lem_174 := val_fld_5610.2.2.2.2.1 h_eq_hyp_822
  have h_eq_hyp_6180 := val_fld_5610.2.2.2.2.2.1
  have hcard := card_le_lem_1220 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_le_hyp_6952)).trans hN
  have hR := finrank_card_le_lem_20 (p := p) (dep := absDef_140 ι κ φ n s) (K := MatrixLinearNs370.AlgClosureLoc6 p) hθ h_le_hyp_1950 hb
  have hD := finrank_lt_of_prime_lem p (absDef_140 ι κ φ n s) h_le_hyp_1950
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (artinGaloisDef_1422 k s / 2) ^ Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s)) ≤
      (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (IsSubmoduleAbsLtPred2 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (artinGaloisDef_1422 k s * N)) : ℝ) /
        Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_step_hyp_18696 : polynomialRingsDef_984 k s (i' : ℕ) / (PolynomialRingsNs10.sz k : ℝ) ≤ polynomialRingsDef_984 k s s / (PolynomialRingsNs10.sz k : ℝ) :=
    div_le_div_of_nonneg_right (matrix_linear_le_lem_96 (by simp only [i']; omega)) (matrix_linear_lt_lem_84 k).le
  linarith
end matrix_linear_prop_lem_442

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
