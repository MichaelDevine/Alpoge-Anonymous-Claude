import Proofs.MatrixLinear.MatrixLinearNs748Approx
import Proofs.ArtinGalois.MatrixLinearNs748ArtinGalois1316

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854
open OptimalSubvarieties.MatrixLinearNs1842 (combinatorics_graph_mem_lem_360 PolynomialRingsNs2078 absDef_560 IsMvpolyPolyCoeffNeZeroPred ht PolynomialRingsNs1702 CardStruct)
open MatrixLinearNs790 (InjTypeclass matrixMatrixDef_106)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem card_le_lem_158 (h0 : CardStruct) {κ : Type} [Fintype κ] {k : MatrixLinearNs1842.AlgClosureLoc10} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = IsMvpolyPolyCoeffNeZeroPred x i) : 0 ≤ ht y ∧ absDef_560 (IsMvpolyPolyCoeffNeZeroPred x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (IsMvpolyPolyCoeffNeZeroPred x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem finrank_exists_lem_74 (h0 : CardStruct) (h1 : AbelianHeightsNs24) {M : ℕ} {𝒯} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) : ∃ a : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : MatrixLinearNs1842.AlgClosureLoc10) [NumberField k]
    y (γ : IsMultiplicativeSpectrumPoint (g + r)) (X : ℕ), PolynomialRingsNs1702 M T k y → MatrixLinearNs1276 γ → arithmeticAction γ.1 T ∈ absDef_574 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', IsFinrankLePred22 M (arithmeticAction γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, mvpolyPolyDef_182⟩ := coreArithmeticDef_2492.mono
  refine ⟨e + 2 * Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M), fun T k _ y γ X ⟨hT, abs_mem_lem_412, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, mvpolyPolyDef_182⟩ := mvpolyPolyDef_182 γ hγ
  obtain ⟨s, -, mvpolyPolyDef_182⟩ := mvpolyPolyDef_182 T hT
  replace mvpolyPolyDef_182 : ∀ i, ∃ j, co M (arithmeticAction γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← mvpolyPolyDef_182, Equiv.apply_symm_apply]⟩
  choose ρ mvpolyPolyDef_182 using mvpolyPolyDef_182
  obtain ⟨c, hc⟩ := (coreArithmeticDef_2492.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (mvpolyPolyDef_182 _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (arithmeticAction γ.1 T) i / co M (arithmeticAction γ.1 T) j = ζ (ρ i) / ζ (ρ j) * IsMvpolyPolyCoeffNeZeroPred (co M T) (ρ i, ρ j) := fun i j => by
    rw [mvpolyPolyDef_182, mvpolyPolyDef_182, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, IsMvpolyPolyCoeffNeZeroPred]
  obtain ⟨k', _, le, hz, d⟩ := finrank_le_lem_88 k e0
  have : NeZero e := ⟨e0.ne'⟩
  have submoduleDef_176 : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (artin_galois_eq_lem_9808 e0).eq_pow_of_pow_eq_one (matrix_linear_mem_lem_1776 j)
    exact h ▸ pow_mem hz i
  have rk : ArtinGaloisNs2632 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨sumDef_200, b⟩ := card_le_lem_158 h0 ne hy
  have polynomial_rings_eq_lem_4406 := ((h1.1 _ _ (IsMvpolyPolyCoeffNeZeroPred (co M (arithmeticAction γ.1 T))) _ 0 (artin_galois_le_of_sum_lem_10 fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_1776, div_one], q p.1 p.2⟩)).2 (artin_galois_prop_lem_1316 h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨sumDef_200, k', hT', inferInstance, le abs_mem_lem_412, fun i j => q i j ▸ mul_mem (div_mem (submoduleDef_176 _) (submoduleDef_176 _)) (le (rk _ _)), ?_⟩
  push_cast at polynomial_rings_eq_lem_4406 ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M))
  have core_arithmetic_ne_zero_lem_70 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 core_arithmetic_ne_zero_lem_70 b polynomial_rings_eq_lem_4406 d sumDef_200 hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 sumDef_200,
    mul_nonneg p2 sumDef_200, mul_nonneg p1 core_arithmetic_ne_zero_lem_70, mul_nonneg p2 core_arithmetic_ne_zero_lem_70]

theorem card_abs_le_lem_36 {p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (artinGaloisDef_1040 g) ^ 2 * (a * b) :=
  (card_abs_le_lem_8 (f := (pᵀ * J (Fin g) ℝ) i) (fun l => card_abs_le_lem_8 (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem card_abs_le_lem_46 {c : ℝ} {T : ArtinGaloisNs1088 (g + r)} (h : IsSubmoduleMatrixAbsLePred c T) {q p : ℕ} (q0 : 0 < q) {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ} (core_arithmetic_eq_lem_15176 : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(idealDef_4 T (matrixMatrixDef_222 q v) i j).re| ≤ (1 + Fintype.card (artinGaloisDef_1040 g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v) i j| ≤ p := fun i j => by
    rw [show submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v) i j = (q : ℝ)⁻¹ * v i j by simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast core_arithmetic_eq_lem_15176 i j)
  have a1 := abs_le.1 (card_abs_le_lem_36 b h.2.2.1 i j)
  have a2 := abs_le.1 (card_abs_le_lem_36 h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (idealDef_4 T (matrixMatrixDef_222 q v) i j).re = (matrixLinearDef_1370 T i j).re + 2⁻¹ * (((polynomial_rings_eq_lem_2610 T)ᵀ * J (Fin g) ℝ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v)) i j -
    ((submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v))ᵀ * J (Fin g) ℝ * polynomial_rings_eq_lem_2610 T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem submodule_mem_lem_152 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {X : ℝ} {Y : ℕ} (h : MatrixLinearNs790.ConvexMeasurePermNs (U : Set (AbelianHeightsNs14 g ℚ)) X) (le : X ≤ Y) : MatrixLinearNs1724 U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem artin_galois_prop_of_submodule_lem_16 (x : Ext) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {N : ℕ}
    (h : MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 T)).toSubmodule N) : MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, log_sum_prod_exists_lem, -, -, val_fld_5106, val_fld_2816, -⟩, -⟩ := x
  have polynomialRingsDef_1072 := ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det polynomialRingsDef_1072.1
  have c := matrix_linear_prop_lem_706 val_fld_5106 val_fld_2816 polynomialRingsDef_1072 ((val_fld_2816 g r _ polynomialRingsDef_1072).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((val_fld_2816 g r _ (val_fld_2816 g r _ polynomialRingsDef_1072).1).2.2.2 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← MatrixLinearNs1854.T.matrix_eq_lem_772, ← Submonoid.coe_mul, inv_mul_cancel]; exact MatrixLinearNs1854.T.matrix_eq_lem_1702)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from MatrixLinearNs1854.T.matrix_eq_lem_1702, one_mul, mul_one]
    exact h.2

theorem artin_galois_eq_lem_6544 : IsMatrixLinearEqPred1516 := by
  intro x h0 h1 val_fld_1940 beta c2 matrix_linear_exists_of_zmod_lem matrix_linear_eq_lem_1078 val_fld_2020 sumDef_606 g
  have f := x.fr
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, -, val_fld_5106, val_fld_2816, -⟩ := x.artin_galois_le_lem_818
  obtain ⟨c, c0, red⟩ := f.val_fld_3052 g
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (sumDef_606 g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨sumDef_606, beta⟩, c', 𝒯, tac_step_4⟩ r
  obtain ⟨a, pr⟩ := finrank_exists_lem_74 h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 tac_step_4)
  obtain ⟨e₁, sumDef_606⟩ := sumDef_606 r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, val_fld_1940⟩ := val_fld_1940 (r * r)
  obtain ⟨e₅, val_fld_2020⟩ := val_fld_2020 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (artinGaloisDef_1040 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := ArtinGaloisNs42.log_le_lem (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW IsConvexMeasureExistsPred82 hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨sumDef_200, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, artin_galois_prop_of_submodule_lem_16 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr sumDef_200 tac_step_4 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticAction γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace IsConvexMeasureExistsPred82 := congrFun IsConvexMeasureExistsPred82 X
  replace hW := congrFun hW X
  beta_reduce at hp hY IsConvexMeasureExistsPred82 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, mU⟩ := sumDef_606 T' k' X hr hk
  clear sumDef_606
  rw [← hp] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  replace polynomial_rings_eq_lem_4406 : ∀ i j, |v₀ i j| ≤ p := fun i j => (polynomial_rings_eq_lem_4406 i j).trans_eq (by exact_mod_cast hp.symm)
  have polynomial_rings_eq_lem_934 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p polynomial_rings_eq_lem_3516
  obtain ⟨n, n0, norm_iff_lem_82, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (matrix_linear_eq_of_matrix_lem_1150 polynomial_rings_eq_lem_3516 (by omega))
    (matrix_linear_eq_lem_2196 f.val_fld_1586 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, abelianHeightsDef_568, hK⟩ := finrank_card_le_lem_10 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * idealDef_4 T' (matrixMatrixDef_222 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := val_fld_1940 K Z _ (Nat.cast_le.2 (abelianHeightsDef_568.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta val_fld_1940 hK abelianHeightsDef_568
  obtain ⟨q', s₀, L, witt_subspace_eq_lem_336, d1, d2, d3, matrixLinearDef_444⟩ := c2 (idealDef_4 T' (matrixMatrixDef_222 q v₀)) W n n0 (by omega) (((abelian_heights_eq_lem_2914 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (card_abs_le_lem_46 hr q0 polynomial_rings_eq_lem_4406 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := matrix_linear_eq_lem_1078 g r _ 𝔩 U L hl ⟨((f.val_fld_1586 g).2.2.2.2 _ hr.2.1.1).1.2.1, matrixLinearDef_444.2.1, mU.1, matrixLinearDef_444.2.2.1⟩
  obtain ⟨𝔢, h_step_hyp_3246⟩ : ∃ 𝔢 : Submodule ℚ (AbelianHeightsNs14 g ℚ), (𝔢 : Set (AbelianHeightsNs14 g ℚ)) = InjTypeclass (-artinGaloisDef_132 (tau_2 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (matrix_linear_le_lem_32 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T')))), Set.ext fun a => (matrix_linear_iff_lem_1004 f hr.2.1.1 a).symm⟩
  rw [← h_step_hyp_3246] at A2 s2
  refine val_fld_2020 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submodule_mem_lem_152 s1' polynomial_rings_eq_lem_934) (submodule_mem_lem_152 s2 polynomial_rings_eq_lem_934) (matrix_linear_eq_of_matrix_lem_1150 polynomial_rings_eq_lem_3516 (by omega))
    (matrix_linear_eq_of_matrix_lem_1150 d3 (by omega)) q0 (by omega) witt_subspace_eq_lem_336 (by omega) (fun i j => (polynomial_rings_eq_lem_4406 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [matrixMatrixDef_222, witt_subspace_eq_lem_336.ne'] using matrixLinearDef_444.1.apply i j
  · rw [combinatorics_graph_mem_lem_360, submodule_eq_lem_260 m1]
    exact (matrix_linear_prop_lem_706 val_fld_5106 val_fld_2816 (matrix_linear_eq_lem_2082 log_sum_prod_exists_lem _ matrixLinearDef_444.1) (matrix_linear_exists_of_zmod_lem g r T' hr.1 _ U _ L mU matrixLinearDef_444) A).trans (A2 _)

end OptimalSubvarieties.MatrixLinearNs748
