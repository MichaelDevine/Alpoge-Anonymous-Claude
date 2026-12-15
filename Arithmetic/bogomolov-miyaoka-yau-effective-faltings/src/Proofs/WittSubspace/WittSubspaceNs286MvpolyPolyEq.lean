import Proofs.WittSubspace.WittSubspaceNs278ArtinGaloisMem

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs286
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm WittSubspaceNs278
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : WittSubspaceNs76 r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem mvpoly_poly_eq_lem_440 (x y : MvPolynomial (CoreArithmeticNs2806 r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem mvpoly_poly_eq_lem_1160 (x : MvPolynomial (CoreArithmeticNs2806 r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem coeff_mem_of_mvpoly_poly_lem_68 (x y : MvPolynomial (CoreArithmeticNs2806 r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem coeff_mem_lem_178 : (symbol p 2 f.computable_eq_lem_10).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 := by
  have ha := coeff_mem_lem_110 (p := p) 1 (Sum.inl 0 : CoreArithmeticNs2806 r)
  have hb := coeff_mem_lem_110 (p := p) 1 (Sum.inl 1 : CoreArithmeticNs2806 r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ)).coeff 0 ∈
      IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold WittSubspaceNs76.computable_eq_lem_10 WittSubspaceNs76.snd
  generalize f.matrixDef_10 = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem matrix_linear_le_lem_2140 : f.e * f.mvpolyPolyIdealDef 2 = f.k * f.mvpolyPolyIdealDef 0 + f.e * f.mvpolyPolyIdealDef 1 ∧ f.mvpolyPolyIdealDef 3 = 7 ∧ f.mvpolyPolyIdealDef 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ wittSubspaceDef_864 r := by
  have h : wittSubspaceDef_864 r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold wittSubspaceDef_864; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show WittSubspaceNs76.e (.inl x) * (21 * WittSubspaceNs76.k (.inl x) + 20) =
        WittSubspaceNs76.k (.inl x) * (7 * WittSubspaceNs76.e (.inl x)) + WittSubspaceNs76.e (.inl x) * (14 * WittSubspaceNs76.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem coeff_exists_lem_68 (hs : WittSubspaceNs846) (hp : p ≠ 2) (hg : ∀ v, f.WittSubspaceStruct284 (o v) (G v)) :
    ∃ (u : ℕ) (Z : ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r)), f.polynomialRingsDef_520 2 = u + 1 ∧
      f.wittSubspaceDef_44 = 2 * u + f.e * f.mvpolyPolyIdealDef 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.tensor_liouville_prop_lem_2).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 u fun _ => 0) ∧
      (symbol p 2 f.tensor_liouville_prop_lem_2).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 / p) ∧ (symbol p 2 f.tensor_liouville_prop_lem_2).coeff 1 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 ∧
      Z ∈ IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.tensor_liouville_prop_lem_2).coeff 0 ^ p) ^ 2 * matrix_linear_eq_lem_8932 (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) =
        matrix_linear_eq_lem_8932 (symbol p 2 f.top) (symbol p 2 f.tensor_liouville_prop_lem_2 * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.tensor_liouville_prop_lem_2 = 1 := by
      rw [WittSubspaceNs76.tensor_liouville_prop_lem_2, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [WittSubspaceNs76.polynomialRingsDef_520, hf], by simp [WittSubspaceNs76.wittSubspaceDef_44, WittSubspaceNs76.polynomialRingsDef_520, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact witt_subspace_mem_lem_436 (witt_subspace_mem_lem_88 le_rfl (witt_subspace_mem_of_prime_lem_20 _) (witt_subspace_mem_of_prime_lem_20 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact artin_galois_mem_of_prime_lem_34 (by positivity) (witt_subspace_mem_of_prime_lem_20 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, WittSubspaceNs76.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := matrix_linear_le_lem_2140 f
    have hu : f.tensor_liouville_prop_lem_2 = f.coreArithmeticDef_646 3 := by rw [WittSubspaceNs76.tensor_liouville_prop_lem_2, hf, if_pos rfl]
    have ht : f.top = f.coreArithmeticDef_646 3 * f.computable_eq_lem_10 - f.coreArithmeticDef_646 4 * f.snd := by rw [WittSubspaceNs76.top, hf, if_pos rfl]
    have hε := coeff_mem_lem_180 (p := p) (w := mvpolyPolyIdealDef r) (g := f.sum_eq_lem_32) (m := f.polynomialRingsDef_520) (o := o) (.inr (f, 3))
    have hA := coeff_mem_lem_180 (p := p) (w := mvpolyPolyIdealDef r) (g := f.sum_eq_lem_32) (m := f.polynomialRingsDef_520) (o := o) (.inr (f, 4))
    have hd := coeff_mem_lem_110 (p := p) 1 (.inr (f, 3) : CoreArithmeticNs2806 r)
    rw [show mvpolyPolyIdealDef r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show mvpolyPolyIdealDef r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.computable_eq_lem_10).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 1 :=
      witt_subspace_mem_lem_582 (coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 1 :=
      coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 1
    have z₁ := witt_subspace_mem_lem_648 (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hl') 2) (sub_mem (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 hA.1) hε.2) (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 hε.1) hA.2))
    have z₂ := witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 (combinatorics_graph_eq_lem_8 hε.1 hl'))
      (witt_subspace_ne_zero_lem_214 (witt_subspace_mem_of_mvpoly_poly_lem_140 (hs p hp).1 (combinatorics_graph_eq_lem_8 hε.1 hl) (neg_mem (combinatorics_graph_eq_lem_8 hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [WittSubspaceNs76.polynomialRingsDef_520, hf], by simp [WittSubspaceNs76.wittSubspaceDef_44, WittSubspaceNs76.polynomialRingsDef_520, hf], hε.1, hd.1, hd.2,
      add_mem (witt_subspace_mem_lem_436 z₁ (by norm_num) (by norm_num) fun v => ?_) (witt_subspace_mem_lem_436 z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).wittSubspaceDef_534.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).wittSubspaceDef_534.2.2.2 hf]
    · simp only [WittSubspaceNs76.coreArithmeticDef_646, coeff_mem_of_mvpoly_poly_lem_68, mvpoly_poly_eq_lem_440, matrix_linear_eq_lem_8932, coeff_eq_of_witt_lem_34 hs hp, coeff_eq_lem_14 hs hp, coeff_eq_lem_460,
        coeff_eq_of_witt_prime_lem_12, sub_pow_char, mul_pow]
      ring

private theorem witt_subspace_prop_of_witt_coeff_lem_20 (hs : WittSubspaceNs846) (hp : p ≠ 2) {n L Y E M : WittVector p (ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 b fun v => o v 3)
    (h_eq_hyp_166 : Y.coeff 1 ∈ IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 c fun v => o v 4)
    (h_step_hyp_23638 : E.coeff 1 ∈ IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.WittSubspaceStruct284 (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (sumDef_32 p) ∈
      IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [coeff_eq_lem_14 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), coeff_eq_lem_460, coeff_eq_of_witt_prime_lem_8, coeff_eq_of_witt_prime_lem_8,
    coeff_eq_of_witt_prime_lem_8]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 hM) (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hL) (e + 1)))
      (coeff_mem_of_witt_lem_18 hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).wittSubspaceDef_534.2.2.1]]
  · refine witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hM) (e + 2)) (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 (sum_eq_lem_270 hY k))
      (coeff_mem_of_witt_lem_18 hs hp hE h_step_hyp_23638 (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).wittSubspaceDef_534.2.1, rel v]]
  · refine witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hM) (e + 2)) (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 (sum_eq_lem_270 hE (e + 1)))
      (coeff_mem_of_witt_lem_18 hs hp hY h_eq_hyp_166 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).wittSubspaceDef_534.1, rel v]]
  · refine witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 hM) (witt_subspace_ne_zero_lem_214 (witt_subspace_mem_of_mvpoly_poly_lem_140 (hs p hp).1
      (witt_subspace_mem_lem_582 (combinatorics_graph_eq_lem_8 (sum_eq_lem_270 hn (e + 1)) (sum_eq_lem_270 hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (combinatorics_graph_eq_lem_8 (combinatorics_graph_eq_lem_8 (sum_eq_lem_270 hY k) (sum_eq_lem_270 hE (e + 1))) (sum_eq_lem_270 hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).wittSubspaceDef_534.1, (hg v).nonneg 3, rel v]]

private theorem coeff_mem_of_mvpoly_poly_lem_72 (hg : ∀ v, f.WittSubspaceStruct284 (o v) (G v)) {B : MvPolynomial (Fin 2) (AlgClosureLoc6 p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.computable_eq_lem_10).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 ∧
    ∀ x ∈ IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o (wittSubspaceDef_864 r - 1) (f.wittSubspaceDef_44 + 2)
      fun v => f.wittSubspaceDef_810 (o v) + G v, aeval ![(symbol p 2 f.computable_eq_lem_10).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        submoduleMvpolyPolyDef_2 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o (wittSubspaceDef_864 r) (f.wittSubspaceDef_44 + 5 / 2 + 1 / (2 * p))
          fun v => f.wittSubspaceDef_810 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, h_step_hyp_33640, -⟩ := coeff_mem_lem_178 (p := p) f
  have hl : (symbol p 2 f.computable_eq_lem_10).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 1 :=
    witt_subspace_mem_lem_582 (coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 1 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨artin_galois_mem_of_prime_lem_34 (by linarith) (witt_subspace_le_lem_190 _ _ δ (witt_subspace_mem_of_mvpoly_poly_lem_140 hB dl h_step_hyp_33640)), fun x hx => witt_subspace_le_lem_498 _
    (witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (submodule_abs_le_lem_58 δ (witt_subspace_mem_of_mvpoly_poly_lem_140 hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem coeff_eq_lem_458 {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.mvpolyPolyAbsDef_2 = symbol p 2 (f.coreArithmeticDef_646 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.coreArithmeticDef_646 0) ^ f.k * symbol p 2 (f.coreArithmeticDef_646 1) ^ (e + 1) * (symbol p 2 f.tensor_liouville_prop_lem_2 * symbol p 2 f.snd) ^ (e + 1) ∧
    mvpolyPolySubmoduleDef_26 p 2 f.lead = ((symbol p 2 f.tensor_liouville_prop_lem_2).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.coreArithmeticDef_646 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [WittSubspaceNs76.mvpolyPolyAbsDef_2, he]
    simp only [coeff_mem_of_mvpoly_poly_lem_68, mvpoly_poly_eq_lem_440, mvpoly_poly_eq_lem_1160]
    ring
  · rw [coeff_eq_of_mvpoly_poly_lem_136, WittSubspaceNs76.lead, he, Nat.add_sub_cancel]
    simp only [mvpoly_poly_eq_lem_440, mvpoly_poly_eq_lem_1160, coeff_eq_lem_460, coeff_eq_of_witt_prime_lem_8]
    ring

private theorem schemes_curves_prop_lem_8 {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem witt_subspace_mem_of_mvpoly_poly_lem_124 (hs : WittSubspaceNs846) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)}
    (hh : IsCoreArithmeticExistsPred338 B A) (hg : ∀ v, f.WittSubspaceStruct284 (o v) (G v)) :
    mvpolyPolySubmoduleDef_26 p 2 f.lead * mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈
    submoduleMvpolyPolyDef_2 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o (wittSubspaceDef_864 r) (f.wittSubspaceDef_44 + 5 / 2 + 1 / (2 * p))
      (fun v => f.wittSubspaceDef_810 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      submodulePrimeDef_6 p 2 (wittSubspaceDef_864 r) WittSubspaceNs76.mvpolyPolyAbsDef_2 := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨h_le_hyp_2858, tensorLiouvilleDef_168⟩ := coeff_mem_of_mvpoly_poly_lem_72 f hg hB δ₁ δ₂
  obtain ⟨-, h_step_hyp_46730⟩ := coeff_mem_of_mvpoly_poly_lem_72 f hg hA δ₁ δ₂
  obtain ⟨u, Z, h_eq_zero_hyp_44, h_step_hyp_56578, hU, h_step_hyp_40448, h_step_hyp_14940, IsConvexMeasureExistsPred82, hW⟩ := coeff_exists_lem_68 f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := matrix_linear_le_lem_2140 f
  obtain ⟨-, h_step_hyp_41580, dl₁⟩ := coeff_mem_lem_178 (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := coeff_eq_lem_458 (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.computable_eq_lem_10).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 0 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (1 : ℕ) fun v => o v 1 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (u + 1) fun v => o v 2 :=
    witt_subspace_mem_lem_582 (coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 2) le_rfl (by rw [h_eq_zero_hyp_44, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.coreArithmeticDef_646 2)).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (f.mvpolyPolyIdealDef 2) fun v => o v 5 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 5
  have hM : (symbol p 2 f.tensor_liouville_prop_lem_2 * symbol p 2 f.snd).coeff 0 ∈
      IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 2 (u + 1) fun v => o v 1 := by
    rw [coeff_eq_lem_460]
    exact witt_subspace_mem_lem_582 (combinatorics_graph_eq_lem_8 hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 (sum_eq_lem_270 hn (e + 1))) (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hL) e)
  rw [← coeff_eq_of_witt_prime_lem_8 (symbol p 2 (f.coreArithmeticDef_646 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step h_step_hyp_56578 he
  have abs_le_lem_2412 : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ wittSubspaceDef_864 r := by exact_mod_cast step
  have h_eq_hyp_7560 : (f.wittSubspaceDef_44 : ℝ) = 2 * u + (e + 1) * f.mvpolyPolyIdealDef 2 + e * (u + 1) := by exact_mod_cast h_step_hyp_56578
  have order : ∀ v, f.wittSubspaceDef_810 (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [WittSubspaceNs76.wittSubspaceDef_810, hfe, Nat.cast_succ, add_sub_cancel_right]
  have measurable_det_deriv_subset_lem : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).wittSubspaceDef_534.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).wittSubspaceDef_534.2.2.2 hf]
  have t₀ := tensorLiouvilleDef_168 _ (witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 hN IsConvexMeasureExistsPred82) (by push_cast; linarith only [abs_le_lem_2412, e₁, k₁])
    (by push_cast; linarith only [h_eq_hyp_7560]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.coreArithmeticDef_646 0)).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (f.mvpolyPolyIdealDef 0) fun v => o v 3 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 3
  have hE : (symbol p 2 (f.coreArithmeticDef_646 1)).coeff 0 ∈ IsSubmoduleLePred20 p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (f.mvpolyPolyIdealDef 1) fun v => o v 4 :=
    coeff_mem_of_inj_lem (g := f.sum_eq_lem_32) 4
  have second : ∀ i, (symbol p 2 (f.coreArithmeticDef_646 i)).coeff 1 ∈
      IsSubmoduleCoeffSumLePred p (mvpolyPolyIdealDef r) f.sum_eq_lem_32 f.polynomialRingsDef_520 o 1 (f.mvpolyPolyIdealDef i) fun _ => 0 := fun i =>
    (coeff_mem_lem_180 (p := p) (w := mvpolyPolyIdealDef r) (g := f.sum_eq_lem_32) (m := f.polynomialRingsDef_520) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.mvpolyPolyIdealDef 2 = f.k * f.mvpolyPolyIdealDef 0 + (e + 1) * f.mvpolyPolyIdealDef 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := tensorLiouvilleDef_168 _ (witt_subspace_mem_lem_436 (witt_subspace_prop_of_witt_coeff_lem_20 f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [abs_le_lem_2412]) (by linarith only [h_eq_hyp_7560]) fun v => by linarith only [order v])
  have t₂ := h_step_hyp_46730 _ (witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 hU) 2) hN) (witt_subspace_mem_lem_648 (convex_measure_le_lem_2116 hl) (convex_measure_le_lem_2116 hl')))
    (by push_cast; linarith only [abs_le_lem_2412, e₁, k₁]) (by push_cast; linarith only [h_eq_hyp_7560])
    fun v => by push_cast; linarith only [order v, measurable_det_deriv_subset_lem v])
  have s₀ := coeff_mem_of_mvpoly_poly_lem_34 (p := p) (k := wittSubspaceDef_864 r) (by omega) WittSubspaceNs76.mvpolyPolyAbsDef_2 f
    (artin_galois_mem_of_prime_lem_34 (by rw [pp]; linarith only [abs_le_lem_2412, e₁, k₁]) (witt_subspace_mem_lem_190 h_le_hyp_2858
      (add_mem (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_40448 p) dl₁) (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_step_hyp_41580 p) h_step_hyp_14940))))
  have s₁ := coeff_mem_of_mvpoly_poly_lem_2 (p := p) (k := wittSubspaceDef_864 r) (by omega) WittSubspaceNs76.mvpolyPolyAbsDef_2 f
    (artin_galois_mem_of_prime_lem_34 (by rw [mul_add, pp]; linarith only [abs_le_lem_2412, e₁, k₁]) (witt_subspace_mem_lem_190 h_le_hyp_2858 (abs_mem_lem_232 (witt_subspace_mem_lem_190 h_step_hyp_40448 h_step_hyp_41580) p)))
  rw [← coeff_eq_lem_14 hs hp] at s₀
  rw [← coeff_eq_lem_460] at s₁
  have key := primeDef_174 hs hp (symbol p 2 (f.coreArithmeticDef_646 2) ^ (e + 1))
    (symbol p 2 (f.coreArithmeticDef_646 0) ^ f.k * symbol p 2 (f.coreArithmeticDef_646 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.tensor_liouville_prop_lem_2 * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : AlgClosureLoc6 p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, mvpoly_poly_finrank_eq_zero_lem, schemes_curves_prop_lem_8 _ _ _ _ key hW]
  exact sum

end Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs286
