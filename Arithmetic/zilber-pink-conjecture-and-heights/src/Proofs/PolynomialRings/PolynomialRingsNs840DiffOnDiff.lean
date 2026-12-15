import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206.PolynomialRingsNs840
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval X rename)
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 CombinatoricsGraphNs978 MatrixLinearSizeNs derivDef_10)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (mvpoly_poly_eq_lem_10)

theorem diff_on_diff_eq_lem_10 {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : ArtinGaloisNs2220 Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : ArtinGaloisNs2220 Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    polynomial_rings_le_lem_1128 _ (artin_galois_prop_of_mvpoly_poly_lem_46 (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem polynomial_rings_mem_lem_260 {k : AlgClosureLoc10} {z v : ι → k} (h : v ∈ submoduleDef_32 Y z) : mvpoly_poly_eq_lem_10 v ∈ submoduleDef_32 Y (mvpoly_poly_eq_lem_10 z) := fun f s h0 =>
  (matrix_linear_eq_of_mvpoly_poly_lem_400 (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((matrix_linear_eq_of_mvpoly_poly_lem_400 (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem ideal_abs_le_of_prime_lem {j : ι} (h : z j ≠ 0) (a : ℕ) : val_iff_lem_160 z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using mvpoly_poly_eq_zero_lem_136 (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, witt_subspace_ne_zero_lem_262, ih, deriv_eq_lem_666, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem sum_prod_mem_lem_216 (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    val_iff_lem_160 z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using mvpoly_poly_eq_zero_lem_136 (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, witt_subspace_ne_zero_lem_262, ih, ideal_abs_le_of_prime_lem (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem mvpoly_poly_le_of_deg_lem (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : MatrixLinearNs1270 (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact MatrixLinearNs1270.mvpoly_poly_eq_lem
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((MatrixLinearNs1270.X _).pow _).mul ih).mono (by simp) (by simp)

theorem TensorLiouvilleStruct38 [Fintype κ] (h : v ∈ submoduleDef_32 Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → MatrixLinearNs1270 (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (mvpoly_poly_le_of_deg_lem _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).core_arithmetic_prop_lem_12
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [abelian_heights_eq_lem_1484, sum_prod_mem_lem_216 _ h0, sum_prod_mem_lem_216 _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem sum_eq_of_card_prod_lem [Fintype κ] (h : v ∈ submoduleDef_32 Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := TensorLiouvilleStruct38 h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem abs_sum_prod_ne_zero_lem {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem polynomial_rings_eq_lem_2066 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {c₀ c₁ : MatrixLinearNs1568 g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : MatrixLinearSizeNs M τ c₀ z ≠ 0)
    (h1 : MatrixLinearSizeNs M τ c₁ z ≠ 0) (e : MatrixLinearNs1568 g M) :
    derivDef_10 M τ c₀ z w e = MatrixLinearSizeNs M τ e z / MatrixLinearSizeNs M τ c₁ z * derivDef_10 M τ c₀ z w c₁ + MatrixLinearSizeNs M τ c₁ z / MatrixLinearSizeNs M τ c₀ z * derivDef_10 M τ c₁ z w e := by
  have k : ∀ c e : MatrixLinearNs1568 g M, MatrixLinearSizeNs M τ c z ≠ 0 → derivDef_10 M τ c z w e = (deriv (fun s : ℂ => MatrixLinearSizeNs M τ e (z + s • w)) 0 * MatrixLinearSizeNs M τ c z -
      MatrixLinearSizeNs M τ e z * deriv (fun s : ℂ => MatrixLinearSizeNs M τ c (z + s • w)) 0) / MatrixLinearSizeNs M τ c z ^ 2 := fun c e hc => by
    have := ((tensor_liouville_eq_of_diff_lem h e z w 0).hasDerivAt.fun_div (tensor_liouville_eq_of_diff_lem h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem polynomial_rings_eq_zero_lem_110 {Δ : ArtinGaloisNs1088 (g + r)} {S : ArtinGaloisNs1088 r} (h : Δ.IsSymm) (h0 : tau_2 Δ = 0) (hS : S.IsSymm) :
    (Δ + IsMatrixCoeffMatrixEqZeroPred g S).IsSymm ∧ tau_2 (Δ + IsMatrixCoeffMatrixEqZeroPred g S) = 0 ∧ ∀ o, coeff_exists_lem_24 (Δ + IsMatrixCoeffMatrixEqZeroPred g S) o = coeff_exists_lem_24 Δ o ∧
      core_arithmetic_eq_lem_166 (Δ + IsMatrixCoeffMatrixEqZeroPred g S) o = core_arithmetic_eq_lem_166 Δ o + primeDef S o := by
  have a2 : submoduleDef_176 (Δ + IsMatrixCoeffMatrixEqZeroPred g S) = submoduleDef_176 Δ := by ext i j; simp [submoduleDef_176, IsMatrixCoeffMatrixEqZeroPred]
  have a3 : (Δ + IsMatrixCoeffMatrixEqZeroPred g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [IsMatrixCoeffMatrixEqZeroPred]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [coeff_exists_lem_24, a2, coeff_exists_lem_24], ?_⟩⟩
  · rw [← h0]; ext i j; simp [tau_2, IsMatrixCoeffMatrixEqZeroPred]
  · simp only [core_arithmetic_eq_lem_166, a3, primeDef, add_mulVec, dotProduct_add, add_div]

theorem matrix_linear_eq_lem_5332 (complex_analytic_le_lem_48 : MatrixLinearStruct230) : IsMatrixLinearExistsPred460 := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v core_arithmetic_eq_lem_15176
  have hx : ∀ c j, mvpoly_poly_eq_lem_10 D.x (c, j) = mvpolyPolySuppDef_90 c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (mvpoly_poly_eq_lem_10 v ∘ fun p => (D.c₀, .inl p)) (by
    have := diff_on_diff_eq_lem_10 (κ := fun o : Option (MatrixLinearNs1568 g M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (artin_galois_eq_lem_56 M (D.c₀.1 none) (tau_2 D.T)))
      (complex_analytic_le_lem_48 _ _ k X' Y κ D.x st v core_arithmetic_eq_lem_15176) (hN.trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (mvpoly_poly_eq_lem_10 D.x ∘ fun p => (D.c₀, .inl p)) = fun p => OptimalSubvarieties.co M D.T p / OptimalSubvarieties.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have absMeasurableDef : mvpoly_poly_eq_lem_10 v ∈ submoduleDef_32 (absDef_436 4 X') (mvpoly_poly_eq_lem_10 D.x) := polynomial_rings_mem_lem_260 (matrix_linear_le_lem_1280 (matrix_linear_iff_lem_1184.1 core_arithmetic_eq_lem_15176) Sum.inr)
  have mkPlacedTensor : ∀ (c : MatrixLinearNs774 M D.T) o, MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (complex_analytic_eq_lem_226 (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : MatrixLinearNs774 M D.T) o b, mvpoly_poly_eq_lem_10 D.x (c, .inl (o, b)) =
      MatrixLinearSizeNs M (tau_2 D.T) b (coeff_exists_lem_24 D.T o) / MatrixLinearSizeNs M (tau_2 D.T) (c.1 o) (coeff_exists_lem_24 D.T o) := fun c o b => by
    rw [hx, mvpolyPolySuppDef_90, Sum.elim_inl, complex_analytic_eq_lem_226 ok.mem.1, complex_analytic_eq_lem_226 ok.mem.1, mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)]
  have core_arithmetic_le_lem_5742 : ∀ (c : MatrixLinearNs774 M D.T) χ, mvpoly_poly_eq_lem_10 D.x (c, .inr χ) = ∏ o, OptimalSubvarieties.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have core_arithmetic_le_lem_5916 : ∀ (c : MatrixLinearNs774 M D.T) χ, mvpoly_poly_eq_lem_10 D.x (c, .inr χ) ≠ 0 := fun c χ =>
    core_arithmetic_le_lem_5742 c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have MatrixLinearNs996 : 65536 ≤ N := ok.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_mem_hyp_3274 : Fintype.card (complexAnalyticDef_96 r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ MatrixLinearNs1620 g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ absDef_436 4 X' := (Le.add (Le.mul (Le.add (Le.coreArithmeticDef_56 hN) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 hN)) Le.abelian_heights_le_lem_14 : Le 4 X' _) st.matrix_linear_mem_of_mvpoly_poly_lem_134
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ absDef_436 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, polynomial_rings_not_lem_24⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : MatrixLinearNs774 M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (mvpoly_poly_eq_lem_10 D.x (c, .inr χ))⁻¹ * mvpoly_poly_eq_lem_10 v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (matrixDef_200 M D.T Δ (c.1 o) o 0 0 - matrixDef_200 M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := sum_eq_of_card_prod_lem absMeasurableDef (c, .inr χ) 1 (fun o : Option (complexAnalyticDef_96 r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) MatrixLinearNs996)
      (Option.forall.2 ⟨le_trans (by norm_num) MatrixLinearNs996, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ h_mem_hyp_3274))) (core_arithmetic_le_lem_5916 c χ)
      (Option.forall.2 ⟨core_arithmetic_le_lem_5916 _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (mkPlacedTensor c o) (mkPlacedTensor _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, core_arithmetic_le_lem_5742]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, mvpolyPolySuppDef_90, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := tensor_liouville_eq_lem_34 ok.mem.2 (coeff_exists_lem_24 D.T o) (coeff_exists_lem_24 Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact mkPlacedTensor _ o) (by rw [zero_smul, add_zero]; exact mkPlacedTensor c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show mvpoly_poly_eq_lem_10 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), matrixDef_200, matrixDef_200, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := sum_eq_of_card_prod_lem absMeasurableDef (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := complexAnalyticDef_96 r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (h_mem_hyp_3274.trans N.le_succ))) (core_arithmetic_le_lem_5916 _ _) (fun _ => core_arithmetic_le_lem_5916 _ _) (by
        rw [Finset.prod_coe_sort s fun μ => mvpoly_poly_eq_lem_10 D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [core_arithmetic_le_lem_5742, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, polynomial_rings_not_lem_24, abs_sum_prod_ne_zero_lem (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * matrixDef_200 M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, polynomial_rings_not_lem_24, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := tensor_liouville_eq_lem_182 (fun o : complexAnalyticDef_96 r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * primeDef S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := polynomial_rings_eq_zero_lem_110 d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := absMeasurableDef (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (CoreArithmeticNs3798.mono (Y := 2) ((((MatrixLinearNs1270.X _).mul (MatrixLinearNs1270.X _)).core_arithmetic_prop_lem_12 ((MatrixLinearNs1270.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (mkPlacedTensor c o), sub_self])
    rw [abelian_heights_eq_lem_1484, witt_subspace_ne_zero_lem_262, deriv_eq_lem_666, deriv_eq_lem_666, deriv_eq_lem_666, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show mvpoly_poly_eq_lem_10 v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show mvpoly_poly_eq_lem_10 v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(matrix_linear_eq_lem_9940 _).1]
    refine mul_left_cancel₀ (div_ne_zero (mkPlacedTensor c o) (mkPlacedTensor D.c₀ o)) ?_
    have q := polynomial_rings_eq_lem_2066 (show tau_2 D.T ∈ absDef_314 g from ok.mem.2) (coeff_exists_lem_24 Δ o) (mkPlacedTensor D.c₀ o) (mkPlacedTensor c o) p
    change _ * mvpoly_poly_eq_lem_10 v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, matrixDef_200 M D.T (Δ + IsMatrixCoeffMatrixEqZeroPred g S) (c.1 o) o 0 0 = matrixDef_200 M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * primeDef S o := fun o => by
      rw [matrixDef_200, matrixDef_200, (matrix_linear_eq_lem_9940 o).1, (matrix_linear_eq_lem_9940 o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end ArtinGaloisNs298.MatrixLinearNs206.PolynomialRingsNs840
