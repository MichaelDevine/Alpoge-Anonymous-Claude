import Proofs.WittSubspace.IArtinGaloisLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748.I
open Matrix Complex OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 IsSumMatrixExistsPred det_eq_lem_278)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := val_iff_lem_8 ν (a⁻¹ • core_arithmetic_eq_lem_154 E θ N P)

theorem core_arithmetic_eq_lem_236 (tr : ArtinGaloisNs3102) (IsMatrixSumEqPred2 : IsAbsExistsPred162) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → PolynomialRingsNs300 θ → 0 < H →
    core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, ArtinGaloisNs2550 ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * val_iff_lem_8 ν ![1, 1 / 2] ^ g * val_iff_lem_8 ν (IsMvpolyPolyCoeffNeZeroPred (core_arithmetic_eq_lem_154 E θ (4 * H) 0)) →
      w = wt ν E θ (core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ artinGaloisDef_98 m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, artinGaloisDef_98, mul_comm]
  have s := IsMatrixSumEqPred2 ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ : ∃ φ ψ, PolynomialRingsNs1906 (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * val_iff_lem_8 ν ![1, 1 / 2] ^ g) (val_iff_lem_8 ν (IsMvpolyPolyCoeffNeZeroPred (core_arithmetic_eq_lem_154 E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀)⁻¹ * SchemesCurvesNs116 E (matrix_linear_exists_lem (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (val_iff_lem_8 ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, core_arithmetic_le_lem_22, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show matrix_linear_exists_lem (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = matrix_linear_exists_lem (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [matrix_linear_exists_lem]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [core_arithmetic_le_lem_22, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 matrix_linear_le_lem_2088
  refine ⟨by simpa [witt_subspace_eq_lem_2272, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [witt_subspace_eq_lem_2272, Nat.cast_smul_eq_nsmul] using (matrix_linear_le_lem_2088 (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (witt_subspace_le_of_fin_place_lem_78 fun c => (witt_subspace_eq_lem_3180 _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, witt_subspace_eq_lem_2272] at b
  simpa using a.trans b

theorem combinatorics_graph_ne_zero_lem_270 (T : CoreArithmeticNs1748 E J θ) (nz : PolynomialRingsNs300 θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : core_arithmetic_eq_lem_154 E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := artin_galois_exists_lem_640 T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [matrix_linear_ne_lem_118 (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show matrix_linear_exists_lem 2 _ = det_eq_lem_278 c from
    funext fun i => by simp [matrix_linear_exists_lem, det_eq_lem_278]] at this
  exact mul_ne_zero (tensor_liouville_ne_zero_lem_10 _) hc this

theorem convex_measure_le_lem_1734 (h1 : AbelianHeightsNs24) {x : κ → ℂ} (h : WittSubspaceNs1056 x) (h0 : 0 ≤ absDef_560 x) :
    WittSubspaceNs1056 (IsMvpolyPolyCoeffNeZeroPred x) ∧ absDef_560 (IsMvpolyPolyCoeffNeZeroPred x) ≤ Fintype.card κ * absDef_560 x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_50 h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • IsMvpolyPolyCoeffNeZeroPred x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, tot_deg_le_lem_116]
    refine witt_subspace_le_of_fin_place_lem_78 fun p => ?_
    by_cases z : x p.2 = 0
    · simp [IsMvpolyPolyCoeffNeZeroPred, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, IsMvpolyPolyCoeffNeZeroPred, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => artin_galois_le_lem_1446 ν x l) (artin_galois_le_lem_1446 ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem core_arithmetic_ne_zero_lem_442 (h1 : AbelianHeightsNs24) {x : κ → ℂ} (h : WittSubspaceNs1056 x) : WittSubspaceNs1056 ![(1 : ℂ), 1 / 2] ∧ absDef_560 ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (artin_galois_ne_zero_lem_50 h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [tot_deg_le_lem_116, pow_zero, pow_one, mul_one]
    exact witt_subspace_le_of_fin_place_lem_78 (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem MatrixCardStruct (h0 : CardStruct) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (sumDef_200 : y ≠ 0)
    (h : WittSubspaceNs1056 fun p : κ × κ' => x p.1 * y p.2) : WittSubspaceNs1056 x ∧ WittSubspaceNs1056 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 sumDef_200
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨sumDef_200, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem combinatorics_graph_eq_lem_2244 : IsArtinGaloisEqPred136 := by
  rintro h0 h1 tr IsMatrixSumEqPred2 nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := core_arithmetic_eq_lem_236 (ι := ι) tr IsMatrixSumEqPred2
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_50 a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ absDef_560 (core_arithmetic_eq_lem_154 E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := convex_measure_le_lem_1734 h1 a0 p0
  obtain ⟨matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := core_arithmetic_ne_zero_lem_442 h1 a0
  obtain ⟨val_fld_864, prop_fld_2136⟩ := (h1.2.1 _ _ matrix_linear_le_lem_238).2 g
  obtain ⟨prop_fld_1418, prop_fld_2338⟩ := h1.2.2 _ _ _ _ val_fld_864 r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, ArtinGaloisNs2550 ν t → val_iff_lem_8 ν x ≤ (t ^ 2 ^ Fintype.card ι *
        val_iff_lem_8 ν ![1, 1 / 2] ^ g * val_iff_lem_8 ν (IsMvpolyPolyCoeffNeZeroPred (core_arithmetic_eq_lem_154 E θ (4 * H) 0))) ^ k * val_iff_lem_8 ν y) → WittSubspaceNs1056 y → x ≠ 0 → WittSubspaceNs1056 x ∧ absDef_560 x ≤ absDef_560 y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (absDef_560 (core_arithmetic_eq_lem_154 E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (h1.2.1 _ _ prop_fld_1418).2 k
      obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h1.2.2 _ _ _ _ mvpoly_poly_eq_lem_1986 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 polynomial_rings_eq_lem_3516 x0).imp_right fun b => b.trans ?_
      · rw [core_arithmetic_eq_lem_11824, tot_deg_le_lem_116, core_arithmetic_eq_lem_11824, tot_deg_le_lem_116, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [polynomial_rings_exists_lem_690, polynomial_rings_eq_lem_4406, prop_fld_2338, prop_fld_2136, Nat.cast_mul, add_comm _ (absDef_560 y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg matrix_linear_le_lem_1950).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, WittSubspaceNs1056 ((core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀)⁻¹ • core_arithmetic_eq_lem_154 E θ N P) → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N P) := fun h =>
    smul_inv_smul₀ s0 (core_arithmetic_eq_lem_154 E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (combinatorics_graph_ne_zero_lem_270 T nz (N := N) h h2 P)
  have polynomial_rings_le_lem_1608 := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have mvpoly_poly_eq_lem_1152 : ∀ P Q, (fun p : _ × _ => ((core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀)⁻¹ • core_arithmetic_eq_lem_154 E θ (4 * H) P) p.1 *
      ((core_arithmetic_eq_lem_154 E θ (4 * H) 0 c₀)⁻¹ • core_arithmetic_eq_lem_154 E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (polynomial_rings_le_lem_1608 P)).elim fun i hi =>
    (Function.ne_iff.1 (polynomial_rings_le_lem_1608 Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ (4 * H) P)) (b : WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [core_arithmetic_eq_lem_11824, tot_deg_le_lem_116, core_arithmetic_eq_lem_11824]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (mvpoly_poly_eq_lem_1152 (P + Q) (P - Q))
  have pm := fun P Q a b => (MatrixCardStruct h0 (polynomial_rings_le_lem_1608 _) (polynomial_rings_le_lem_1608 _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨polynomial_rings_le_lem_1608 _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (artin_galois_le_of_sum_lem_10 fun c => ?_)).2 a0 (combinatorics_graph_ne_zero_lem_270 T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [tot_deg_le_lem_116]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (polynomial_rings_exists_of_coeff_lem_6 _ (polynomial_rings_le_lem_1608 _))).1).2 i j
  · obtain ⟨z, d, matrix_linear_mem_lem_1776, k⟩ := artin_galois_exists_lem_640 T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := MatrixLinearNs790.D.combinatorics_graph_eq_of_matrix_lem_136 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, matrix_linear_ne_zero_lem_858] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, matrix_linear_mem_lem_1776, mul_one]), ?_⟩
    rw [mul_assoc, ← k, artin_galois_lt_lem_932, artin_galois_eq_lem_4228 M0, core_arithmetic_eq_lem_154, SchemesCurvesNs116, SchemesCurvesNs116, add_comm (artinGaloisDef_98 a)]
    simp [artinGaloisDef_26, exp_norm_eq_lem_52]
  · rintro _ MatrixLinearNs996 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right MatrixLinearNs996 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne MatrixLinearNs996 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, core_arithmetic_le_lem_3474⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have combinatorics_graph_eq_lem_3330 := ((h1.2.1 _ _ d1).2 2).2
    have matrix_eq_zero_lem_198 := (pr P Q a b).2
    have h_eq_hyp_9174 := (key (fun Γ _ ν t p => by
      rw [core_arithmetic_eq_lem_11824, tot_deg_le_lem_116, core_arithmetic_eq_lem_11824]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (polynomial_rings_exists_of_coeff_lem_6 2 (mvpoly_poly_eq_lem_1152 P Q))).2
    rw [combinatorics_graph_eq_lem_3330, d2, core_arithmetic_le_lem_3474, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at matrix_eq_zero_lem_198 h_eq_hyp_9174
    exact abs_le.2 ⟨by linarith, by linarith⟩

end OptimalSubvarieties.MatrixLinearNs748.I
