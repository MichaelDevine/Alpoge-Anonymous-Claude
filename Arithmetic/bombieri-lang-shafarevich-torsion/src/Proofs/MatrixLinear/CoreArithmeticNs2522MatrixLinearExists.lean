import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432
import Proofs.CoreArithmetic.CoreArithmeticNs2522NormNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart10
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMem

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem SchemesCurvesNs684.AbelianHeightsNs8.matrix_linear_exists_lem_1374 {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) :
    ∃ Y : CombinatoricsGraphNs30 g (k * 9) _ _, F.AbelianHeightsNs8 Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← core_arithmetic_exists_lem_126 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.absDef_314, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • polynomial_rings_ne_zero_of_matrix_abs_lem l = _
    rw [smul_comm, mul_smul, core_arithmetic_exists_lem_126 (by decide)]
  · obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    change N.mulVec (convex_measure_exists_lem_240 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (convex_measure_exists_lem_240 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 in
theorem CoreArithmeticNs118.matrix_linear_prop_of_prime_lem_6 {M : ArtinGaloisNs790.AlgClosureLoc10} {ε C Γ} [AddCommGroup C] {X : CombinatoricsGraphNs30 g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀} (h : CoreArithmeticNs118 ι Y.θ a₀) (t : p ≠ 3) (h_step_hyp_61992 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) {σ : Γ} {γ : RingAut AlgebraicNumbers} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : IsNormAbsPrimeLePred ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : PolynomialRingsStruct384 (Fin g)}
    (ha : X.map (n ^ 2 • linear_recurrence_eq_of_computable_lem a) = 0) (move : X.action σ (X.map (linear_recurrence_eq_of_computable_lem a)) = X.map (linear_recurrence_eq_of_computable_lem a')) (b : MatrixLinearNs1568 (Fin g) 9) :
    ‖ι (polynomialRingsDef_1212 9 ε Y.θ ((16 * n) • a) b - 1 * polynomialRingsDef_1212 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (sum_exists_lem_110 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have one := K.norm_eq_lem_146 (ε := ι) (K.core_arithmetic_prop_of_matrix_lem_116 Y.finrankDef_12)
  have matrix_linear_eq_zero_lem_1262 (m : ℕ) (x : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (m • x) = m • linear_recurrence_eq_of_computable_lem x := map_nsmul (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : MatrixLinearNs1568 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : IsConvexMeasureExistsPred2 b' = IsConvexMeasureExistsPred2 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [IsConvexMeasureExistsPred2, b'] <;> push_cast <;> field_simp
  have tb : X.matrix_linear_prop_lem_16 b' = mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) (CoreArithmeticNs1748 X.Ω) := by
    rw [show linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b by ext <;> simp [IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    push_cast
    ring
  obtain ⟨κ, mvpolyPolyDef_720⟩ : ∃ κ, ∀ x, κ * CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_step_hyp_61992, Y.finrankDef_12.mvpolyPolyDef_720, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) x) * (Y.θ (x + polynomialRingsDef_1072 b) / Y.θ a₀)
  have v₁ (x) : κ * X.matrix_linear_prop_lem_16 b' (linear_recurrence_eq_of_computable_lem x) = e (v x) := by
    rw [tb, mvpoly_poly_eq_lem_4, mul_left_comm, ← core_arithmetic_lt_lem_658, mvpolyPolyDef_720, core_arithmetic_eq_lem_3842, map_mul, Y.finrankDef_12.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + polynomialRingsDef_1072 b))
  obtain ⟨G, hG, law⟩ := X.core_arithmetic_exists_lem_1184 σ b'
  have value (m : ℕ) (x x' : PolynomialRingsStruct384 (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • linear_recurrence_eq_of_computable_lem x) = 0)
      (u : X.action σ (X.map (linear_recurrence_eq_of_computable_lem x)) = X.map (linear_recurrence_eq_of_computable_lem x')) : (σ.1 κ • G + -κ • X.matrix_linear_prop_lem_16 b') (linear_recurrence_eq_of_computable_lem ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, matrix_linear_eq_zero_lem_1262 _ x, law m _ _ m₀ hx u, ← matrix_linear_eq_zero_lem_1262]
    simp [sub_eq_add_neg]
  have add (x y : AlgebraicNumbers) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := norm_eq_of_prime_lem_36 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.CoreArithmeticNs218 (σ.1 κ • G + -κ • X.matrix_linear_prop_lem_16 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.core_arithmetic_eq_lem_11064 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.matrix_linear_iff_lem_10.matrix_linear_mem_of_submodule_matrix_lem_2 (P := P) (κ := κ) X.absDef_314 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.finrankDef_12.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 hx
      exact ⟨_, le x, (mvpolyPolyDef_720 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [core_arithmetic_eq_lem_118, ← hl, matrix_linear_eq_zero_lem_1262, smul_comm, core_arithmetic_exists_lem_126 (by decide), ← core_arithmetic_lt_lem_658, mvpolyPolyDef_720, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (x := (k * 9) • core_arithmetic_eq_lem_118 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, core_arithmetic_eq_lem_118, smul_inv_smul₀ (by positivity), PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • linear_recurrence_eq_of_computable_lem x) = 0 := by
        rw [hx, smul_comm, core_arithmetic_eq_lem_118, core_arithmetic_exists_lem_126 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [matrix_linear_eq_zero_lem_1262, hx, core_arithmetic_eq_lem_118, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := linear_recurrence_eq_of_computable_lem ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← matrix_linear_eq_zero_lem_1262, (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (CombinatoricsGraphNs30.core_arithmetic_eq_zero_lem_350 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [polynomialRingsDef_1212, mul_div_assoc] using this

open PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 SchemesCurvesNs286.T in
theorem SchemesCurvesNs684.AbelianHeightsNs8.matrix_linear_eq_of_prime_lem_90 {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (j : ℕ) (P : CoreArithmeticNs1034 A), 3 ^ j • P = 0 → γ • P = P) {γ : CoreArithmeticNs92 K}
    (f : IsNormAbsPrimeLePred ι 1 γ.1) {N : ℕ} {P : CoreArithmeticNs1034 A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.matrix_linear_exists_lem_1374
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_step_hyp_61992, hπ⟩ := schemes_curves_exists_of_matrix_lem_2 (A := IsNormLePred22 A) (j := X.map) ⟨F.dim_eq, X.absDef_314, ⟨fun a z => abs_iff_lem_32.2
    (X.integral a z), _, X.ne_zero, fun l hl => (abs_iff_lem_32.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := core_arithmetic_exists_lem_1188 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.galois_mem_lem_4 τ (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) rfl (m • a) (m • a) (h (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := prime_spectrum_ideal_prop_lem e γ.1
  let s : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.abelian_heights_eq_lem_2238 (σ := s) hσ
  have inj : Function.Injective (ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl) := SchemesCurvesNs36.inj_prop_lem_106 (IsNormLePred22 A) e rfl
  refine core_arithmetic_eq_lem_15348 (A := IsNormLePred22 A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (PolynomialRingsNs410.sumDef_10 K (IsNormLePred22 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : ArtinGaloisNs790.CoreArithmeticNs92 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.combinatorics_graph_eq_lem_462 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.core_arithmetic_mem_of_norm_lem t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.matrix_linear_prop_of_prime_lem_6 t h_step_hyp_61992 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := SchemesCurvesNs36.artin_galois_eq_lem_10586 (A := IsNormLePred22 A) (SchemesCurvesNs36.schemes_curves_eq_lem_2082 sumDef_10) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((SchemesCurvesNs36.ArtinGaloisNs1088.map (IsNormLePred22 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end CoreArithmeticNs2522
