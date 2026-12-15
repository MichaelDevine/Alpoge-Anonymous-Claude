import Proofs.ArtinGalois.CoreArithmeticNs2522SizeCoreArithmeticModel
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart15

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

variable {K : schemesCurvesDef_174} [NumberField K] {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem SchemesCurvesNs684.AbelianHeightsNs8.matrix_linear_exists_lem_1374 {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _}
    (cover : F.AbelianHeightsNs8 X) :
    ∃ Y : CombinatoricsGraphNs30 g (k * 9) _ _, F.AbelianHeightsNs8 Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • wittSubspaceDef_170 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (MatrixStruct42 (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← core_arithmetic_exists_lem_126 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.absDef_314, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • wittSubspaceDef_170 l = _
    rw [smul_comm, mul_smul, core_arithmetic_exists_lem_126 (by decide)]
  · obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    change N.mulVec (matrixDef_640 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (matrixDef_640 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem CoreArithmeticNs118.matrix_linear_prop_of_prime_lem_6 {M : artinGaloisDef_1604} {ε C Γ} [AddCommGroup C] {X : CombinatoricsGraphNs30 g (k * 9) C Γ}
    {Y : MatrixLinearStruct148 M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : ArtinGaloisStruct462 →+* PadicAlgCl p} {a₀} (h : CoreArithmeticNs118 ι Y.θ a₀) (t : p ≠ 3)
      (h_step_hyp_61992 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • wittSubspaceDef_170 l) {σ : Γ} {γ : RingAut ArtinGaloisStruct462}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : IsPrimePropPred28 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : WittSubspaceStruct296 (Fin g)}
    (ha : X.map (n ^ 2 • wittSubspaceDef_998 a) = 0) (move : X.action σ (X.map (wittSubspaceDef_998 a)) = X.map
      (wittSubspaceDef_998 a')) (b : CoreArithmeticStruct10 (Fin g) 9) :
    ‖ι (wittSubspaceDef_944 9 ε Y.θ ((16 * n) • a) b - 1 * wittSubspaceDef_944 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have one := ArtinGaloisNs1422.norm_eq_lem_316 (ε := ι) (ArtinGaloisNs1422.polynomial_rings_prop_lem_998 Y.finrankDef_12)
  have matrix_linear_eq_zero_lem_1262 (m : ℕ) (x : WittSubspaceStruct296 (Fin g)) : wittSubspaceDef_998 (m • x) = m • wittSubspaceDef_998 x :=
    map_nsmul (AddMonoidHom.mk' wittSubspaceDef_998 core_arithmetic_eq_lem_4126) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : CoreArithmeticStruct10 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : matrixDef_680 b' = matrixDef_680 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [matrixDef_680, b'] <;> push_cast <;> field_simp
  have tb : X.matrix_linear_prop_lem_16 b' = complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (wittSubspaceDef_624 b))
    (matrixDef_518 X.Ω) := by
    rw [show wittSubspaceDef_998 (wittSubspaceDef_624 b) = matrixDef_680 b by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_18276]
    push_cast
    ring
  obtain ⟨κ, mvpolyPolyDef_720⟩ : ∃ κ, ∀ x, κ * matrixDef_518 X.Ω (wittSubspaceDef_998 x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_step_hyp_61992, Y.finrankDef_12.mvpolyPolyDef_720, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (wittSubspaceDef_194 (wittSubspaceDef_624 b) x) * (Y.θ (x + wittSubspaceDef_624 b) / Y.θ a₀)
  have v₁ (x) : κ * X.matrix_linear_prop_lem_16 b' (wittSubspaceDef_998 x) = e (v x) := by
    rw [tb, complex_analytic_prop_lem_48, mul_left_comm, ← core_arithmetic_eq_lem_4126, mvpolyPolyDef_720, core_arithmetic_eq_lem_8998,
      map_mul, Y.finrankDef_12.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + wittSubspaceDef_624 b))
  obtain ⟨G, hG, law⟩ := X.core_arithmetic_exists_lem_1184 σ b'
  have value (m : ℕ) (x x' : WittSubspaceStruct296 (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • wittSubspaceDef_998 x) = 0)
      (u : X.action σ (X.map (wittSubspaceDef_998 x)) = X.map (wittSubspaceDef_998 x')) :
        (σ.1 κ • G + -κ • X.matrix_linear_prop_lem_16 b') (wittSubspaceDef_998 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, matrix_linear_eq_zero_lem_1262 _ x, law m _ _ m₀ hx u, ← matrix_linear_eq_zero_lem_1262]
    simp [sub_eq_add_neg]
  have add (x y : ArtinGaloisStruct462) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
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
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    norm_eq_of_prime_lem_4 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.CoreArithmeticNs218 (σ.1 κ • G + -κ • X.matrix_linear_prop_lem_16 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.core_arithmetic_eq_lem_11064 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.matrix_linear_iff_lem_10.matrix_linear_mem_of_submodule_matrix_lem_2 (P := P) (κ := κ) X.absDef_314 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.finrankDef_12.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := complex_analytic_exists_lem_112 hx
      exact ⟨_, le x, (mvpolyPolyDef_720 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := complex_analytic_exists_lem_112 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := complex_analytic_iff_lem_10.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [core_arithmetic_eq_lem_118, ← hl, matrix_linear_eq_zero_lem_1262, smul_comm, core_arithmetic_exists_lem_126 (by decide), ← core_arithmetic_eq_lem_4126, mvpolyPolyDef_720,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        complex_analytic_exists_lem_112 (x := (k * 9) • core_arithmetic_eq_lem_118 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, core_arithmetic_eq_lem_118, smul_inv_smul₀ (by
          positivity), core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • wittSubspaceDef_998 x) = 0 := by
        rw [hx, smul_comm, core_arithmetic_eq_lem_118, core_arithmetic_exists_lem_126 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [matrix_linear_eq_zero_lem_1262, hx, core_arithmetic_eq_lem_118, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := wittSubspaceDef_998 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := complex_analytic_ne_zero_lem_14 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← matrix_linear_eq_zero_lem_1262,
          (complex_analytic_iff_lem_10.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (CombinatoricsGraphNs30.core_arithmetic_eq_zero_lem_350 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [wittSubspaceDef_944, mul_div_assoc] using this

theorem SchemesCurvesNs684.AbelianHeightsNs8.matrix_linear_eq_of_prime_lem_90 {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _}
    (cover : F.AbelianHeightsNs8 X) {p : ℕ}
    [Fact p.Prime] {ι : ArtinGaloisStruct462 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : primeDef_36 K, IsPrimePropPred28 ι 1 γ.1 → ∀ (j : ℕ) (P : SchemesCurvesStruct194 A),
      3 ^ j • P = 0 → γ • P = P) {γ : primeDef_36 K}
    (f : IsPrimePropPred28 ι 1 γ.1) {N : ℕ} {P : SchemesCurvesStruct194 A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.matrix_linear_exists_lem_1374
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_step_hyp_61992, hπ⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_of_matrix_lem (A := AbelianHeightsNs338.matrixDef_248 A) (j := X.map) ⟨F.dim_eq, X.absDef_314,
    ⟨fun a z => schemes_curves_iff_lem_120.2
    (X.integral a z), _, X.ne_zero, fun l hl => (schemes_curves_iff_lem_120.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := core_arithmetic_exists_lem_1188 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.galois_mem_lem_4 τ (core_arithmetic_prop_of_inj_lem b.le τ) rfl (m • a) (m • a) (h (core_arithmetic_prop_of_inj_lem b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e γ.1
  let s : schemesCurvesDef_498 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.abelian_heights_eq_lem_2238 (σ := s) hσ
  have inj : Function.Injective (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (i := algebraMap K ArtinGaloisStruct462) e rfl) :=
    inj_prop_lem_244 (AbelianHeightsNs338.matrixDef_248 A) e rfl
  refine core_arithmetic_eq_lem_15348 (A := AbelianHeightsNs338.matrixDef_248 A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (matrix_eq_lem_1900 K (AbelianHeightsNs338.matrixDef_248 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : primeDef_158 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.combinatorics_graph_eq_lem_462 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.core_arithmetic_mem_of_norm_lem t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.matrix_linear_prop_of_prime_lem_6 t h_step_hyp_61992 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          schemes_curves_eq_lem_2704 (A := AbelianHeightsNs338.matrixDef_248 A)
          (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((SchemesCurvesPointsNs2.schemesCurvesDef_528 (AbelianHeightsNs338.matrixDef_248 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

private theorem core_arithmetic_eq_zero_lem_470 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (core_arithmetic_eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem core_arithmetic_eq_zero_lem_870 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine core_arithmetic_eq_zero_lem_470 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine core_arithmetic_eq_zero_lem_470 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem core_arithmetic_eq_lem_3308 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (core_arithmetic_eq_zero_lem_870 (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem CoreArithmeticModelNs4.core_arithmetic_prop_of_prime_lem_58 {g p : ℕ} [Fact p.Prime] {ι : artinGaloisDef_782 →+* PadicAlgCl p}
    {e : artinGaloisDef_782 →+* ℂ} {c c' : ℂ}
    {y y' : CoreArithmeticStruct10 (Fin g) 9 → artinGaloisDef_782} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : CoreArithmeticModelNs4 ι y) :
    CoreArithmeticModelNs4 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := norm_ne_zero_of_prime_lem_16 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : artinGaloisDef_1604} [NumberField K] [NumberField M] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782}
  {g p : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
    [Fact p.Prime] {ι : artinGaloisDef_782 →+* PadicAlgCl p}

omit [NumberField K] in
theorem core_arithmetic_iff_lem_140 (b : AbelianHeightsNs338.ArtinGaloisNs292 A X π) (t : p ≠ 3)
    (all : (∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ (j : ℕ) (P : SchemesCurvesStruct92 A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ P : SchemesCurvesStruct92 A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, CoreArithmeticNs118 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (core_arithmetic_exists_lem_1188 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.galois_mem_lem_4 τ (core_arithmetic_prop_of_inj_lem b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (core_arithmetic_prop_of_inj_lem b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.IsIntegralExistsPred.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := core_arithmetic_exists_lem_1102 γ.1 (S ∪ Finset.univ.image fun i => (β i : artinGaloisDef_782))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsPrimePropPred8 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using ArtinGaloisNs1422.polynomial_rings_prop_of_prime_lem_22 f k
  refine core_arithmetic_eq_lem_3308 (fun n z => (matrix_eq_lem_1900 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine core_arithmetic_eq_lem_15348 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.combinatorics_graph_eq_lem_462 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.galois_mem_lem_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.core_arithmetic_prop_lem_394 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : schemesCurvesDef_174} [NumberField K] {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k : ℕ}

theorem SchemesCurvesNs684.core_arithmetic_eq_zero_lem_538 (F : SchemesCurvesNs684 A e g) {Ω} {y : CoreArithmeticStruct10 (Fin g) 9 →
    ArtinGaloisStruct462} (k₀ : k ≠ 0)
    (cover : CombinatoricsGraphNs90 F.exp.ker Ω k) (rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 9 Ω)) (nat_deg_ne_zero_of_coeff_lem : IsArtinGaloisExistsPred398 A)
      {w : primeSpectrumDef_50 K}
    (t : ¬ IsIdealMemPred10 w 3) : IsSchemesCurvesPropPred20 A w ↔ ∀ E : IsWittSubspaceExistsPred246 w, CoreArithmeticModelNs4 E.e y ∧
      ∀ s : primeDef_36 K, IsPrimePropPred28 E.e 1 s.1 →
      ∀ P : SchemesCurvesStruct194 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, inf_place_fld_8, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := nat_deg_ne_zero_of_coeff_lem e g F
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  let j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (matrixDef_640 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_of_matrix_lem (A := AbelianHeightsNs338.matrixDef_248 A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact schemes_curves_iff_lem_120.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := schemes_curves_iff_lem_120.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, N₀, hj⟩ hε
  have point (c : CoreArithmeticStruct10 (Fin g) 9) :
    wittSubspaceDef_998 (wittSubspaceDef_624 c) = matrixDef_680 c := by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624]
  have value (c) : κ * e (y c) = X.c * e (X.θ (wittSubspaceDef_624 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.finrankDef_12.mvpolyPolyDef_720 (wittSubspaceDef_624 c) :)
  have c₀ : X.c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 X.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have val_iff_lem_160 (E : IsWittSubspaceExistsPred246 w) (m : ℕ) : IsIdealMemPred10 w m ↔ E.p ∣ m :=
    (SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : IsWittSubspaceExistsPred246 w) : E.p ≠ 3 := fun q => t ((val_iff_lem_160 E 3).2 q.dvd)
  have key (E : IsWittSubspaceExistsPred246 w) := core_arithmetic_iff_lem_140 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.matrix_linear_eq_of_prime_lem_90 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (core_arithmetic_iff_lem_478 (ne E)).2
    ((h E).1.core_arithmetic_prop_of_prime_lem_58 inf_place_fld_8 value)⟩ γ f m R fun d => o ((val_iff_lem_160 E m).2 d)⟩
  obtain ⟨three, wittSubspaceDef_676⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((val_iff_lem_160 E m).1 d)
  exact ⟨((core_arithmetic_iff_lem_478 (ne E)).1 wittSubspaceDef_676).core_arithmetic_prop_of_prime_lem_58 c₀ fun a => (value a).symm, three⟩

end CoreArithmeticNs2522

end
