module
public import Proofs.ArtinGalois.ArtinGaloisNs908ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs908ArtinGalois2054
public import Proofs.CombinatoricsGraph.ArtinGaloisNs908CombinatoricsGraphEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs908
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma artin_galois_prop_lem_482 {D : Derivation F K K} {a : K} (h_eq_hyp_8248 : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 h_eq_hyp_8248) h2.symm

lemma artin_galois_le_lem_3752 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j b b hij le_rfl

lemma artin_galois_le_lem_3408 (hG : CoreArithmeticNs3170 G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma core_arithmetic_le_lem_3744 (hG : CoreArithmeticNs3170 G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma artin_galois_eq_lem_4458 (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma artin_galois_le_of_coeff_nat_deg_lem_6 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := coeff_sum_le_of_poly_nat_deg_lem hc hx
  have prop_fld_1538 : 0 ≤ M := (log_height_le_lem_50 _).trans (hM 0)
  have diff_on_diff_exists_lem_8 : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' prop_fld_1538]

lemma artin_galois_le_of_coeff_nat_deg_lem_2 {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := combinatorics_graph_prop_of_coeff_nat_deg_lem_4 hq hh h0
  have h1 := log_le_lem_444 hS x 0
  rw [evalEval_C, combinatorics_graph_eq_zero_lem_74.1] at h1
  have hx := log_height_le_lem_50 x
  have diff_on_diff_exists_lem_8 : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have matrix_linear_eq_lem_9940 : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have matrix_linear_eq_lem_662 : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have polynomial_rings_le_lem_1128 : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma artin_galois_prop_lem_1908 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    CoreArithmeticNs42 F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [combinatorics_graph_eq_zero_lem_74.1]; exact hH
    · rw [coeff_zero, combinatorics_graph_eq_zero_lem_74.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [combinatorics_graph_eq_zero_lem_74.2]; exact hH
    · rw [combinatorics_graph_eq_zero_lem_74.1]; exact hH
  · simp

lemma artin_galois_eq_lem_2470 (hV : SchemesCurvesNs258) {O : points_2 F K} {f : K} (hf : f ∈ O.1) (c : F) :
    value_2 O (f + algebraMap F K c) = value_2 O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have h_mem_hyp_2236 : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, h_mem_hyp_2236⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma ncard_abs_ne_zero_lem_8 {O : points_2 F K} {f : K} (hf : f ∉ O.1) : value_2 O f = 0 := by
  simp [value_2, hf]


lemma ncard_abs_le_lem_18 (hV : SchemesCurvesNs258) (hG : CoreArithmeticNs3170 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : IsModel P t y) (hP : DegreeLe P g) (h_step_hyp_35220 : height_2 P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : CoreArithmeticNs42 F t y g H a) (hb : CoreArithmeticNs42 F t y g H b) (h_eq_hyp_8248 : D a ≠ 0) :
    {O : points_2 F K | G^[20] g * (1 + H + ht (value_2 O a)) < ht (value_2 O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (coeff_le_lem_48 P 0 0).1.trans h_step_hyp_35220
  have matrix_linear_mem_lem_1702 := artin_galois_prop_lem_482 h_eq_hyp_8248
  have ha0 : a ≠ 0 := fun h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_zero)
  have h_step_hyp_8582 : ∀ O : points_2 F K, value_2 O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => artin_galois_le_lem_3752 hG g h
  have h_lt_hyp_2122 : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have witt_subspace_eq_lem_2272 : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => core_arithmetic_le_lem_3744 hG g hx
  have coreArithmeticDef_2204 : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · subst polynomial_rings_eq_lem_496
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, h_step_hyp_8582, combinatorics_graph_eq_zero_lem_74.1] at hO
    have := log_height_le_lem_50 (value_2 O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (h_lt_hyp_2122 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := IsModel.convex_measure_eq_of_measurable_lem hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have h_ne_zero_hyp_500 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, h_eq_hyp_3550, h_step_hyp_54450, h_step_hyp_11838⟩ := combinatorics_graph_ne_zero_lem_56 hG hM hP h_step_hyp_35220 ha matrix_linear_mem_lem_1702
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact h_eq_hyp_3550 (Polynomial.ext fun n => by simp [h n])
  set MatrixLinearNs238 := G^[3] g with val_fld_3162
  set PolynomialRingsNs2174 := G^[6] g with h_le_hyp_4848
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set MatrixLinearNs2122 : Set (points_2 F K) := {O | value_2 O b = 0 ∨
    PolynomialRingsNs2174 * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O b)} with h_mem_hyp_680
  set IsArtinGaloisEqPred2082 : Set (points_2 F K) := {O | value_2 O a = 0 ∨
    PolynomialRingsNs2174 * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O a)} with h_step_hyp_42240
  set Ti : Set (points_2 F K) := {O | t ∉ O.1} with hTi
  set MatrixLinearNs748 : Set (points_2 F K) := {O | P.leadingCoeff.eval (value_2 O t) = 0} with h_ne_zero_hyp_538
  set MatrixLinearNs332 : F → Set (points_2 F K) := fun c => {O | value_2 O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : points_2 F K | G^[20] g * (1 + H + ht (value_2 O a)) < ht (value_2 O b)} ⊆
      MatrixLinearNs2122 ∪ IsArtinGaloisEqPred2082 ∪ Ti ∪ MatrixLinearNs748 ∪ ⋃ c ∈ S, MatrixLinearNs332 c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨h_step_hyp_25116, h_step_hyp_55160⟩, h_step_hyp_24344⟩, h_step_hyp_46244⟩, h_mem_hyp_2976⟩ := hn
    simp only [h_mem_hyp_680, h_step_hyp_42240, hTi, h_ne_zero_hyp_538, Set.mem_ofPred_eq, not_or, not_lt, not_not] at h_step_hyp_25116 h_step_hyp_55160 h_step_hyp_24344 h_step_hyp_46244
    have h_mem_hyp_2612 := combinatorics_graph_mem_lem_268 hV hM h_step_hyp_24344 h_step_hyp_46244
    have h_mem_hyp_1278 : a ∈ O.1 := by
      by_contra h; exact h_step_hyp_55160.1 (ncard_abs_ne_zero_lem_8 h)
    have hψ : (Ψ.coeff i0).eval (value_2 O a) ≠ 0 := by
      intro h0; apply h_mem_hyp_2976; rw [Set.mem_iUnion₂]
      refine ⟨value_2 O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots matrix_linear_eq_zero_lem_1390]; exact h0
      · show value_2 O (a + algebraMap F K (-(value_2 O a))) = 0
        rw [artin_galois_eq_lem_2470 hV h_mem_hyp_1278]; ring
    have hrel := (combinatorics_graph_mem_lem_386 hV h_mem_hyp_1278 h_step_hyp_24344 Ψ).2
    rw [h_step_hyp_11838, h_step_hyp_8582] at hrel
    have hc0 : Ψ.map (evalRingHom (value_2 O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (value_2 O a))).eval (value_2 O t) = 0 := by
      rw [← artin_galois_eq_lem_4458]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (value_2 O a))).natDegree ≤ MatrixLinearNs238 := natDegree_map_le.trans h_step_hyp_54450.1.1
    have h_le_hyp_3312 : (0 : ℝ) ≤ MatrixLinearNs238 * (1 + H) := mul_nonneg (h_lt_hyp_2122 3) (by linarith)
    have hvt := artin_galois_le_of_coeff_nat_deg_lem_6 hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact artin_galois_le_of_coeff_nat_deg_lem_2 (h_step_hyp_54450.1.2 i) (fun j => h_step_hyp_54450.2 i j) h_le_hyp_3312 _)
    have h_prod_le_hyp_18 : mvpolyPolyMvpolyDef_266 t y P = 0 := hM.root
    have h_eq_hyp_3578 := (combinatorics_graph_mem_lem_386 hV h_step_hyp_24344 h_mem_hyp_2612 P).2
    rw [h_prod_le_hyp_18, h_step_hyp_8582] at h_eq_hyp_3578
    have h_step_hyp_5688 : P.map (evalRingHom (value_2 O t)) ≠ 0 := fun h => h_step_hyp_46244 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have h_eq_zero_hyp_108 : (P.map (evalRingHom (value_2 O t))).eval (value_2 O y) = 0 := by
      rw [← artin_galois_eq_lem_4458]; exact h_eq_hyp_3578.symm
    have hvy := artin_galois_le_of_coeff_nat_deg_lem_6 h_step_hyp_5688 h_eq_zero_hyp_108 (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact artin_galois_le_of_coeff_nat_deg_lem_2 (hP.2 i) (fun j => (coeff_le_lem_48 P i j).2.trans h_step_hyp_35220) hH _)
    have hvb := h_step_hyp_25116.2
    set X := 1 + H + ht (value_2 O a) with hX
    have hva := log_height_le_lem_50 (value_2 O a)
    have h_ne_zero_hyp_1096 := log_height_le_lem_50 (value_2 O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (MatrixLinearNs238 : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [h_lt_hyp_2122 3]
    have core_arithmetic_le_lem_4728 : 1 + (MatrixLinearNs238 : ℝ) * (1 + H) + ht (value_2 O a) ≤ e * X := by
      have := mul_nonneg (h_lt_hyp_2122 3) hva; rw [he, hX]; nlinarith
    have core_arithmetic_le_lem_2850 : 2 * e ^ 3 * (1 + (MatrixLinearNs238 : ℝ) * (1 + H) + ht (value_2 O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have core_arithmetic_le_lem_3670 : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have h_step_hyp_3762 : ht (value_2 O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (MatrixLinearNs238 : ℝ) * (1 + H) + ht (value_2 O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have mvpolyPolyDef_950 : 1 + H + ht (value_2 O t) ≤ U := by rw [hU]; nlinarith
    have matrix_linear_eq_lem_8308 : 0 ≤ e ^ 5 := by positivity
    have val_fld_4958 : 1 ≤ U := by rw [hU]; nlinarith
    have core_arithmetic_eq_lem_9840 : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) val_fld_4958
    have h_step_hyp_53548 : ht (value_2 O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (value_2 O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (value_2 O b) ≤ (PolynomialRingsNs2174 : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (PolynomialRingsNs2174 : ℝ) * (1 + H + ht (value_2 O t) + ht (value_2 O y)) := hvb
        _ ≤ (PolynomialRingsNs2174 : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : PolynomialRingsNs2174 * (1 + 3 * (MatrixLinearNs238 + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (MatrixLinearNs238 + 1) ^ 5)) ≤ G^[20] g := by
      have polynomial_rings_le_lem_1128 := (artin_galois_le_lem_3408 hG (le_refl MatrixLinearNs238) (witt_subspace_eq_lem_2272 (x := 1) (by norm_num))).1
      have polynomial_rings_le_lem_1056 := (artin_galois_le_lem_3408 hG polynomial_rings_le_lem_1128 ((witt_subspace_eq_lem_2272 (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have polynomial_rings_exists_lem_148 := (artin_galois_le_lem_3408 hG ((witt_subspace_eq_lem_2272 (x := 3) (by norm_num)).trans (mono (by norm_num))) polynomial_rings_le_lem_1056).2.1
      have a7 := (artin_galois_le_lem_3408 hG ((witt_subspace_eq_lem_2272 (x := 1) (by norm_num)).trans (mono (by norm_num))) polynomial_rings_exists_lem_148).1
      have polynomial_rings_exists_lem_690 := (artin_galois_le_lem_3408 hG coreArithmeticDef_2204 (witt_subspace_eq_lem_2272 (x := 1) (by norm_num))).1
      have core_arithmetic_le_lem_4402 := (artin_galois_le_lem_3408 hG polynomial_rings_exists_lem_690 ((witt_subspace_eq_lem_2272 (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have val_fld_2500 := (artin_galois_le_lem_3408 hG ((witt_subspace_eq_lem_2272 (x := 3) (by norm_num)).trans (mono (by norm_num))) core_arithmetic_le_lem_4402).2.1
      have h_eq_hyp_6982 := (artin_galois_le_lem_3408 hG (val_fld_2500.trans (mono (by norm_num))) a7).2.1
      have matrix_linear_eq_lem_12148 := (artin_galois_le_lem_3408 hG (a7.trans (mono (by norm_num))) h_eq_hyp_6982).1
      have h_eq_hyp_6890 := (artin_galois_le_lem_3408 hG (mono (i := 6) (j := 9) (by norm_num)) matrix_linear_eq_lem_12148).2.1
      exact h_eq_hyp_6890.trans (mono (by norm_num))
    have h_le_hyp_8030 : ((PolynomialRingsNs2174 : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (value_2 O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right h_le_hyp_8030 (by linarith))
    linarith
  have h_le_hyp_13138 : g ≤ G g := ((core_arithmetic_eq_lem_4820 G hG).1 g).le
  have h_le_hyp_6934 : ∀ c ∈ S, (MatrixLinearNs332 c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with h_le_hyp_1782
    have hc1 : 0 ≤ ht (-c) := log_height_le_lem_50 _
    have h_le_hyp_12766 : 0 ≤ H1 := by linarith
    have hrep := artin_galois_eventually_lem_68 hG h_le_hyp_12766 (artin_galois_prop_lem_2054 ha le_rfl (by linarith))
      (artin_galois_prop_lem_1908 (t := t) (y := y) (g := g) h_le_hyp_12766 (-c) (by linarith))
    have coeff_ne_zero_of_val_lem : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply matrix_linear_mem_lem_1702
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have val_fld_2938 : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((core_arithmetic_eq_lem_4820 G hG).1 g))
    have h_le_hyp_12832 : height_2 P ≤ G g * (1 + H1) := by nlinarith
    have := ncard_abs_eq_zero_lem_20 hV hG hM ⟨hP.1.trans h_le_hyp_13138, fun i => (hP.2 i).trans h_le_hyp_13138⟩ h_le_hyp_12832
      hrep coeff_ne_zero_of_val_lem
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have h_diff_hyp_84 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have h_ncard_le_hyp_10 : MatrixLinearNs2122.encard ≤ PolynomialRingsNs2174 := ncard_abs_eq_zero_lem_20 hV hG hM hP h_step_hyp_35220 hb polynomial_rings_eq_lem_496
  have h_ncard_le_hyp_12 : IsArtinGaloisEqPred2082.encard ≤ PolynomialRingsNs2174 := ncard_abs_eq_zero_lem_20 hV hG hM hP h_step_hyp_35220 ha ha0
  have h_step_hyp_23828 : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := finrank_ncard_abs_le_lem_2 hV hM.transcendental hfin
  have h_ncard_le_hyp_18 : MatrixLinearNs748.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    finrank_ncard_nat_deg_eq_zero_lem hV hM.transcendental hfin h_ne_zero_hyp_500
  have h_card_ncard_le_hyp_2 : (⋃ c ∈ S, MatrixLinearNs332 c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S MatrixLinearNs332).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ h_le_hyp_6934).trans ?_
    simp [nsmul_eq_mul]
  have h_card_le_hyp_104 : S.card ≤ MatrixLinearNs238 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h_step_hyp_54450.1.2 i0))
  have u1 := Set.encard_union_le MatrixLinearNs2122 IsArtinGaloisEqPred2082
  have core_arithmetic_eq_lem_20322 := Set.encard_union_le (MatrixLinearNs2122 ∪ IsArtinGaloisEqPred2082) Ti
  have wittMvpolyPolyDef_84 := Set.encard_union_le (MatrixLinearNs2122 ∪ IsArtinGaloisEqPred2082 ∪ Ti) MatrixLinearNs748
  have u4 := Set.encard_union_le (MatrixLinearNs2122 ∪ IsArtinGaloisEqPred2082 ∪ Ti ∪ MatrixLinearNs748) (⋃ c ∈ S, MatrixLinearNs332 c)
  have total : (MatrixLinearNs2122 ∪ IsArtinGaloisEqPred2082 ∪ Ti ∪ MatrixLinearNs748 ∪ ⋃ c ∈ S, MatrixLinearNs332 c).encard ≤ ((PolynomialRingsNs2174 + PolynomialRingsNs2174 + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (wittMvpolyPolyDef_84.trans (add_le_add (core_arithmetic_eq_lem_20322.trans (add_le_add
      (u1.trans (add_le_add h_ncard_le_hyp_10 h_ncard_le_hyp_12)) h_step_hyp_23828)) h_ncard_le_hyp_18)) h_card_ncard_le_hyp_2)
  have t1 := (artin_galois_le_lem_3408 hG (le_refl PolynomialRingsNs2174) (le_refl PolynomialRingsNs2174)).1
  have t2 := (artin_galois_le_lem_3408 hG (witt_subspace_eq_lem_2272 (x := 2) (by norm_num)) (hn.trans coreArithmeticDef_2204)).2.1
  have matrix_linear_le_lem_2088 := (artin_galois_le_lem_3408 hG ((h_diff_hyp_84.trans coreArithmeticDef_2204).trans (mono (by norm_num))) t2).2.1
  have matrix_linear_lt_lem_352 := (artin_galois_le_lem_3408 hG (h_card_le_hyp_104.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have matrix_linear_eq_lem_12402 := (artin_galois_le_lem_3408 hG t1 (t2.trans (mono (by norm_num)))).1
  have matrix_linear_prop_lem_1706 := (artin_galois_le_lem_3408 hG matrix_linear_eq_lem_12402 (matrix_linear_le_lem_2088.trans (mono (by norm_num)))).1
  have matrix_linear_eq_lem_1684 := (artin_galois_le_lem_3408 hG matrix_linear_prop_lem_1706 (matrix_linear_lt_lem_352.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast matrix_linear_eq_lem_1684.trans (mono (by norm_num))))

end Corollaries.Curves.ArtinGaloisNs908
