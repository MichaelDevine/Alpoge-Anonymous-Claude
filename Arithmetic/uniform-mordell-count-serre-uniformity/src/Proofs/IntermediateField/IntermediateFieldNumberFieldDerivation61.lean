module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation63
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs2153
open AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma of_derivation_lem_36 {D : Derivation F K K} {a : K} (h_step_47264 : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 h_step_47264) h2.symm

lemma aux_le_lem_10582 (hG : aux_sym_8606 G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (aux_lem_6251 G hG).2.2.2.1 i j b b hij le_rfl

lemma aux_le_lem_9707 (hG : aux_sym_8606 G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (aux_lem_6251 G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma aux_le_lem_5717 (hG : aux_sym_8606 G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((aux_lem_6251 G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma eval_eq_of_poly_lem_14 (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma le_of_poly_coeff_lem_21 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := aux_le_lem_6085 hc hx
  have aux_sym_7333 : 0 ≤ M := (aux_le_lem_3525 _).trans (hM 0)
  have aux_sym_5417 : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' aux_sym_7333]

lemma eval_le_of_poly_coeff_lem_6 {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := of_poly_coeff_lem_33 hq hh h0
  have h1 := log_le_of_poly_lem_2 hS x 0
  rw [evalEval_C, aux_eq_zero_lem_269.1] at h1
  have hx := aux_le_lem_3525 x
  have aux_sym_5417 : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have aux_sym_7858 : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have aux_sym_755 : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right aux_sym_7858 hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have aux_sym_6438 : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma alg_hom_lem_128 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    aux_sym_96 F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [aux_eq_zero_lem_269.1]; exact hH
    · rw [coeff_zero, aux_eq_zero_lem_269.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [aux_eq_zero_lem_269.2]; exact hH
    · rw [aux_eq_zero_lem_269.1]; exact hH
  · simp

lemma alg_hom_eq_lem_97 (hV : AuxNs1781) {O : aux_decl_252 F K} {f : K} (hf : f ∈ O.1) (c : F) :
    aux_sym_42 O (f + algebraMap F K c) = aux_sym_42 O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have h_step_29086 : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, h_step_29086⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma aux_eq_zero_lem_1962 {O : aux_decl_252 F K} {f : K} (hf : f ∉ O.1) : aux_sym_42 O f = 0 := by
  simp [aux_sym_42, hf]


lemma le_of_derivation_poly_lem_2 (hV : AuxNs1781) (hG : aux_sym_8606 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : AuxNs6188 P t y) (hP : auxDef_682 P g) (h_step_31056 : aux_decl_136 P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : aux_sym_96 F t y g H a) (hb : aux_sym_96 F t y g H b) (h_step_47264 : D a ≠ 0) :
    {O : aux_decl_252 F K | G^[20] g * (1 + H + ht (aux_sym_42 O a)) < ht (aux_sym_42 O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (coeff_le_of_poly_lem_8 P 0 0).1.trans h_step_31056
  have aux_sym_6778 := of_derivation_lem_36 h_step_47264
  have ha0 : a ≠ 0 := fun h => aux_sym_6778 (h ▸ isAlgebraic_zero)
  have h_step_7558 : ∀ O : aux_decl_252 F K, aux_sym_42 O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_le_lem_10582 hG g h
  have h_step_51548 : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have aux_sym_7098 : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => aux_le_lem_5717 hG g hx
  have aux_sym_8244 : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases aux_sym_989 : b = 0
  · subst aux_sym_989
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, h_step_7558, aux_eq_zero_lem_269.1] at hO
    have := aux_le_lem_3525 (aux_sym_42 O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (h_step_51548 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := AuxNs6188.aux_lem_200 hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have h_step_14708 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, h_step_20187, h_step_48223, h_step_10428⟩ := poly_ne_zero_lem_2 hG hM hP h_step_31056 ha aux_sym_6778
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact h_step_20187 (Polynomial.ext fun n => by simp [h n])
  set aux_sym_753 := G^[3] g with aux_sym_5308
  set aux_sym_10324 := G^[6] g with h_step_17493
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set aux_sym_8165 : Set (aux_decl_252 F K) := {O | aux_sym_42 O b = 0 ∨
    aux_sym_10324 * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O b)} with h_step_8288
  set aux_sym_10208 : Set (aux_decl_252 F K) := {O | aux_sym_42 O a = 0 ∨
    aux_sym_10324 * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O a)} with h_step_37252
  set Ti : Set (aux_decl_252 F K) := {O | t ∉ O.1} with hTi
  set aux_sym_2594 : Set (aux_decl_252 F K) := {O | P.leadingCoeff.eval (aux_sym_42 O t) = 0} with h_step_15425
  set aux_sym_1100 : F → Set (aux_decl_252 F K) := fun c => {O | aux_sym_42 O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : aux_decl_252 F K | G^[20] g * (1 + H + ht (aux_sym_42 O a)) < ht (aux_sym_42 O b)} ⊆
      aux_sym_8165 ∪ aux_sym_10208 ∪ Ti ∪ aux_sym_2594 ∪ ⋃ c ∈ S, aux_sym_1100 c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨h_step_22230, h_step_48833⟩, h_step_21574⟩, h_step_40838⟩, h_step_38500⟩ := hn
    simp only [h_step_8288, h_step_37252, hTi, h_step_15425, Set.mem_ofPred_eq, not_or, not_lt, not_not] at h_step_22230 h_step_48833 h_step_21574 h_step_40838
    have h_step_33697 := mem_of_poly_eval_lem hV hM h_step_21574 h_step_40838
    have h_step_15612 : a ∈ O.1 := by
      by_contra h; exact h_step_48833.1 (aux_eq_zero_lem_1962 h)
    have hψ : (Ψ.coeff i0).eval (aux_sym_42 O a) ≠ 0 := by
      intro h0; apply h_step_38500; rw [Set.mem_iUnion₂]
      refine ⟨aux_sym_42 O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots aux_sym_8999]; exact h0
      · show aux_sym_42 O (a + algebraMap F K (-(aux_sym_42 O a))) = 0
        rw [alg_hom_eq_lem_97 hV h_step_15612]; ring
    have hrel := (eq_of_poly_lem_303 hV h_step_15612 h_step_21574 Ψ).2
    rw [h_step_10428, h_step_7558] at hrel
    have hc0 : Ψ.map (evalRingHom (aux_sym_42 O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (aux_sym_42 O a))).eval (aux_sym_42 O t) = 0 := by
      rw [← eval_eq_of_poly_lem_14]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (aux_sym_42 O a))).natDegree ≤ aux_sym_753 := natDegree_map_le.trans h_step_48223.1.1
    have h_step_12098 : (0 : ℝ) ≤ aux_sym_753 * (1 + H) := mul_nonneg (h_step_51548 3) (by linarith)
    have hvt := le_of_poly_coeff_lem_21 hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact eval_le_of_poly_coeff_lem_6 (h_step_48223.1.2 i) (fun j => h_step_48223.2 i j) h_step_12098 _)
    have h_step_50477 : auxDef_8561 t y P = 0 := hM.root
    have h_step_20342 := (eq_of_poly_lem_303 hV h_step_21574 h_step_33697 P).2
    rw [h_step_50477, h_step_7558] at h_step_20342
    have h_step_4974 : P.map (evalRingHom (aux_sym_42 O t)) ≠ 0 := fun h => h_step_40838 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have h_step_37560 : (P.map (evalRingHom (aux_sym_42 O t))).eval (aux_sym_42 O y) = 0 := by
      rw [← eval_eq_of_poly_lem_14]; exact h_step_20342.symm
    have hvy := le_of_poly_coeff_lem_21 h_step_4974 h_step_37560 (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact eval_le_of_poly_coeff_lem_6 (hP.2 i) (fun j => (coeff_le_of_poly_lem_8 P i j).2.trans h_step_31056) hH _)
    have hvb := h_step_22230.2
    set X := 1 + H + ht (aux_sym_42 O a) with hX
    have hva := aux_le_lem_3525 (aux_sym_42 O a)
    have h_step_29964 := aux_le_lem_3525 (aux_sym_42 O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (aux_sym_753 : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [h_step_51548 3]
    have aux_sym_7635 : 1 + (aux_sym_753 : ℝ) * (1 + H) + ht (aux_sym_42 O a) ≤ e * X := by
      have := mul_nonneg (h_step_51548 3) hva; rw [he, hX]; nlinarith
    have aux_sym_4725 : 2 * e ^ 3 * (1 + (aux_sym_753 : ℝ) * (1 + H) + ht (aux_sym_42 O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have aux_sym_5959 : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have h_step_3309 : ht (aux_sym_42 O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (aux_sym_753 : ℝ) * (1 + H) + ht (aux_sym_42 O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have aux_sym_7167 : 1 + H + ht (aux_sym_42 O t) ≤ U := by rw [hU]; nlinarith
    have aux_sym_6595 : 0 ≤ e ^ 5 := by positivity
    have aux_sym_8118 : 1 ≤ U := by rw [hU]; nlinarith
    have aux_sym_4350 : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) aux_sym_8118
    have h_step_47402 : ht (aux_sym_42 O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (aux_sym_42 O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (aux_sym_42 O b) ≤ (aux_sym_10324 : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (aux_sym_10324 : ℝ) * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)) := hvb
        _ ≤ (aux_sym_10324 : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : aux_sym_10324 * (1 + 3 * (aux_sym_753 + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (aux_sym_753 + 1) ^ 5)) ≤ G^[20] g := by
      have aux_sym_6438 := (aux_le_lem_9707 hG (le_refl aux_sym_753) (aux_sym_7098 (x := 1) (by norm_num))).1
      have aux_sym_6135 := (aux_le_lem_9707 hG aux_sym_6438 ((aux_sym_7098 (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have aux_sym_1912 := (aux_le_lem_9707 hG ((aux_sym_7098 (x := 3) (by norm_num)).trans (mono (by norm_num))) aux_sym_6135).2.1
      have a7 := (aux_le_lem_9707 hG ((aux_sym_7098 (x := 1) (by norm_num)).trans (mono (by norm_num))) aux_sym_1912).1
      have aux_sym_9087 := (aux_le_lem_9707 hG aux_sym_8244 (aux_sym_7098 (x := 1) (by norm_num))).1
      have aux_sym_7089 := (aux_le_lem_9707 hG aux_sym_9087 ((aux_sym_7098 (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have aux_sym_4226 := (aux_le_lem_9707 hG ((aux_sym_7098 (x := 3) (by norm_num)).trans (mono (by norm_num))) aux_sym_7089).2.1
      have h_step_40029 := (aux_le_lem_9707 hG (aux_sym_4226.trans (mono (by norm_num))) a7).2.1
      have aux_sym_9575 := (aux_le_lem_9707 hG (a7.trans (mono (by norm_num))) h_step_40029).1
      have h_step_39544 := (aux_le_lem_9707 hG (mono (i := 6) (j := 9) (by norm_num)) aux_sym_9575).2.1
      exact h_step_39544.trans (mono (by norm_num))
    have h_step_28810 : ((aux_sym_10324 : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (aux_sym_42 O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right h_step_28810 (by linarith))
    linarith
  have h_step_47354 : g ≤ G g := ((aux_lem_6251 G hG).1 g).le
  have h_step_24890 : ∀ c ∈ S, (aux_sym_1100 c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with h_step_6656
    have hc1 : 0 ≤ ht (-c) := aux_le_lem_3525 _
    have h_step_45867 : 0 ≤ H1 := by linarith
    have hrep := aux_lem_10383 hG h_step_45867 (aux_lem_21971 ha le_rfl (by linarith))
      (alg_hom_lem_128 (t := t) (y := y) (g := g) h_step_45867 (-c) (by linarith))
    have aux_sym_8036 : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply aux_sym_6778
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have aux_sym_4939 : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((aux_lem_6251 G hG).1 g))
    have h_step_46105 : aux_decl_136 P ≤ G g * (1 + H1) := by nlinarith
    have := eq_zero_of_poly_lem_33 hV hG hM ⟨hP.1.trans h_step_47354, fun i => (hP.2 i).trans h_step_47354⟩ h_step_46105
      hrep aux_sym_8036
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have h_step_42921 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have h_step_26336 : aux_sym_8165.encard ≤ aux_sym_10324 := eq_zero_of_poly_lem_33 hV hG hM hP h_step_31056 hb aux_sym_989
  have h_step_31011 : aux_sym_10208.encard ≤ aux_sym_10324 := eq_zero_of_poly_lem_33 hV hG hM hP h_step_31056 ha ha0
  have h_step_21109 : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := finrank_le_lem_20 hV hM.transcendental hfin
  have h_step_49960 : aux_sym_2594.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    poly_finrank_eq_zero_lem hV hM.transcendental hfin h_step_14708
  have h_step_20526 : (⋃ c ∈ S, aux_sym_1100 c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S aux_sym_1100).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ h_step_24890).trans ?_
    simp [nsmul_eq_mul]
  have h_step_15706 : S.card ≤ aux_sym_753 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h_step_48223.1.2 i0))
  have u1 := Set.encard_union_le aux_sym_8165 aux_sym_10208
  have aux_sym_8753 := Set.encard_union_le (aux_sym_8165 ∪ aux_sym_10208) Ti
  have aux_sym_10939 := Set.encard_union_le (aux_sym_8165 ∪ aux_sym_10208 ∪ Ti) aux_sym_2594
  have u4 := Set.encard_union_le (aux_sym_8165 ∪ aux_sym_10208 ∪ Ti ∪ aux_sym_2594) (⋃ c ∈ S, aux_sym_1100 c)
  have total : (aux_sym_8165 ∪ aux_sym_10208 ∪ Ti ∪ aux_sym_2594 ∪ ⋃ c ∈ S, aux_sym_1100 c).encard ≤ ((aux_sym_10324 + aux_sym_10324 + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (aux_sym_10939.trans (add_le_add (aux_sym_8753.trans (add_le_add
      (u1.trans (add_le_add h_step_26336 h_step_31011)) h_step_21109)) h_step_49960)) h_step_20526)
  have t1 := (aux_le_lem_9707 hG (le_refl aux_sym_10324) (le_refl aux_sym_10324)).1
  have t2 := (aux_le_lem_9707 hG (aux_sym_7098 (x := 2) (by norm_num)) (hn.trans aux_sym_8244)).2.1
  have aux_sym_9222 := (aux_le_lem_9707 hG ((h_step_42921.trans aux_sym_8244).trans (mono (by norm_num))) t2).2.1
  have aux_sym_8421 := (aux_le_lem_9707 hG (h_step_15706.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have aux_sym_9739 := (aux_le_lem_9707 hG t1 (t2.trans (mono (by norm_num)))).1
  have aux_sym_7625 := (aux_le_lem_9707 hG aux_sym_9739 (aux_sym_9222.trans (mono (by norm_num)))).1
  have aux_sym_1493 := (aux_le_lem_9707 hG aux_sym_7625 (aux_sym_8421.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast aux_sym_1493.trans (mono (by norm_num))))

end AuxNs3019.AuxNs6255.AuxNs2153
