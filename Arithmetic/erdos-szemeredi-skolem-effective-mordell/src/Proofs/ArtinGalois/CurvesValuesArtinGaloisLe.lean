module
public import Proofs.CombinatoricsGraph.CurvesArithCardNcardSum
public import Proofs.ArtinGalois.CurvesSeparationLt12

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open CombinatoricsGraphArithNs
namespace CombinatoricsGraphArithNs

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem artin_galois_le_lem_3576 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized2 𝓑 P₀ y g H) : 𝓑.m + 1 ≤ g := by
  have h1 := hS.model.natDegree_eq
  have h2 : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω]
    simp
  have h3 := hS.degree.1
  omega

theorem artin_galois_le_lem_1062 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized2 𝓑 P₀ y g H) : 0 ≤ H :=
  (log_height_le_lem_88 _).trans (hS.table 0 0 0 0)

theorem matrix_linear_eq_lem_6208 (O : points_2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f * g) = value_2 O f * value_2 O g := by
  obtain ⟨φ, hφ, -⟩ := (PolynomialRingsPolyNs2 F K).1 O
  have h := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at h
  exact h

theorem artin_galois_eq_lem_8008 (O : points_2 F K) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    value_2 O (f ^ n) = value_2 O f ^ n := by
  obtain ⟨φ, hφ, -⟩ := (PolynomialRingsPolyNs2 F K).1 O
  have h := map_pow φ ⟨f, hf⟩ n
  rw [hφ, hφ] at h
  exact h

theorem artin_galois_le_lem_3118 {𝓑 : CombinatoricsGraphNs10 F K} {y : K} {H : ℝ} {O : points_2 F K}
    (hO : WittSubspaceSystemNs 𝓑 y H O) (a : 𝓑.WittSubspaceNs16) : ht (value_2 O (𝓑.s a)) ≤ (a.2 + 1 : ℕ) * H := by
  obtain ⟨htm, h_step_hyp_7972⟩ := hO.2.2 𝓑.t (Or.inl rfl)
  obtain ⟨hdm, h_step_hyp_60666⟩ := hO.2.2 (𝓑.dual a.1) (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))
  have matrix_linear_eq_lem_7668 : 𝓑.t ^ (a.2 : ℕ) ∈ O.1 := pow_mem htm _
  unfold CombinatoricsGraphNs10.s
  rw [matrix_linear_eq_lem_6208 O matrix_linear_eq_lem_7668 hdm, artin_galois_eq_lem_8008 O htm]
  refine (log_height_le_lem_132 _ _).trans ?_
  rw [finrank_ne_zero_lem_20]
  push_cast
  nlinarith [log_height_le_lem_88 (value_2 O 𝓑.t)]

theorem log_eq_lem_16 (e : ℕ) : ht (e : F) = Real.log e := by
  have h := log_abs_le_lem_132 (F := F) (e : ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at h
  rw [h]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · rw [max_eq_left (by exact_mod_cast he)]

theorem log_card_sum_le_lem_84 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp only [div_mul_cancel₀ _ hd.ne']
  linarith

theorem log_le_lem_1512 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    (hS : Sized2 𝓑 P₀ y g H) (l l' a : Fin (𝓑.m + 1)) (e : ℕ) :
    ht ((𝓑.table l l' a).eval (e : F)) ≤
      (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) := by
  set p := 𝓑.table l l' a with hp
  have IsPolyCoeffNatDegLePred6 : p.natDegree < 2 * g + 1 := by
    by_cases h0 : p = 0
    · rw [h0]; simp
    · have hle : p.natDegree + 𝓑.d a ≤ 𝓑.d l + 𝓑.d l' := 𝓑.nat_deg_ne_zero_fld l l' a h0
      have := hS.card_le_lem_162 l
      have := hS.card_le_lem_162 l'
      omega
  rw [eval_eq_sum_range' IsPolyCoeffNatDegLePred6]
  refine (log_card_sum_le_lem_84 _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (2 * g + 1),
      ht (p.coeff i * (e : F) ^ i) ≤ H + i * Real.log e := by
    intro i _
    refine (log_height_le_lem_132 _ _).trans ?_
    rw [finrank_ne_zero_lem_20, log_eq_lem_16]
    have := hS.table l l' a i
    rw [← hp] at this
    linarith
  have hsum := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul] at hsum
  have coreArithmeticDef_2274 : (∑ i ∈ Finset.range (2 * g + 1), (i : ℝ)) = g * (2 * g + 1) := by
    have h := Finset.sum_range_id_mul_two (2 * g + 1)
    have h' : (∑ i ∈ Finset.range (2 * g + 1), i) = g * (2 * g + 1) := by
      have : (2 * g + 1 - 1) = 2 * g := by omega
      rw [this] at h
      nlinarith
    have h'' := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast at h''
    exact h''
  rw [coreArithmeticDef_2274, nsmul_eq_mul] at hsum
  simp only [Finset.card_range]
  push_cast at hsum ⊢
  linarith

theorem card_eq_zero_lem_20 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {H : ℝ}
    (hS : Sized2 𝓑 P₀ y 1 H) : Fintype.card 𝓑.WittSubspaceNs16 = 0 := by
  have hm : 𝓑.m = 0 := by have := artin_galois_le_lem_3576 hS; omega
  rw [Fintype.card_sigma]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : l = 0 := Fin.ext (by have := l.isLt; simp; omega)
  subst hl
  simp [𝓑.d_zero]

theorem log_le_lem_1492 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.WittSubspaceNs16 → points_2 F K} (hS : Sized2 𝓑 P₀ y g H) (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j))
    (a j : 𝓑.WittSubspaceNs16) : ht (matrixDef_728 𝓑 q a j) ≤ 2 * (g ^ 3 * H + g * Real.log (g + 1)) := by
  have hH := artin_galois_le_lem_1062 hS
  have hn : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have hnr : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) ≤ g := by exact_mod_cast hn
  unfold matrixDef_728
  refine (log_card_le_of_matrix_lem_12 _ a j).trans ?_
  have h_step_hyp_1538 : ∀ i b : 𝓑.WittSubspaceNs16,
      ht ((Matrix.of fun j b => value_2 (q j) (𝓑.s b)) i b) ≤ g * H := by
    intro i b
    simp only [Matrix.of_apply]
    refine (artin_galois_le_lem_3118 (hq i) b).trans ?_
    have hb : (b.2 : ℕ) + 1 ≤ g := by
      have := b.2.isLt
      have := hS.card_le_lem_162 b.1
      omega
    have hb' : (((b.2 : ℕ) + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hb' hH
  have hsum : ∑ i : 𝓑.WittSubspaceNs16, ∑ b : 𝓑.WittSubspaceNs16,
      ht ((Matrix.of fun j b => value_2 (q j) (𝓑.s b)) i b) ≤
        (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * ((Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * (g * H)) := by
    calc _ ≤ ∑ i : 𝓑.WittSubspaceNs16, ∑ b : 𝓑.WittSubspaceNs16, (g : ℝ) * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => h_step_hyp_1538 i b
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have h_le_hyp_6738 : (0 : ℝ) ≤ g * H := mul_nonneg (Nat.cast_nonneg _) hH
  have h1 : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * ((Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * (g * H)) ≤ g ^ 3 * H := by
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝓑.WittSubspaceNs16 := Nat.cast_nonneg _
    calc _ ≤ (g : ℝ) * ((g : ℝ) * (g * H)) := by gcongr
      _ = _ := by ring
  have diff_on_diff_exists_lem_8 : Real.log ((Fintype.card 𝓑.WittSubspaceNs16 + 1 : ℕ) : ℝ) ≤ Real.log (g + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log ((Fintype.card 𝓑.WittSubspaceNs16 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card 𝓑.WittSubspaceNs16) : (0 : ℝ) ≤ _)])
  have h2 : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * Real.log ((Fintype.card 𝓑.WittSubspaceNs16 + 1 : ℕ) : ℝ) ≤
      g * Real.log (g + 1) := by
    gcongr
  linarith

def logDef_46 (g : ℕ) (H : ℝ) : ℝ :=
  (2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1) * H + (2 * g ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2)

theorem artin_galois_eq_lem_5102 (O : points_2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f * g) = value_2 O f * value_2 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (PolynomialRingsPolyNs2 F K).1 O
  have h1 := hφ ⟨f * g, mul_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f * g, mul_mem hf hg⟩ = φ ⟨f, hf⟩ * φ ⟨g, hg⟩ := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem artin_galois_eq_lem_1360 (O : points_2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f + g) = value_2 O f + value_2 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (PolynomialRingsPolyNs2 F K).1 O
  have h1 := hφ ⟨f + g, add_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f + g, add_mem hf hg⟩ = φ ⟨f, hf⟩ + φ ⟨g, hg⟩ := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem artin_galois_eq_lem_4846 (O : points_2 F K) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    value_2 O (f - g) = value_2 O f - value_2 O g := by
  obtain ⟨φ, hφ, -, -⟩ := (PolynomialRingsPolyNs2 F K).1 O
  have h1 := hφ ⟨f - g, sub_mem hf hg⟩
  have h2 := hφ ⟨f, hf⟩
  have h3 := hφ ⟨g, hg⟩
  have h4 : φ ⟨f - g, sub_mem hf hg⟩ = φ ⟨f, hf⟩ - φ ⟨g, hg⟩ := map_sub φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [← h1, h4, h2, h3]

theorem sum_mem_lem_226 (O : points_2 F K) (c : F) : value_2 O (algebraMap F K c) = c :=
  ((PolynomialRingsPolyNs2 F K).1 O).choose_spec.2.1 c

theorem sum_mem_lem_1230 (O : points_2 F K) {ι : Type} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ O.1) : value_2 O (∑ i ∈ s, x i) = ∑ i ∈ s, value_2 O (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sum_mem_lem_226 O 0
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ O.1 := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      artin_galois_eq_lem_1360 O (hx i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem sum_prod_le_lem_60 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_prod_le s x
  simp only [ht]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem artin_galois_le_lem_3164 {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
    {q : 𝓑.WittSubspaceNs16 → points_2 F K} (hS : Sized2 𝓑 P₀ y g H) (hq : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j))
    (hN : SchemesCurvesNs390 𝓑 q) {c : F} (hc : IsCardProdExistsPred10 𝓑 q c) : ht c ≤ logDef_46 g H := by
  have hm := artin_galois_le_lem_3576 hS
  have hH := artin_galois_le_lem_1062 hS
  have hg1 : 1 ≤ g := by omega
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_abs_hyp_162 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
  have hn : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  set L := Real.log (2 * g + 2) with hL
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by linarith)
  have diff_on_diff_exists_lem_8 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * g + 2 → Real.log x ≤ L := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hx0
    · simpa using h_le_hyp_4022
    · exact Real.log_le_log hx0 hx
  have h_step_hyp_10186 : ∀ e : ℕ, e ≤ g → Real.log e ≤ L := fun e he =>
    diff_on_diff_exists_lem_8 e (Nat.cast_nonneg e) (by have : (e : ℝ) ≤ g := by exact_mod_cast he
                                                        linarith)
  have h_log_eq_hyp_6 : Real.log 2 ≤ L := diff_on_diff_exists_lem_8 2 (by norm_num) (by linarith)
  have log_height_abs_le_lem : ∀ e : ℕ, e ≤ g → ht ((e : ℕ) : F) ≤ L := by
    intro e he
    have h := log_abs_le_lem_132 (F := F) (e : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]
    apply diff_on_diff_exists_lem_8 _ (le_trans zero_le_one (le_max_right _ _))
    have : (e : ℝ) ≤ g := by exact_mod_cast he
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact max_le (by linarith) (by linarith)
  have polynomial_rings_le_lem_1402 : ∀ j, ht (value_2 (q j) 𝓑.t) ≤ H := fun j => ((hq j).2.2 𝓑.t (Or.inl rfl)).2
  have hdiff : ∀ (j : 𝓑.WittSubspaceNs16) (e : ℕ), e ≤ g → ht ((e : F) - value_2 (q j) 𝓑.t) ≤ 2 * L + H := by
    intro j e he
    have h1 := abelian_heights_le_lem_870 ((e : F)) (value_2 (q j) 𝓑.t)
    have h3 := log_height_abs_le_lem e he
    have h2 := polynomial_rings_le_lem_1402 j
    linarith
  have hfin : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α ≤ 2 * g ^ 3 + 2 * g ^ 2 + 2 * g + 1 →
      β ≤ 2 * g ^ 3 + g ^ 2 + 2 * g + 3 → α * H + β * L ≤ logDef_46 g H := by
    intro α β _ _ hα hβ
    unfold logDef_46
    exact add_le_add (mul_le_mul_of_nonneg_right hα hH) (mul_le_mul_of_nonneg_right hβ h_le_hyp_4022)
  have hg2 : (0 : ℝ) ≤ g ^ 2 := by positivity
  have hg3 : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ h_eq_hyp_9244
  rcases hc with ⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, (⟨j, rfl⟩ | rfl | rfl)⟩
  · rcases hf with rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩
    · refine (polynomial_rings_le_lem_1402 j).trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.ω l) (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2.trans ?_
      have := hfin 1 0 zero_le_one le_rfl (by nlinarith) (by nlinarith)
      linarith
    · refine (artin_galois_le_lem_3118 (hq j) a).trans ?_
      have ha : a.2.1 + 1 ≤ g := by
        have h1 := a.2.isLt
        have h2 := hS.card_le_lem_162 a.1
        omega
      have h_mem_hyp_1580 : ((a.2.1 + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast ha
      have := hfin ((a.2.1 + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl (by nlinarith) (by nlinarith)
      linarith
    · have matrix_linear_eq_zero_lem_1192 : e ≤ g := he.trans hn
      by_cases hmem : matrixSumDef_28 𝓑 e a b ∈ (q j).1
      · have h_mem_hyp_2992 : 𝓑.t ∈ (q j).1 := ((hq j).2.2 _ (Or.inl rfl)).1
        have h_step_hyp_22704 : ∀ l, 𝓑.dual l ∈ (q j).1 := fun l =>
          ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
        have h_step_hyp_12284 : ∀ c : F, algebraMap F K c ∈ (q j).1 := (q j).2.1
        have h_mem_hyp_922 : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem (h_step_hyp_12284 _) h_mem_hyp_2992
        have hvu : value_2 (q j) (algebraMap F K (e : F) - 𝓑.t) = (e : F) - value_2 (q j) 𝓑.t := by
          rw [artin_galois_eq_lem_4846 _ (h_step_hyp_12284 _) h_mem_hyp_2992, sum_mem_lem_226]
        have h_ne_zero_hyp_870 : value_2 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
          rw [hvu, sub_ne_zero]
          exact (hN.2.1 j e he).symm
        have hu0 : algebraMap F K (e : F) - 𝓑.t ≠ 0 := by
          intro h
          apply h_ne_zero_hyp_870
          rw [h]
          simpa using sum_mem_lem_226 (q j) 0
        have hnum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            matrixSumDef_28 𝓑 e a b * (algebraMap F K (e : F) - 𝓑.t) := by
          unfold matrixSumDef_28
          rw [div_mul_cancel₀ _ hu0]
        have h_step_hyp_8780 : value_2 (q j) (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval (e : F))) =
            ∑ l, value_2 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F) := by
          rw [sum_mem_lem_1230 _ _ _ (fun l _ => mul_mem (h_step_hyp_22704 l) (h_step_hyp_12284 _))]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [artin_galois_eq_lem_5102 _ (h_step_hyp_22704 l) (h_step_hyp_12284 _), sum_mem_lem_226]
        have zmodDef_48 : value_2 (q j) (matrixSumDef_28 𝓑 e a b) =
            (∑ l, value_2 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) /
              ((e : F) - value_2 (q j) 𝓑.t) := by
          rw [← hvu, eq_div_iff h_ne_zero_hyp_870, ← artin_galois_eq_lem_5102 _ hmem h_mem_hyp_922, ← hnum, h_step_hyp_8780]
        rw [zmodDef_48]
        refine (log_height_le_lem_150 _ _).trans ?_
        have hsum := log_card_sum_le_lem_84 (Finset.univ : Finset (Fin (𝓑.m + 1)))
          (fun l => value_2 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F))
        have h_abs_hyp_36 : ∀ l : Fin (𝓑.m + 1), ht (value_2 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by
          intro l
          refine (log_height_le_lem_132 _ _).trans ?_
          have h1 := ((hq j).2.2 (𝓑.dual l) (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).2
          have h2 := log_le_lem_1512 hS l b a e
          have h3 := h_step_hyp_10186 e matrix_linear_eq_zero_lem_1192
          have h4 : Real.log (2 * g + 1) ≤ L := diff_on_diff_exists_lem_8 _ (by positivity) (by linarith)
          have h5 : g * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
            apply mul_le_mul_of_nonneg_left h3; positivity
          linarith
        have h_eq_hyp_1790 : ∑ l : Fin (𝓑.m + 1), ht (value_2 (q j) (𝓑.dual l) * (𝓑.table l b a).eval (e : F)) ≤
            (𝓑.m + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) := by
          refine (Finset.sum_le_sum fun l _ => h_abs_hyp_36 l).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
        have hcard : Real.log ((Finset.univ : Finset (Fin (𝓑.m + 1))).card) ≤ L := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact diff_on_diff_exists_lem_8 _ (by positivity) (by push_cast; linarith)
        have hd := hdiff j e matrix_linear_eq_zero_lem_1192
        have hinner : 0 ≤ H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L) := by positivity
        have hmul : ((𝓑.m : ℝ) + 1) * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) ≤
            g * (H + ((2 * g + 1) * H + g * (2 * g + 1) * L + L)) :=
          mul_le_mul_of_nonneg_right h_abs_hyp_162 hinner
        have := hfin (2 * g ^ 2 + 2 * g + 1) (2 * g ^ 3 + g ^ 2 + g + 3) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith)
        nlinarith
      · have h0 : value_2 (q j) (matrixSumDef_28 𝓑 e a b) = 0 := by
          simp [value_2, hmem]
        rw [h0, mvpoly_poly_sum_ne_zero_lem_2]
        have := hfin 0 0 le_rfl le_rfl (by nlinarith) (by nlinarith)
        linarith
  · refine (log_le_lem_1492 hS hq a j).trans ?_
    have h1 : Real.log (g + 1) ≤ L := diff_on_diff_exists_lem_8 _ (by positivity) (by linarith)
    have h2 : (g : ℝ) * Real.log (g + 1) ≤ g * L := mul_le_mul_of_nonneg_left h1 (by positivity)
    have := hfin (2 * g ^ 3) (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [log_height_eq_lem_14]
    refine (hdiff j e (he.trans hn)).trans ?_
    have := hfin 1 2 zero_le_one zero_le_two (by nlinarith) (by nlinarith)
    linarith
  · refine (sum_prod_le_lem_60 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith
  · rw [log_height_eq_lem_14]
    refine (sum_prod_le_lem_60 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdiff j e (he.trans hn)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnR : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) ≤ g := by exact_mod_cast hn
    have h0 : 0 ≤ 2 * L + H := by positivity
    have h1 := mul_le_mul_of_nonneg_right hnR h0
    have := hfin g (2 * g) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
    nlinarith

end Values

end CombinatoricsGraphArithNs
end Corollaries.Curves
