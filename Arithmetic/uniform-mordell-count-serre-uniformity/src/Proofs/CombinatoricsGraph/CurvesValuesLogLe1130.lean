module
public import Proofs.CoreArithmetic.CurvesRingFinPlace14
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

namespace CombinatoricsGraphValuesNs2

section Heights
variable {F : Type} [Field F] [NumberField F]

private theorem log_le_lem_1130 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem log_sum_le_lem_126 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (f a) (∑ i ∈ s, f i)]

private theorem log_height_log_card_le_lem_2 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [log_height_le_lem_132 (f a) (∏ i ∈ s, f i)]

private theorem log_le_lem_392 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_abs_le_lem_132 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private theorem det_card_le_of_matrix_lem_46 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) {h : ℝ}
    (hA : ∀ i j, ht (A i j) ≤ h) :
    ht A.det ≤ (Fintype.card ι).factorial * (Fintype.card ι * h + 1) := by
  rw [Matrix.det_apply]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have h_abs_hyp_36 : ∀ σ : Equiv.Perm ι,
      ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) + Real.log 2 ≤ Fintype.card ι * h + 1 := by
    intro σ
    have hp : ht (∏ i, A (σ i) i) ≤ Fintype.card ι * h := by
      refine (log_height_log_card_le_lem_2 _ _).trans ?_
      calc ∑ i, ht (A (σ i) i) ≤ ∑ _i : ι, h := Finset.sum_le_sum fun i _ => hA _ _
        _ = Fintype.card ι * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs : ht (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ht (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
      · rw [e, one_smul]
      · rw [e, Units.neg_smul, one_smul, log_height_le_lem_20]
    rw [hs]
    linarith [log_le_lem_1130]
  calc _ ≤ ∑ _σ : Equiv.Perm ι, ((Fintype.card ι : ℝ) * h + 1) :=
        Finset.sum_le_sum fun σ _ => h_abs_hyp_36 σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem mvpoly_poly_le_lem_222 {p : F[X]} {s : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ s)
    (hc : ∀ j, ht (p.coeff j) ≤ H) {c : F} (h_le_hyp_11060 : ht c ≤ H) :
    ht (p.eval c) ≤ ((s + 1) * (s + 1) : ℕ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by omega)]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ ((s + 1 : ℕ) : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := log_height_le_lem_132 (p.coeff i) (c ^ i)
    rw [finrank_ne_zero_lem_20] at h1
    have h2 := hc i
    have h0 := log_height_le_lem_88 c
    have h3 : (i : ℝ) * ht c ≤ s * H := by nlinarith
    have := log_le_lem_1130
    push_cast
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), (((s + 1 : ℕ) : ℝ) * (1 + H)) := Finset.sum_le_sum h_abs_hyp_36
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end Heights

section h_step_hyp_54892

private theorem combinatorics_graph_le_lem_2280 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_796 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (combinatorics_graph_le_lem_2280 hG j b)
    · rw [le_antisymm h h']

private theorem combinatorics_graph_le_lem_3084 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_796 hG h b)

private theorem combinatorics_graph_le_lem_1942 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_2278 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_360 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := combinatorics_graph_le_lem_3084 hG hx (le_max_left i j)
  have hy' := combinatorics_graph_le_lem_3084 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_3134 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_le_lem_2512 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    g ^ 3 * (2 * g + 1) + g * (2 * g + 3) + 2 ≤ G^[99] g ∧
      g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 ≤ G^[99] g := by
  have hg0 : g ≤ G^[0] g := le_rfl
  have c1 := combinatorics_graph_le_lem_3134 hG (c := 1) (by norm_num) g
  have c2 := combinatorics_graph_le_lem_3134 hG (c := 2) (by norm_num) g
  have matrix_linear_eq_lem_12938 := combinatorics_graph_le_lem_3134 hG (c := 3) (by norm_num) g
  have hA := combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG (combinatorics_graph_le_lem_1942 hG hg0 matrix_linear_eq_lem_12938)
    (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 hg0) c1)) (combinatorics_graph_le_lem_2278 hG hg0 (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 hg0) matrix_linear_eq_lem_12938))) c2
  have h_le_hyp_9768 := (Nat.factorial_le_pow g).trans (combinatorics_graph_le_lem_1942 hG hg0 hg0)
  have hB := combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG h_le_hyp_9768 (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG hg0
    (combinatorics_graph_le_lem_1942 hG (combinatorics_graph_le_lem_360 hG (combinatorics_graph_le_lem_2278 hG c2 hg0) c1) c2)) c1)) hg0) c1
  exact ⟨combinatorics_graph_le_lem_3084 hG hA (by norm_num), combinatorics_graph_le_lem_3084 hG hB (by norm_num)⟩

end h_step_hyp_54892

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem combinatorics_graph_eq_lem_1334 (hV : SchemesCurvesNs258) (O : points_2 F K) {x d : K} (hx : x ∈ O.1)
    (hd : d ∈ O.1) (i : ℕ) : value_2 O (x ^ i * d) = value_2 O x ^ i * value_2 O d := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hxi : x ^ i ∈ O.1 := pow_mem hx i
  rw [← hφ ⟨x ^ i * d, mul_mem hxi hd⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨d, hd⟩, ← map_pow, ← map_mul]
  rfl

end Values

end CombinatoricsGraphValuesNs2

open CombinatoricsGraphValuesNs2 CoreArithmeticRingNs4 in
theorem combinatorics_graph_eq_lem_5608 : IsCoreArithmeticEqPred1902 := by
  intro hV _ G G' hL _ F K _ _ _ _ 𝓑 P₀ y g H q hS hP hN
  classical
  have hG := hL.1
  obtain ⟨h_step_hyp_51620, hfac⟩ := combinatorics_graph_le_lem_2512 hG g
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.nat_deg_ne_zero_fld l l' a h
      have := hS.card_le_lem_162 l
      have := hS.card_le_lem_162 l'
      omega
  have hcard : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have hH : 0 ≤ H := (log_height_le_lem_88 _).trans (hS.table 0 0 0 0)
  have polynomial_rings_le_lem_1402 : ∀ j, 𝓑.t ∈ (q j).1 ∧ ht (value_2 (q j) 𝓑.t) ≤ H := fun j => (hP j).2.2 𝓑.t (Or.inl rfl)
  have h_step_hyp_61806 : ∀ j a, 𝓑.ω a ∈ (q j).1 ∧ ht (value_2 (q j) (𝓑.ω a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have h_diff_hyp_96 : ∀ j a, 𝓑.dual a ∈ (q j).1 ∧ ht (value_2 (q j) (𝓑.dual a)) ≤ H := fun j a =>
    (hP j).2.2 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))
  set Δ : F → F := fun c => (matrixDetDef_80 𝓑.m 𝓑.table).eval c with hΔ
  set V : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 F := Matrix.of fun j b => value_2 (q j) (𝓑.s b) with hV'
  set S₀ : Finset F := ((Finset.univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1))) ×ˢ
    Finset.range (2 * g + 1)).image fun p => (𝓑.table p.1.1 p.1.2.1 p.1.2.2).coeff p.2 with h_eq_hyp_2056
  set S₁ : Finset F := {((𝓑.m + 1 : F))⁻¹, V.det⁻¹} with hS₁
  set S₂ : Finset F := Finset.univ.biUnion fun j =>
    ({value_2 (q j) 𝓑.t, (Δ (value_2 (q j) 𝓑.t))⁻¹} ∪ Finset.univ.image fun a => value_2 (q j) (𝓑.ω a)) ∪
      (Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image fun e => (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹
    with hS₂
  set h_step_hyp_9336 : ℕ := g.factorial * (g * (2 * g + 1) ^ 2 + 1) + g + 1 with h_eq_hyp_7904
  have h_le_hyp_5586 : (0 : ℝ) ≤ (g.factorial : ℝ) * (g * (2 * g + 1) ^ 2 + 1) := by positivity
  have h_le_hyp_12492 : (g : ℝ) + 1 ≤ h_step_hyp_9336 := by rw [h_eq_hyp_7904]; push_cast; linarith
  have h_le_hyp_9064 : (1 : ℝ) ≤ h_step_hyp_9336 := by have : (0 : ℝ) ≤ g := by positivity
                                                       linarith
  have hfin : ∀ x : F, ht x ≤ h_step_hyp_9336 * (1 + H) → ht x ≤ G' g * (1 + H) := fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac.trans (hL.2 g)) (by linarith))
  refine ⟨(S₀ ∪ S₁ ∪ S₂).filter (· ≠ 0), ?_, ?_, ?_⟩
  ·
    refine (Finset.card_filter_le _ _).trans (le_trans ?_ (h_step_hyp_51620.trans (hL.2 g)))
    have h0 : S₀.card ≤ (𝓑.m + 1) ^ 3 * (2 * g + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ, Finset.card_range]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf
      rfl
    have h1 : S₁.card ≤ 2 := Finset.card_le_two
    have h2 : S₂.card ≤ Fintype.card 𝓑.WittSubspaceNs16 * (2 * g + 3) := by
      have hj : ∀ j, (({value_2 (q j) 𝓑.t, (Δ (value_2 (q j) 𝓑.t))⁻¹} ∪
          Finset.univ.image fun a => value_2 (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image
            (fun e => (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹)).card ≤ 2 * g + 3 := by
        intro j
        refine (Finset.card_union_le _ _).trans ?_
        have ha := (Finset.card_union_le ({value_2 (q j) 𝓑.t, (Δ (value_2 (q j) 𝓑.t))⁻¹} : Finset F)
          (Finset.univ.image fun a => value_2 (q j) (𝓑.ω a))).trans
          (Nat.add_le_add Finset.card_le_two Finset.card_image_le)
        have hb := (Finset.card_image_le (s := Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1))
          (f := fun e => (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹))
        rw [Finset.card_range] at hb
        rw [Finset.card_univ, Fintype.card_fin] at ha
        omega
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : (S₀ ∪ S₁ ∪ S₂).card ≤ S₀.card + S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le S₀ S₁) _)
    have h4 : (𝓑.m + 1) ^ 3 * (2 * g + 1) ≤ g ^ 3 * (2 * g + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3)
    have h5 : Fintype.card 𝓑.WittSubspaceNs16 * (2 * g + 3) ≤ g * (2 * g + 3) := Nat.mul_le_mul_right _ hcard
    omega
  ·
    intro s hs
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    refine ⟨hs0, hfin s ?_⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · obtain ⟨⟨⟨l, l', a⟩, j⟩, -, rfl⟩ := Finset.mem_image.1 hs
        exact (hS.table l l' a j).trans (by nlinarith)
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · rw [log_height_eq_lem_14]
          have h1 := log_le_lem_392 (F := F) (𝓑.m + 1)
          push_cast at h1
          have h2 : ((𝓑.m : ℝ) + 1) ≤ g := by exact_mod_cast hm
          nlinarith
        · rw [Finset.mem_singleton.1 hs, log_height_eq_lem_14]
          have h_step_hyp_1538 : ∀ j b, ht (V j b) ≤ (g + 1) * (1 + H) := by
            intro j b
            have hi : (b.2 : ℕ) ≤ g := by have := hS.card_le_lem_162 b.1; omega
            have e : V j b = value_2 (q j) 𝓑.t ^ (b.2 : ℕ) * value_2 (q j) (𝓑.dual b.1) :=
              combinatorics_graph_eq_lem_1334 hV (q j) (polynomial_rings_le_lem_1402 j).1 (h_diff_hyp_96 j b.1).1 _
            rw [e]
            have h1 := log_height_le_lem_132 (value_2 (q j) 𝓑.t ^ (b.2 : ℕ)) (value_2 (q j) (𝓑.dual b.1))
            rw [finrank_ne_zero_lem_20] at h1
            have hi' : ((b.2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
            have h2 := (polynomial_rings_le_lem_1402 j).2
            have h3 := (h_diff_hyp_96 j b.1).2
            have h4 := log_height_le_lem_88 (value_2 (q j) 𝓑.t)
            nlinarith
          refine (det_card_le_of_matrix_lem_46 V h_step_hyp_1538).trans ?_
          have hc : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) ≤ g := by exact_mod_cast hcard
          have hf : ((Fintype.card 𝓑.WittSubspaceNs16).factorial : ℝ) ≤ g.factorial := by
            exact_mod_cast Nat.factorial_le hcard
          have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) < (Fintype.card 𝓑.WittSubspaceNs16).factorial := by positivity
          have hg0 : (0 : ℝ) ≤ g := by positivity
          rw [h_eq_hyp_7904]
          push_cast
          have hA : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * ((g + 1) * (1 + H)) + 1 ≤
              ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
            have e1 : (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * ((g + 1) * (1 + H)) ≤ g * ((g + 1) * (1 + H)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
            have matrix_linear_eq_lem_9940 : (g : ℝ) + 1 ≤ (2 * g + 1) ^ 2 := by nlinarith
            have e2 : (g : ℝ) * ((g + 1) * (1 + H)) ≤ g * (2 * g + 1) ^ 2 * (1 + H) := by
              have := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (by positivity : (0 : ℝ) ≤ g * (1 + H))
              nlinarith
            nlinarith
          have hB : (0 : ℝ) ≤ (Fintype.card 𝓑.WittSubspaceNs16 : ℝ) * ((g + 1) * (1 + H)) + 1 := by positivity
          nlinarith [Nat.factorial_pos g]
    · obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
      rcases Finset.mem_union.1 hs with hs | hs
      · rcases Finset.mem_union.1 hs with hs | hs
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (polynomial_rings_le_lem_1402 j).2.trans (by nlinarith)
          · rw [Finset.mem_singleton.1 hs, log_height_eq_lem_14, hΔ]
            simp only
            rw [matrixDetDef_80, ← Polynomial.coe_evalRingHom, RingHom.map_det]
            have h_step_hyp_1538 : ∀ l l', ht (((Polynomial.evalRingHom (value_2 (q j) 𝓑.t)).mapMatrix
                (matrixDef_802 𝓑.m 𝓑.table)) l l') ≤ ((2 * g + 1) * (2 * g + 1) : ℕ) * (1 + H) :=
              fun l l' => mvpoly_poly_le_lem_222 hH (hd l l' 0) (hS.table l l' 0) (polynomial_rings_le_lem_1402 j).2
            refine (det_card_le_of_matrix_lem_46 _ h_step_hyp_1538).trans ?_
            rw [Fintype.card_fin]
            have hc : ((𝓑.m + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hm
            have hf : ((𝓑.m + 1).factorial : ℝ) ≤ g.factorial := by
              exact_mod_cast Nat.factorial_le hm
            have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) < (𝓑.m + 1).factorial := by positivity
            rw [h_eq_hyp_7904]
            push_cast at hc ⊢
            have hA : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 ≤
                ((g * (2 * g + 1) ^ 2 + 1 : ℝ)) * (1 + H) := by
              have e1 : ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) ≤
                  g * ((2 * g + 1) * (2 * g + 1) * (1 + H)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
              nlinarith
            have hB : (0 : ℝ) ≤ ((𝓑.m : ℝ) + 1) * ((2 * g + 1) * (2 * g + 1) * (1 + H)) + 1 := by
              positivity
            nlinarith [Nat.factorial_pos g]
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
          exact (h_step_hyp_61806 j a).2.trans (by nlinarith)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        rw [log_height_eq_lem_14]
        have matrix_linear_eq_zero_lem_1192 : (e : ℝ) ≤ g := by
          have := Finset.mem_range.1 he
          exact_mod_cast (show e ≤ g by omega)
        have h1 := abelian_heights_le_lem_870 ((e : ℕ) : F) (value_2 (q j) 𝓑.t)
        have h2 := log_le_lem_392 (F := F) e
        have h3 := (polynomial_rings_le_lem_1402 j).2
        have h4 := log_le_lem_1130
        nlinarith
  ·
    intro w hw h_eq_hyp_4264
    have key : ∀ x ∈ S₀ ∪ S₁ ∪ S₂, w x ≤ 1 := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact h_eq_hyp_4264 x (Finset.mem_filter.2 ⟨hx, h0⟩)
    have hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1 := by
      intro l l' a j
      by_cases hj : j ≤ 2 * g
      · exact key _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨((l, l', a), j), Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 (by omega)⟩, rfl⟩)))
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hd l l' a; omega), map_zero]
        exact zero_le_one
    have hm' : w ((𝓑.m + 1 : F))⁻¹ ≤ 1 :=
      key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have coreArithmeticDef_2740 : ∀ j x, x ∈ ({value_2 (q j) 𝓑.t, (Δ (value_2 (q j) 𝓑.t))⁻¹} ∪
        Finset.univ.image fun a => value_2 (q j) (𝓑.ω a)) ∪
          (Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image
            (fun e => (((e : ℕ) : F) - value_2 (q j) 𝓑.t)⁻¹) → w x ≤ 1 := fun j x hx =>
      key x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩))
    have h_step_hyp_57022 : ∀ j, w (value_2 (q j) 𝓑.t) ≤ 1 := fun j =>
      coreArithmeticDef_2740 j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have h_step_hyp_5452 : ∀ j, w (Δ (value_2 (q j) 𝓑.t))⁻¹ ≤ 1 := fun j =>
      coreArithmeticDef_2740 j _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))
    have h_step_hyp_39014 : ∀ j a, w (value_2 (q j) (𝓑.ω a)) ≤ 1 := fun j a =>
      coreArithmeticDef_2740 j _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)))
    refine ⟨fun j b k => (core_arithmetic_le_of_coeff_lem_4 hV 𝓑 y H (q j) (hP j) w hw hT hm' (h_step_hyp_57022 j) (h_step_hyp_39014 j)
      (h_step_hyp_5452 j) b k).2, h_step_hyp_57022, fun j e he => ?_, ?_⟩
    · exact coreArithmeticDef_2740 j _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e, Finset.mem_range.2 (by omega), rfl⟩))
    · exact key _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))))

end Corollaries.Curves
