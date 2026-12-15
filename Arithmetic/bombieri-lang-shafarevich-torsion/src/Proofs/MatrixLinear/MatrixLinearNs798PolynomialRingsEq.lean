module
public import Proofs.MatrixLinear.MatrixLinearNs798ValuesMatrixLinearEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.MatrixLinearNs798
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)


private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]

private theorem matrix_linear_eq_zero_lem_688 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem matrix_linear_eq_lem_8028 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]
  rfl

private theorem matrix_linear_eq_lem_4102 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]
  rfl

private theorem sum_mem_lem_1776 {K F σ : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (s : Finset σ) (x : σ → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_688 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      matrix_linear_eq_lem_8028 z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun k hk => hx k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hx k (Finset.mem_insert_of_mem hk)]

private theorem sum_mem_lem_2000 {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (N : σ → K)
    (e : σ → Derivation ℚ K K) (x : K) : (∑ m ∈ s, N m • e m) x = ∑ m ∈ s, N m * e m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

private theorem matrix_linear_prop_lem_1478 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k)
    (hL : a ≤ L') (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) : 𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨h1, hL, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have log_height_finrank_log_le_lem_8 : size (L' + sumDef_256 a k') ≤ size (L + sumDef_256 a k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)
  exact ⟨hd.trans log_height_finrank_log_le_lem_8, hn.trans (Nat.pow_le_pow_right (by omega) log_height_finrank_log_le_lem_8)⟩

private theorem matrix_linear_le_lem_2312 (a : ℕ) : sumDef_256 a 2 + sumDef_256 a 2 ≤ sumDef_256 a 4 := by
  unfold sumDef_256
  have hB : 2 ≤ (1000 * (a + 1)) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have : (1000 * (a + 1)) ^ 4 = (1000 * (a + 1)) ^ 2 * (1000 * (a + 1)) ^ 2 := by ring
  rw [this]
  nlinarith

private theorem matrix_linear_prop_lem_2530 {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L 4) :
    𝒢.SchemesCurvesNs180 a X L 2 ∧ 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2) 2 := by
  have := matrix_linear_le_lem_2312 a
  have ha := h.2.1
  exact ⟨matrix_linear_prop_lem_1478 h ha (by omega), matrix_linear_prop_lem_1478 h (by omega) (by omega)⟩

private theorem lin_indep_prop_of_matrix_lem {R m n p : Type} [Field R] [Fintype m] [Fintype n] {A : Matrix m n R}
    {B : Matrix n p R} (hA : LinearIndependent R A.row) (hB : LinearIndependent R B.row) :
    LinearIndependent R (A * B).row := by
  rw [Fintype.linearIndependent_iff] at hA hB ⊢
  intro g hg
  apply hA g
  have core_arithmetic_eq_lem_15176 : g ᵥ* (A * B) = 0 := by
    ext l
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using congrFun hg l
  rw [← Matrix.vecMul_vecMul] at core_arithmetic_eq_lem_15176
  have h2 := hB (g ᵥ* A) (by
    ext l
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using congrFun core_arithmetic_eq_lem_15176 l)
  ext k
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using h2 k

private theorem lin_indep_prop_of_matrix_lem_10 {R m n : Type} [Field R] [Fintype m] [Fintype n] {A : Matrix m n R}
    (h : A.rank = card m) : LinearIndependent R A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← h, Matrix.rank_eq_finrank_span_row]
  rfl

private theorem matrix_linear_prop_of_prime_lem_24 {ι ι' : Type} {w : Option Nat.Primes} {r : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : WittSubspaceNs514 w r x u) : WittSubspaceNs514 w r (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

section PolynomialRingsChainNs4
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem lin_indep_prop_of_submodule_lem {κ κ' β : Type} {b : κ → V} {v : κ' → V} {u : β → V}
    (hb : LinearIndependent K b) (h_mem_hyp_2074 : Submodule.span K (Set.range b) = Submodule.span K (Set.range v))
    (hvu : LinearIndependent K (Sum.elim v u)) : LinearIndependent K (Sum.elim b u) := by
  have h := linearIndependent_sum.1 hvu
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  exact hb.sum_type h.2.1 (h_mem_hyp_2074 ▸ h.2.2)

theorem matrix_linear_eq_of_lin_indep_submodule_lem_24 {κ κ' : Type} [Fintype κ] [Fintype κ'] {b : κ → V} {v : κ' → V}
    (hb : LinearIndependent K b) (core_arithmetic_eq_lem_15176 : LinearIndependent K v)
    (h_mem_hyp_2074 : Submodule.span K (Set.range b) = Submodule.span K (Set.range v)) : card κ = card κ' := by
  rw [← finrank_span_eq_card hb, ← finrank_span_eq_card core_arithmetic_eq_lem_15176, h_mem_hyp_2074]
end PolynomialRingsChainNs4

variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem matrix_eq_lem_2610 (𝒢 : Germ F) {κ κ' ι : Type} (d : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (e : κ' → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) :
    𝒢.polynomial_rings_eq_lem_4394 (Sum.elim d e) f = Matrix.fromRows (𝒢.polynomial_rings_eq_lem_4394 d f) (𝒢.polynomial_rings_eq_lem_4394 e f) := by
  ext (i | i) l <;> rfl

omit [CharZero F] in
theorem matrix_linear_eq_of_matrix_sum_lem_4 (𝒢 : Germ F) {μ ν ι : Type} [Fintype ν] (b : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (e : ν → Derivation ℚ 𝒢.K 𝒢.K) (N : Matrix μ ν 𝒢.K) (f : ι → 𝒢.K) (hb : ∀ y, b y = ∑ m, N y m • e m)
    (hN : ∀ y m, N y m ∈ 𝒢.z.A) (he : ∀ m l, e m (f l) ∈ 𝒢.z.A) :
    𝒢.polynomial_rings_eq_lem_4394 b f = N.map 𝒢.z.val * 𝒢.polynomial_rings_eq_lem_4394 e f := by
  ext y l
  simp only [Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hb y, sum_mem_lem_2000]
  rw [sum_mem_lem_1776 _ _ _ fun m _ => 𝒢.z.A.mul_mem (hN y m) (he m l)]
  exact Finset.sum_congr rfl fun m _ => matrix_linear_eq_lem_4102 _ (hN y m) (he m l)

theorem submodule_mem_lem_308 (h_step_hyp_21180 : MvpolyPolySumStruct8) {𝒢 : Germ F} {X L : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.CoreArithmeticNs36 X L v u)
    (d : Derivation ℚ 𝒢.K 𝒢.K) : d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := by
  have hD := (h_step_hyp_21180 F 𝒢 0 0 0).2.2.1
  have htop : Submodule.span 𝒢.K (Set.range 𝒢.D) = ⊤ := by
    refine eq_top_iff.2 fun d' _ => ?_
    rw [hD d']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_fg_top ⟨(Set.finite_range 𝒢.D).toFinset, by simpa using htop⟩
  have h1 := finrank_span_eq_card h.1.1
  have h2 := finrank_range_le_card (R := 𝒢.K) 𝒢.D
  have hW : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [h1, Fintype.card_sum, h.2]
    rw [Set.finrank, htop, finrank_top] at h2
    simpa using h2
  rw [hW]
  exact Submodule.mem_top

theorem matrix_sum_eq_of_submodule_lem (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred) {𝒢 : Germ F} {a X L : ℕ} {μ ν : Type} [Fintype μ] [Fintype ν]
    {d : μ → Derivation ℚ 𝒢.K 𝒢.K} {e : ν → Derivation ℚ 𝒢.K 𝒢.K} (hR : 𝒢.SchemesCurvesNs180 a X L 2) (he : 𝒢.WittSubspaceNs64 X L e)
    (hd : ∀ y i, 𝒢.MatrixLinearNs2330 X L (d y (𝒢.T i))) (h_mem_hyp_2074 : ∀ y, d y ∈ Submodule.span 𝒢.K (Set.range e)) :
    ∃ N : Matrix μ ν 𝒢.K, (∀ y m, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (N y m)) ∧ ∀ y, d y = ∑ m, N y m • e m := by
  have hc := ((h_finrank_le_hyp_46 F 𝒢 a X L hR).2.2 ν e he).2.1
  choose N hN using fun y => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (h_mem_hyp_2074 y)
  refine ⟨Matrix.of N, fun y m => hc (N y) (fun i => ?_) m, fun y => (hN y).symm⟩
  rw [hN y]
  exact hd y i

theorem lin_indep_prop_of_submodule_lem_4 (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred) {𝒢 : Germ F} {a X L : ℕ} {κ μ ι : Type}
    [Fintype κ] [Fintype μ] [Fintype ι] {d : κ → Derivation ℚ 𝒢.K 𝒢.K} {e : μ → Derivation ℚ 𝒢.K 𝒢.K}
    {f : ι → 𝒢.K} (hR : 𝒢.SchemesCurvesNs180 a X L 4) (hμ : card μ ≤ a) (hd : 𝒢.WittSubspaceNs64 X L d) (he : 𝒢.WittSubspaceNs64 X L e)
    (hf : ∀ l, 𝒢.MatrixLinearNs2330 X L (f l)) (h_mem_hyp_2074 : ∀ i, d i ∈ Submodule.span 𝒢.K (Set.range e))
    (hind : LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 e f).row) : LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 d f).row := by
  obtain ⟨h_le_hyp_668, h_step_hyp_42246⟩ := matrix_linear_prop_lem_2530 hR
  obtain ⟨N, h_step_hyp_60624, hN⟩ := matrix_sum_eq_of_submodule_lem h_finrank_le_hyp_46 h_le_hyp_668 he hd.2 h_mem_hyp_2074
  have h_step_hyp_44916 : ∀ m l, e m (f l) ∈ 𝒢.z.A := fun m l =>
    ((h_step_hyp_21180 F 𝒢 a X L).2.2.2.2.2.1 (f l) (e m) h_le_hyp_668 (hf l) (he.2 m)).1
  have h_lin_indep_hyp_154 : LinearIndependent 𝒢.K N.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hm : ∀ m, ∑ y, g y * N y m = 0 := fun m => by
      simpa [Finset.sum_apply, Matrix.row] using congrFun hg m
    apply Fintype.linearIndependent_iff.1 hd.1 g
    calc ∑ y, g y • d y = ∑ y, ∑ m, (g y * N y m) • e m := by
          simp_rw [hN, Finset.smul_sum, smul_smul]
      _ = ∑ m, (∑ y, g y * N y m) • e m := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
      _ = 0 := by simp [hm]
  have hrank : (N.map 𝒢.z.val).rank = card κ := by
    rw [(h_finrank_le_hyp_46 F 𝒢 a X (L + sumDef_256 a 2) h_step_hyp_42246).1 κ μ N hμ h_step_hyp_60624]
    exact h_lin_indep_hyp_154.rank_matrix
  rw [matrix_linear_eq_of_matrix_sum_lem_4 𝒢 d e N f hN (fun y m => (h_step_hyp_60624 y m).1) h_step_hyp_44916]
  exact lin_indep_prop_of_matrix_lem (lin_indep_prop_of_matrix_lem_10 hrank) hind

theorem matrix_linear_prop_lem_2508 (h_step_hyp_21180 : MvpolyPolySumStruct8) (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred) {𝒢 𝒢' : Germ ℚ}
    (ε : 𝒢.ArtinGaloisDefsNs 𝒢') {a X L X₀ L₀ n : ℕ} {ι ι' κ β τ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype β]
    [Fintype τ] (f : ι → 𝒢.K) (F' : ι' → 𝒢'.K) (j : ι → ι') (hF : ∀ l, F' (j l) = ε.j (f l))
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)
    (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K)
    (hlift : ∀ y, (∀ i, v' (.inl i) (ε.j y) = ε.j (v i y)) ∧ (∀ i, v' (.inr i) (ε.j y) = 0) ∧
      ∀ i, u' i (ε.j y) = ε.j (u i y))
    (c : τ → 𝒢'.K) (hT : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c)
    (hc : ∀ i, c i ∈ Set.range F' ∨ c i + 1 ∈ Set.range F') (hR : 𝒢.SchemesCurvesNs180 a X₀ L₀ 2) (hR' : 𝒢'.SchemesCurvesNs180 a X L 4)
    (hτ : card τ ≤ a) (hf : ∀ l, 𝒢.MatrixLinearNs2330 X₀ L₀ (f l)) (hB : 𝒢.CoreArithmeticNs36 X₀ L₀ v u) (hB' : 𝒢'.CoreArithmeticNs36 X L v' u')
    (hcR : ∀ i, 𝒢'.MatrixLinearNs2330 X L (c i)) (hind : LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 (Sum.elim v u) f).row) :
    LinearIndependent ℚ (𝒢'.polynomial_rings_eq_lem_4394 (Sum.elim v' u') F').row := by
  obtain ⟨h_step_hyp_42246, h_step_hyp_32092⟩ := matrix_linear_prop_lem_2530 hR'
  have h_finrank_le_hyp_88 := h_step_hyp_21180 ℚ 𝒢 a X₀ L₀
  have h_eq_hyp_6034 := h_step_hyp_21180 ℚ 𝒢' a X L
  let M : Matrix (Fin n) τ 𝒢'.K := Matrix.of fun i t => v' (.inr i) (c t)
  have h_step_hyp_1040 : ∀ i t, 𝒢'.MatrixLinearNs2330 X (L + sumDef_256 a 2) (M i t) := fun i t =>
    h_eq_hyp_6034.2.2.2.2.2.1 (c t) _ h_step_hyp_42246 (hcR t) (hB'.1.2 (.inl (.inr i)))
  have h_lin_indep_hyp_86 : LinearIndependent 𝒢'.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨d, hd⟩ : ∃ d : Derivation ℚ 𝒢'.K 𝒢'.K, d = ∑ i, g i • v' (.inr i) := ⟨_, rfl⟩
    have hdc : ∀ t, d (c t) = 0 := fun t => by
      have := congrFun hg t
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, M, Matrix.of_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [hd, sum_mem_lem_2000]
      exact this
    have hdj : ∀ y, d (ε.j y) = 0 := fun y => by
      rw [hd, sum_mem_lem_2000]
      simp [(hlift y).2.1]
    have h_step_hyp_60940 : ∀ k, d (𝒢'.T k) = 0 := fun k => by
      by_cases hk : k ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hk
        rw [ε.coord]
        exact hdj _
      · obtain ⟨t, ht⟩ := hT k hk
        rw [← ht]
        exact hdc t
    have core_arithmetic_exists_lem_828 : d = 0 := by
      rw [h_eq_hyp_6034.2.2.1 d]
      simp [h_step_hyp_60940]
    have core_arithmetic_eq_lem_15176 := hB'.1.1.comp (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
    exact Fintype.linearIndependent_iff.1 core_arithmetic_eq_lem_15176 g (by rw [← core_arithmetic_exists_lem_828, hd]; rfl)
  have h_eq_hyp_4226 : (M.map 𝒢'.z.val).rank = card (Fin n) := by
    rw [(h_finrank_le_hyp_46 ℚ 𝒢' a X (L + sumDef_256 a 2) h_step_hyp_32092).1 (Fin n) τ M hτ h_step_hyp_1040]
    exact h_lin_indep_hyp_86.rank_matrix
  have h_eq_hyp_1444 := lin_indep_prop_of_matrix_lem_10 h_eq_hyp_4226
  have hmem : ∀ r l, Sum.elim v u r (f l) ∈ 𝒢.z.A := fun r l =>
    (h_finrank_le_hyp_88.2.2.2.2.2.1 (f l) (Sum.elim v u r) hR (hf l) (hB.1.2 r)).1
  have hvo : ∀ i l, 𝒢'.z.val (v' (.inl i) (F' (j l))) = 𝒢.z.val (v i (f l)) := fun i l => by
    rw [hF, (hlift _).1 i]
    exact (matrix_linear_mem_lem_1822 ε (hmem (.inl i) l)).2
  have huo : ∀ b l, 𝒢'.z.val (u' b (F' (j l))) = 𝒢.z.val (u b (f l)) := fun b l => by
    rw [hF, (hlift _).2.2 b]
    exact (matrix_linear_mem_lem_1822 ε (hmem (.inr b) l)).2
  have hno : ∀ i l, 𝒢'.z.val (v' (.inr i) (F' (j l))) = 0 := fun i l => by
    rw [hF, (hlift _).2.1 i]
    exact matrix_linear_eq_zero_lem_688 _
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hcol : ∀ l', (∑ i, α (.inl (.inl i)) * 𝒢'.z.val (v' (.inl i) (F' l')) +
      ∑ i, α (.inl (.inr i)) * 𝒢'.z.val (v' (.inr i) (F' l'))) +
      ∑ b, α (.inr b) * 𝒢'.z.val (u' b (F' l')) = 0 := fun l' => by
    have := congrFun hα l'
    simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, smul_eq_mul,
      Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this
  have tensorLiouvilleDef_128 := Fintype.linearIndependent_iff.1 hind
    (Sum.elim (fun i => α (.inl (.inl i))) fun b => α (.inr b)) (by
      ext l
      have := hcol (j l)
      simp only [hvo, huo, hno, mul_zero, Finset.sum_const_zero, add_zero] at this
      simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Germ.polynomial_rings_eq_lem_4394, Matrix.of_apply, smul_eq_mul,
        Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using this)
  have h1 : ∀ i, α (.inl (.inl i)) = 0 := fun i => tensorLiouvilleDef_128 (.inl i)
  have h3 : ∀ b, α (.inr b) = 0 := fun b => tensorLiouvilleDef_128 (.inr b)
  have hnew := Fintype.linearIndependent_iff.1 h_eq_hyp_1444 (fun i => α (.inl (.inr i))) (by
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, Matrix.map_apply, M, Matrix.of_apply, smul_eq_mul,
      Pi.zero_apply]
    have h_step_hyp_50286 : ∃ l', ∀ i, v' (.inr i) (F' l') = v' (.inr i) (c t) := by
      rcases hc t with ⟨l', hl'⟩ | ⟨l', hl'⟩
      · exact ⟨l', fun i => by rw [hl']⟩
      · exact ⟨l', fun i => by rw [hl', map_add, Derivation.map_one_eq_zero, add_zero]⟩
    obtain ⟨l', hl'⟩ := h_step_hyp_50286
    have := hcol l'
    simp only [h1, h3, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hl'] at this
    exact this)
  rintro ((i | i) | b)
  · exact h1 i
  · exact hnew i
  · exact h3 b

theorem matrix_linear_prop_of_matrix_lem_12 {𝒢 : Germ ℚ} {ι ι' κ κ' ν μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [Fintype ν] [Fintype μ] (F' : ι' → 𝒢.K) (j : ι → ι') (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ)
    (hS : CombinatoricsGraphNs1036 x V ε θ) (hx : ∀ l, x l = 𝒢.z.val (F' (j l))) (e : ν → Derivation ℚ 𝒢.K 𝒢.K)
    (P : Matrix ν κ ℚ) (hP : (𝒢.polynomial_rings_eq_lem_4394 e F').submatrix id j = P * V) (h_step_hyp_44916 : ∀ m l, e m (F' l) ∈ 𝒢.z.A)
    (t g : κ' → 𝒢.K) (ϑ : ℚ)
    (hω : ∀ m, sumDef_378 t g (e m) ∈ 𝒢.z.A ∧ ϑ * 𝒢.z.val (sumDef_378 t g (e m)) = (P *ᵥ θ) m)
    (b : μ → Derivation ℚ 𝒢.K 𝒢.K) (N : Matrix μ ν 𝒢.K) (hN : ∀ y m, N y m ∈ 𝒢.z.A)
    (hb : ∀ y, b y = ∑ m, N y m • e m) :
    CombinatoricsGraphNs1036 (𝒢.z.val ∘ F') (𝒢.polynomial_rings_eq_lem_4394 b F') ε (fun y => ϑ * 𝒢.z.val (sumDef_378 t g (b y))) := by
  intro w c' hc'
  have hψ : (fun y => ϑ * 𝒢.z.val (sumDef_378 t g (b y))) = N.map 𝒢.z.val *ᵥ (P *ᵥ θ) := by
    ext y
    have artin_galois_eq_lem_5610 : sumDef_378 t g (b y) = ∑ m, N y m * sumDef_378 t g (e m) := by
      simp only [sumDef_378, hb y, sum_mem_lem_2000, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    rw [artin_galois_eq_lem_5610, sum_mem_lem_1776 _ _ _ fun m _ => 𝒢.z.A.mul_mem (hN y m) (hω m).1, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := (hω m).2
    simp only [Matrix.mulVec, dotProduct] at h
    rw [matrix_linear_eq_lem_4102 _ (hN y m) (hω m).1, ← h]
    ring
  rw [hψ, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  apply hS
  have hxj : x = (𝒢.z.val ∘ F') ∘ j := funext hx
  have core_arithmetic_eq_lem_15176 : (c' ᵥ* N.map 𝒢.z.val ᵥ* P) ᵥ* V = (c' ᵥ* 𝒢.polynomial_rings_eq_lem_4394 b F') ∘ j := by
    rw [Matrix.vecMul_vecMul, ← hP, matrix_linear_eq_of_matrix_sum_lem_4 𝒢 b e N F' hb hN h_step_hyp_44916, ← Matrix.vecMul_vecMul]
    rfl
  rw [core_arithmetic_eq_lem_15176, hxj]
  exact matrix_linear_prop_of_prime_lem_24 j hc'

end Arithmetic2.V.SharpForm.MatrixLinearNs798
