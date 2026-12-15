import Proofs.CoreArithmetic.XMono

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (S : ConvexMeasureNs860 p) {κ κ' h_step_hyp_61990 : Type} {r : ℝ}
theorem sum_eq_lem_1508 [Fintype κ] [DecidableEq κ] {M : Matrix κ' κ ℚ_[p]} (h : MatrixLinearNs1586 r M) : MatrixLinearNs1586 r (S.up M) := fun i j => by
  simpa [ConvexMeasureNs860.up] using h i j
theorem matrix_eq_lem_1118 [Fintype κ'] (M : Matrix h_step_hyp_61990 κ' ℚ_[p]) (N : Matrix κ' κ ℚ_[p]) : S.up (M * N) = S.up M * S.up N := Matrix.map_mul
theorem matrix_eq_lem_6 [DecidableEq κ] : S.up (1 : Matrix κ κ ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem matrix_eq_lem_1712 (M N : Matrix κ' κ ℚ_[p]) : S.up (M - N) = S.up M - S.up N := by ext i j; simp [ConvexMeasureNs860.up]
theorem matrix_eq_lem_1210 (g : S.G) (M : Matrix κ' κ ℚ_[p]) : (S.up M).map (S.a g) = S.up M := by ext i j; simp [ConvexMeasureNs860.up]
theorem core_arithmetic_eq_lem_12912 [Fintype κ'] (g : S.G) (M : Matrix h_step_hyp_61990 κ' S.Λ) (N : Matrix κ' κ S.Λ) :
    (M * N).map (S.a g) = M.map (S.a g) * N.map (S.a g) := by ext i j; simp [Matrix.mul_apply]
theorem matrix_eq_lem_2958 (g h : S.G) (M : Matrix κ' κ S.Λ) : (M.map (S.a h)).map (S.a g) = M.map (S.a (g * h)) := by ext i j; simp
theorem core_arithmetic_eq_lem_8380 (M : Matrix κ' κ S.Λ) : M.map (S.a 1) = M := by ext i j; simp
theorem matrix_eq_lem_2066 [DecidableEq κ] (g : S.G) : (1 : Matrix κ κ S.Λ).map (S.a g) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem core_arithmetic_eq_lem_11906 (g : S.G) (M N : Matrix κ' κ S.Λ) : (M - N).map (S.a g) = M.map (S.a g) - N.map (S.a g) := by ext i j; simp
variable {S} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} (T : S.IsMatrixLinearEqPred1230 ζ A)
include T
theorem core_arithmetic_exists_of_matrix_lem_28 (g : S.G) {M : Matrix κ' κ S.Λ} (h : MatrixLinearNs1586 r M) : MatrixLinearNs1586 r (M.map (S.a g)) := map _ (fun x => (T.iso g x).le) h
theorem core_arithmetic_exists_lem_1072 {ι : Type} [Finite ι] (F : ι → Subgroup S.G) (hF : ∀ i, F i ∈ S.𝒪) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i, N' ≤ F i := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ t : Finset ι, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i ∈ t, N' ≤ F i := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨N, hN, le_rfl, by simp⟩
    | insert a t _ ih =>
      obtain ⟨N', h1, h2, h3⟩ := ih
      obtain ⟨N'', h4, h5⟩ := (T.matrix_linear_prop_lem_2132 N' h1).2.2.1 _ (hF a)
      refine ⟨N'', h4, (h5.trans inf_le_left).trans h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h5.trans inf_le_right
      · exact (h5.trans inf_le_left).trans (h3 i hi)
  obtain ⟨N', a, b, c⟩ := this Finset.univ
  exact ⟨N', a, b, fun i => c i (Finset.mem_univ i)⟩
theorem matrix_linear_prop_lem_10 [Finite κ] [Finite κ'] (M : Matrix κ' κ S.Λ) {ε : ℝ} (e : 0 < ε) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ g ∈ N', MatrixLinearNs1586 ε (M.map (S.a g) - M) := by
  have : ∀ i : κ' × κ, ∃ N' ∈ S.𝒪, ∀ g ∈ N', ‖S.a g (M i.1 i.2) - M i.1 i.2‖ ≤ ε := fun i => by
    obtain ⟨y, hy, d⟩ := T.matrix_linear_le_lem_2338.1.exists_dist_lt (M i.1 i.2) e
    obtain ⟨N', h1, h2⟩ := (T.matrix_linear_le_lem_2338.2 y hy).2
    refine ⟨N', h1, fun g hg => ?_⟩
    rw [dist_eq_norm] at d
    have : S.a g (M i.1 i.2) - M i.1 i.2 = S.a g (M i.1 i.2 - y) + -(M i.1 i.2 - y) := by rw [map_sub, h2 g hg]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [T.iso]; exact d.le) (by rw [norm_neg]; exact d.le))
  choose F h1 h2 using this
  obtain ⟨N', a, b, c⟩ := core_arithmetic_exists_lem_1072 T F h1 hN
  exact ⟨N', a, b, fun g hg i j => h2 (i, j) g (c (i, j) hg)⟩
theorem card_le_lem_14 [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} (hc : S.CoreArithmeticNs3552 ρ) {N : Subgroup S.G} (hN : N ∈ S.𝒪)
    (hm : S.PolynomialRingsNs654 N ρ) (h1 : ∀ g ∈ N, MatrixLinearNs1586 1 (ρ g)) (B : Matrix κ κ S.Λ) (hB : MatrixLinearNs1586 1 B) {δ ε : ℝ} (d0 : 0 ≤ δ) (e0 : 0 < ε)
    (h : ∀ g ∈ N ⊓ S.χ.ker, MatrixLinearNs1586 δ (S.up (ρ g) * B.map (S.a g) - B)) :
    ∃ B', MatrixLinearNs1586 (p * δ) (B' - B) ∧ ∀ g ∈ N ⊓ S.χ.ker, MatrixLinearNs1586 (p * ε) (S.up (ρ g) * B'.map (S.a g) - B') := by
  classical
  obtain ⟨cont_eq_lem_28, ha, ha'⟩ := hc ε e0
  obtain ⟨CoreArithmeticNs1070, hb, hb'⟩ := (T.matrix_linear_prop_lem_2132 N hN).2.2.1 cont_eq_lem_28 ha
  obtain ⟨M, hM, hM1, hM2⟩ := matrix_linear_prop_lem_10 T B e0 hb
  have ArtinGaloisNs1654 : M ≤ N := hM1.trans (hb'.trans inf_le_left)
  let act : S.G → Matrix κ κ S.Λ → Matrix κ κ S.Λ := fun g X => S.up (ρ g) * X.map (S.a g)
  have am : ∀ g ∈ N, ∀ g' ∈ N, ∀ X, act (g * g') X = act g (act g' X) := fun g hg g' hg' X => by
    simp only [act, core_arithmetic_eq_lem_12912, matrix_eq_lem_1210, matrix_eq_lem_2958, hm.2 g hg g' hg', matrix_eq_lem_1118, Matrix.mul_assoc]
  have matrix_linear_le_lem_2338 : ∀ g ∈ N, ∀ k ∈ M, MatrixLinearNs1586 ε (act g B - act (g * k) B) := fun g hg k hk => by
    have e : act g B - act (g * k) B = -(S.up (ρ g) * (S.up (ρ k - 1) * B.map (S.a k) + (B.map (S.a k) - B)).map (S.a g)) := by
      rw [am g hg k (ArtinGaloisNs1654 hk), matrix_eq_lem_1712, matrix_eq_lem_6, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, core_arithmetic_eq_lem_11906, Matrix.mul_sub, neg_sub]
    rw [e]
    exact mvpoly_poly_eq_lem_14 (matrix_le_lem_22 e0.le (sum_eq_lem_1508 S (h1 g hg)) (core_arithmetic_exists_of_matrix_lem_28 T g (add (matrix_le_lem_126 e0.le
      (sum_eq_lem_1508 S (ha' k ((hM1.trans (hb'.trans inf_le_right)) hk))) (core_arithmetic_exists_of_matrix_lem_28 T k hB)) (hM2 k hk))))
  obtain ⟨n₀, x₀, y₀, α, hα, -, tr⟩ := T.bas M hM
  obtain ⟨-, fα, nα⟩ := hα α (Or.inl rfl)
  have := (T.matrix_linear_prop_lem_2132 N hN).1
  have zmod_le_lem_104 := (T.matrix_linear_prop_lem_2132 M hM).1
  have := (T.matrix_linear_prop_lem_2132 M hM).2.1
  have := Fintype.ofFinite (S.χ.ker ⧸ M.subgroupOf S.χ.ker)
  rw [finsum_eq_sum_of_fintype] at tr
  have IsMvpolyPolyCoeffEventuallyPred : ∀ x : S.G ⧸ N, ∃ s : S.G, (∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x) → s ∈ S.χ.ker ∧ (s : S.G ⧸ N) = x := fun x => by
    by_cases e : ∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x
    · obtain ⟨s, hs⟩ := e; exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun e' => (e e').elim⟩
  choose rep hr using IsMvpolyPolyCoeffEventuallyPred
  let n : S.G → S.G := fun h => h * (rep h)⁻¹
  have hn : ∀ h ∈ S.χ.ker, n h ∈ N ⊓ S.χ.ker := fun h hh => by
    obtain ⟨a, b⟩ := hr h ⟨h, hh, rfl⟩
    refine ⟨?_, S.χ.ker.mul_mem hh (S.χ.ker.inv_mem a)⟩
    refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
    simp [n, b]
  have w : ∀ g, ‖S.a g α‖ ≤ p := fun g => by rw [T.iso]; exact nα
  let F : (S.χ.ker ⧸ M.subgroupOf S.χ.ker) → Matrix κ κ S.Λ := fun c => S.a c.out.1 α • act (n c.out.1) B
  refine ⟨∑ c, F c, ?_, fun g hg => ?_⟩
  · have : ∑ c, F c - B = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker, S.a c.out.1 α • (act (n c.out.1) B - B) := by
      simp only [F, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, tr, one_smul]
    rw [this]
    exact core_arithmetic_prop_lem_8 _ _ (by positivity) fun c _ => smul (w _) (h _ (hn _ c.out.2))
  · have e1 : S.up (ρ g) * (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
        S.a (g * c.out.1) α • act (g * n c.out.1) B := by
      have : (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
          S.a (g * c.out.1) α • (act (n c.out.1) B).map (S.a g) := by
        ext i j; simp [F, Matrix.sum_apply]
      rw [this, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, am g hg.1 _ (hn _ c.out.2).1]
    rw [e1, ← Equiv.sum_comp (MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker)) F, ← Finset.sum_sub_distrib]
    refine core_arithmetic_prop_lem_8 _ _ (by positivity) fun c _ => ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf S.χ.ker) ((⟨g, hg.2⟩ : S.χ.ker) * c.out)
    have h_le_hyp_2014 : k.1.1 ∈ M := k.2
    have e2 : ((MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c).out : S.G) = g * c.out.1 * k.1.1 := by
      have : MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c = QuotientGroup.mk ((⟨g, hg.2⟩ : S.χ.ker) * c.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [this, hk]; rfl
    have matrix_linear_eq_lem_9940 : ((g * c.out.1 * k.1.1 : S.G) : S.G ⧸ N) = (c.out.1 : S.G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 hg.1,
        (QuotientGroup.eq_one_iff k.1.1).2 (ArtinGaloisNs1654 h_le_hyp_2014), one_mul, mul_one]
    have matrix_linear_eq_lem_662 : n (g * c.out.1 * k.1.1) = g * n c.out.1 * (rep (c.out.1 : S.G) * k.1.1 * (rep (c.out.1 : S.G))⁻¹) := by
      simp only [n, matrix_linear_eq_lem_9940]; group
    have matrix_linear_eq_lem_8308 : S.a (g * c.out.1 * k.1.1) α = S.a (g * c.out.1) α := by
      rw [map_mul S.a (g * c.out.1), AlgEquiv.mul_apply, fα _ ⟨h_le_hyp_2014, k.1.2⟩]
    simp only [F]
    rw [e2, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, ← smul_sub]
    exact smul (w _) (matrix_linear_le_lem_2338 _ (N.mul_mem hg.1 (hn _ c.out.2).1) _ (zmod_le_lem_104.conj_mem _ h_le_hyp_2014 _))
omit T in
theorem log_height_finrank_eq_lem : AbelianHeightsNs24 := by
  intro p _ S ζ A _ T κ _ _ ρ hc N hN r hm abelianHeightsDef_526 IsMvpolyPolyCoeffEventuallyPred hr
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r1 : r ≤ 1 := by nlinarith
  have b : ∀ g ∈ N ⊓ S.χ.ker, MatrixLinearNs1586 r (S.up (ρ g) * (1 : Matrix κ κ S.Λ).map (S.a g) - 1) := fun g hg => by
    rw [matrix_eq_lem_2066, Matrix.mul_one, ← matrix_eq_lem_6 S, ← matrix_eq_lem_1712]; exact sum_eq_lem_1508 S (hr g hg.1)
  rcases abelianHeightsDef_526.eq_or_lt with rfl | submodule_mem_lem_106
  · exact ⟨1, by simpa using mvpoly_poly_eq_lem_20 le_rfl, fun g hg => sub_eq_zero.1 (det_deriv_eq_zero_lem fun ε e => mono (b g hg) e.le)⟩
  let P : ℕ → Matrix κ κ S.Λ → Prop := fun n B => MatrixLinearNs1586 (r * p) (B - 1) ∧
    ∀ g ∈ N ⊓ S.χ.ker, MatrixLinearNs1586 (r * (1 / 2) ^ n) (S.up (ρ g) * B.map (S.a g) - B)
  have st : ∀ n B, P n B → ∃ B', P (n + 1) B' ∧ MatrixLinearNs1586 (p * r * (1 / 2) ^ n) (B' - B) := fun n B h => by
    obtain ⟨B', a, c⟩ := card_le_lem_14 T hc hN hm (fun g hg => sum_ne_zero_of_abs_lem r1 (hr g hg)) B (sum_ne_zero_of_abs_lem IsMvpolyPolyCoeffEventuallyPred.le h.1) (ε := r * (1 / 2) ^ (n + 1) / p)
      (by positivity) (by positivity) h.2
    refine ⟨B', ⟨?_, fun g hg => mono (c g hg) (le_of_eq (by field_simp))⟩, by rwa [mul_assoc]⟩
    have := add (mono a (s := r * p) (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right abelianHeightsDef_526 (pow_le_one₀ (by norm_num) (by norm_num)))
        (by positivity))) h.1
    rwa [sub_add_sub_cancel] at this
  choose! f hf hf' using st
  let B : ℕ → Matrix κ κ S.Λ := fun n => Nat.rec 1 f n
  have hB : ∀ n, P n (B n) := fun n => by
    induction n with
    | zero => exact ⟨by simpa [B] using mvpoly_poly_eq_lem_20 (by positivity), fun g hg => by simpa [B] using b g hg⟩
    | succ n ih => exact hf n _ ih
  obtain ⟨L, t⟩ := convexMeasureDef_2 B (by norm_num : (1 / 2 : ℝ) < 1) fun n => hf' n _ (hB n)
  refine ⟨L, core_arithmetic_prop_of_matrix_tendsto_lem (t.sub_const 1) tendsto_const_nhds (.of_forall fun n => (hB n).1), fun g hg => sub_eq_zero.1 ?_⟩
  have t' := ((matrix_le_lem_44 (S.a g : S.Λ →+* S.Λ) (T.iso g) t).const_mul (S.up (ρ g))).sub t
  exact det_deriv_eq_zero_lem fun ε e => mono (core_arithmetic_prop_of_matrix_tendsto_lem t' (polynomial_rings_eq_lem_2166 (by norm_num) (by norm_num)) (.of_forall fun n => (hB n).2 g hg)) e.le
end PureShimura.MatrixLinearNs1454.X
