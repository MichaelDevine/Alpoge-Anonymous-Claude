import Proofs.Matrix.MatrixRingHomTendsto

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (S : AuxNs2746 p) {κ κ' h_step_54886 : Type} {r : ℝ}
theorem aux_lem_19000 [Fintype κ] [DecidableEq κ] {M : Matrix κ' κ ℚ_[p]} (h : AuxStruct196 r M) : AuxStruct196 r (S.up M) := fun i j => by
  simpa [AuxNs2746.up] using h i j
theorem aux_sym_4102 [Fintype κ'] (M : Matrix h_step_54886 κ' ℚ_[p]) (N : Matrix κ' κ ℚ_[p]) : S.up (M * N) = S.up M * S.up N := Matrix.map_mul
theorem aux_eq_lem_56 [DecidableEq κ] : S.up (1 : Matrix κ κ ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem aux_sym_6309 (M N : Matrix κ' κ ℚ_[p]) : S.up (M - N) = S.up M - S.up N := by ext i j; simp [AuxNs2746.up]
theorem aux_eq_lem_6579 (g : S.G) (M : Matrix κ' κ ℚ_[p]) : (S.up M).map (S.a g) = S.up M := by ext i j; simp [AuxNs2746.up]
theorem aux_lem_16729 [Fintype κ'] (g : S.G) (M : Matrix h_step_54886 κ' S.Λ) (N : Matrix κ' κ S.Λ) :
    (M * N).map (S.a g) = M.map (S.a g) * N.map (S.a g) := by ext i j; simp [Matrix.mul_apply]
theorem eq_of_matrix_lem_932 (g h : S.G) (M : Matrix κ' κ S.Λ) : (M.map (S.a h)).map (S.a g) = M.map (S.a (g * h)) := by ext i j; simp
theorem aux_lem_10833 (M : Matrix κ' κ S.Λ) : M.map (S.a 1) = M := by ext i j; simp
theorem matrix_eq_lem_238 [DecidableEq κ] (g : S.G) : (1 : Matrix κ κ S.Λ).map (S.a g) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem aux_lem_15436 (g : S.G) (M N : Matrix κ' κ S.Λ) : (M - N).map (S.a g) = M.map (S.a g) - N.map (S.a g) := by ext i j; simp
variable {S} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} (T : S.aux_sym_6951 ζ A)
include T
theorem of_matrix_lem_331 (g : S.G) {M : Matrix κ' κ S.Λ} (h : AuxStruct196 r M) : AuxStruct196 r (M.map (S.a g)) := map _ (fun x => (T.iso g x).le) h
theorem le_of_subgroup_lem_7 {ι : Type} [Finite ι] (F : ι → Subgroup S.G) (hF : ∀ i, F i ∈ S.𝒪) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i, N' ≤ F i := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ t : Finset ι, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ i ∈ t, N' ≤ F i := fun t => by
    induction t using Finset.induction_on with
    | empty => exact ⟨N, hN, le_rfl, by simp⟩
    | insert a t _ ih =>
      obtain ⟨N', h1, h2, h3⟩ := ih
      obtain ⟨N'', h4, h5⟩ := (T.aux_sym_9307 N' h1).2.2.1 _ (hF a)
      refine ⟨N'', h4, (h5.trans inf_le_left).trans h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h5.trans inf_le_right
      · exact (h5.trans inf_le_left).trans (h3 i hi)
  obtain ⟨N', a, b, c⟩ := this Finset.univ
  exact ⟨N', a, b, fun i => c i (Finset.mem_univ i)⟩
theorem aux_lem_163 [Finite κ] [Finite κ'] (M : Matrix κ' κ S.Λ) {ε : ℝ} (e : 0 < ε) {N : Subgroup S.G} (hN : N ∈ S.𝒪) :
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ g ∈ N', AuxStruct196 ε (M.map (S.a g) - M) := by
  have : ∀ i : κ' × κ, ∃ N' ∈ S.𝒪, ∀ g ∈ N', ‖S.a g (M i.1 i.2) - M i.1 i.2‖ ≤ ε := fun i => by
    obtain ⟨y, hy, d⟩ := T.aux_sym_10448.1.exists_dist_lt (M i.1 i.2) e
    obtain ⟨N', h1, h2⟩ := (T.aux_sym_10448.2 y hy).2
    refine ⟨N', h1, fun g hg => ?_⟩
    rw [dist_eq_norm] at d
    have : S.a g (M i.1 i.2) - M i.1 i.2 = S.a g (M i.1 i.2 - y) + -(M i.1 i.2 - y) := by rw [map_sub, h2 g hg]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [T.iso]; exact d.le) (by rw [norm_neg]; exact d.le))
  choose F h1 h2 using this
  obtain ⟨N', a, b, c⟩ := le_of_subgroup_lem_7 T F h1 hN
  exact ⟨N', a, b, fun g hg i j => h2 (i, j) g (c (i, j) hg)⟩
theorem aux_decl_264 [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} (hc : S.aux_sym_9729 ρ) {N : Subgroup S.G} (hN : N ∈ S.𝒪)
    (hm : S.aux_sym_2916 N ρ) (h1 : ∀ g ∈ N, AuxStruct196 1 (ρ g)) (B : Matrix κ κ S.Λ) (hB : AuxStruct196 1 B) {δ ε : ℝ} (d0 : 0 ≤ δ) (e0 : 0 < ε)
    (h : ∀ g ∈ N ⊓ S.χ.ker, AuxStruct196 δ (S.up (ρ g) * B.map (S.a g) - B)) :
    ∃ B', AuxStruct196 (p * δ) (B' - B) ∧ ∀ g ∈ N ⊓ S.χ.ker, AuxStruct196 (p * ε) (S.up (ρ g) * B'.map (S.a g) - B') := by
  classical
  obtain ⟨aux_sym_696, ha, ha'⟩ := hc ε e0
  obtain ⟨aux_sym_2733, hb, hb'⟩ := (T.aux_sym_9307 N hN).2.2.1 aux_sym_696 ha
  obtain ⟨M, hM, hM1, hM2⟩ := aux_lem_163 T B e0 hb
  have aux_sym_5746 : M ≤ N := hM1.trans (hb'.trans inf_le_left)
  let act : S.G → Matrix κ κ S.Λ → Matrix κ κ S.Λ := fun g X => S.up (ρ g) * X.map (S.a g)
  have am : ∀ g ∈ N, ∀ g' ∈ N, ∀ X, act (g * g') X = act g (act g' X) := fun g hg g' hg' X => by
    simp only [act, aux_lem_16729, aux_eq_lem_6579, eq_of_matrix_lem_932, hm.2 g hg g' hg', aux_sym_4102, Matrix.mul_assoc]
  have aux_sym_10448 : ∀ g ∈ N, ∀ k ∈ M, AuxStruct196 ε (act g B - act (g * k) B) := fun g hg k hk => by
    have e : act g B - act (g * k) B = -(S.up (ρ g) * (S.up (ρ k - 1) * B.map (S.a k) + (B.map (S.a k) - B)).map (S.a g)) := by
      rw [am g hg k (aux_sym_5746 hk), aux_sym_6309, aux_eq_lem_56, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, aux_lem_15436, Matrix.mul_sub, neg_sub]
    rw [e]
    exact aux_sym_191 (of_matrix_lem_33 e0.le (aux_lem_19000 S (h1 g hg)) (of_matrix_lem_331 T g (add (of_matrix_lem_181 e0.le
      (aux_lem_19000 S (ha' k ((hM1.trans (hb'.trans inf_le_right)) hk))) (of_matrix_lem_331 T k hB)) (hM2 k hk))))
  obtain ⟨n₀, x₀, y₀, α, hα, -, tr⟩ := T.bas M hM
  obtain ⟨-, fα, nα⟩ := hα α (Or.inl rfl)
  have := (T.aux_sym_9307 N hN).1
  have aux_sym_9297 := (T.aux_sym_9307 M hM).1
  have := (T.aux_sym_9307 M hM).2.1
  have := Fintype.ofFinite (S.χ.ker ⧸ M.subgroupOf S.χ.ker)
  rw [finsum_eq_sum_of_fintype] at tr
  have aux_sym_5381 : ∀ x : S.G ⧸ N, ∃ s : S.G, (∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x) → s ∈ S.χ.ker ∧ (s : S.G ⧸ N) = x := fun x => by
    by_cases e : ∃ h ∈ S.χ.ker, (h : S.G ⧸ N) = x
    · obtain ⟨s, hs⟩ := e; exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun e' => (e e').elim⟩
  choose rep hr using aux_sym_5381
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
    exact aux_sym_39 _ _ (by positivity) fun c _ => smul (w _) (h _ (hn _ c.out.2))
  · have e1 : S.up (ρ g) * (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
        S.a (g * c.out.1) α • act (g * n c.out.1) B := by
      have : (∑ c, F c).map (S.a g) = ∑ c : S.χ.ker ⧸ M.subgroupOf S.χ.ker,
          S.a (g * c.out.1) α • (act (n c.out.1) B).map (S.a g) := by
        ext i j; simp [F, Matrix.sum_apply]
      rw [this, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, am g hg.1 _ (hn _ c.out.2).1]
    rw [e1, ← Equiv.sum_comp (MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker)) F, ← Finset.sum_sub_distrib]
    refine aux_sym_39 _ _ (by positivity) fun c _ => ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf S.χ.ker) ((⟨g, hg.2⟩ : S.χ.ker) * c.out)
    have h_step_7435 : k.1.1 ∈ M := k.2
    have e2 : ((MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c).out : S.G) = g * c.out.1 * k.1.1 := by
      have : MulAction.toPerm (⟨g, hg.2⟩ : S.χ.ker) c = QuotientGroup.mk ((⟨g, hg.2⟩ : S.χ.ker) * c.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' c]
        rfl
      rw [this, hk]; rfl
    have aux_sym_7858 : ((g * c.out.1 * k.1.1 : S.G) : S.G ⧸ N) = (c.out.1 : S.G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 hg.1,
        (QuotientGroup.eq_one_iff k.1.1).2 (aux_sym_5746 h_step_7435), one_mul, mul_one]
    have aux_sym_755 : n (g * c.out.1 * k.1.1) = g * n c.out.1 * (rep (c.out.1 : S.G) * k.1.1 * (rep (c.out.1 : S.G))⁻¹) := by
      simp only [n, aux_sym_7858]; group
    have aux_sym_6595 : S.a (g * c.out.1 * k.1.1) α = S.a (g * c.out.1) α := by
      rw [map_mul S.a (g * c.out.1), AlgEquiv.mul_apply, fα _ ⟨h_step_7435, k.1.2⟩]
    simp only [F]
    rw [e2, aux_sym_755, aux_sym_6595, ← smul_sub]
    exact smul (w _) (aux_sym_10448 _ (N.mul_mem hg.1 (hn _ c.out.2).1) _ (aux_sym_9297.conj_mem _ h_step_7435 _))
omit T in
theorem aux_decl_69 : AuxNs474 := by
  intro p _ S ζ A _ T κ _ _ ρ hc N hN r hm aux_sym_6612 aux_sym_5381 hr
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r1 : r ≤ 1 := by nlinarith
  have b : ∀ g ∈ N ⊓ S.χ.ker, AuxStruct196 r (S.up (ρ g) * (1 : Matrix κ κ S.Λ).map (S.a g) - 1) := fun g hg => by
    rw [matrix_eq_lem_238, Matrix.mul_one, ← aux_eq_lem_56 S, ← aux_sym_6309]; exact aux_lem_19000 S (hr g hg.1)
  rcases aux_sym_6612.eq_or_lt with rfl | aux_sym_2837
  · exact ⟨1, by simpa using aux_sym_256 le_rfl, fun g hg => sub_eq_zero.1 (aux_sym_11028 fun ε e => mono (b g hg) e.le)⟩
  let P : ℕ → Matrix κ κ S.Λ → Prop := fun n B => AuxStruct196 (r * p) (B - 1) ∧
    ∀ g ∈ N ⊓ S.χ.ker, AuxStruct196 (r * (1 / 2) ^ n) (S.up (ρ g) * B.map (S.a g) - B)
  have st : ∀ n B, P n B → ∃ B', P (n + 1) B' ∧ AuxStruct196 (p * r * (1 / 2) ^ n) (B' - B) := fun n B h => by
    obtain ⟨B', a, c⟩ := aux_decl_264 T hc hN hm (fun g hg => aux_sym_3679 r1 (hr g hg)) B (aux_sym_3679 aux_sym_5381.le h.1) (ε := r * (1 / 2) ^ (n + 1) / p)
      (by positivity) (by positivity) h.2
    refine ⟨B', ⟨?_, fun g hg => mono (c g hg) (le_of_eq (by field_simp))⟩, by rwa [mul_assoc]⟩
    have := add (mono a (s := r * p) (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right aux_sym_6612 (pow_le_one₀ (by norm_num) (by norm_num)))
        (by positivity))) h.1
    rwa [sub_add_sub_cancel] at this
  choose! f hf hf' using st
  let B : ℕ → Matrix κ κ S.Λ := fun n => Nat.rec 1 f n
  have hB : ∀ n, P n (B n) := fun n => by
    induction n with
    | zero => exact ⟨by simpa [B] using aux_sym_256 (by positivity), fun g hg => by simpa [B] using b g hg⟩
    | succ n ih => exact hf n _ ih
  obtain ⟨L, t⟩ := aux_decl_25 B (by norm_num : (1 / 2 : ℝ) < 1) fun n => hf' n _ (hB n)
  refine ⟨L, of_matrix_tendsto_lem (t.sub_const 1) tendsto_const_nhds (.of_forall fun n => (hB n).1), fun g hg => sub_eq_zero.1 ?_⟩
  have t' := ((of_ring_hom_lem_41 (S.a g : S.Λ →+* S.Λ) (T.iso g) t).const_mul (S.up (ρ g))).sub t
  exact aux_sym_11028 fun ε e => mono (of_matrix_tendsto_lem t' (aux_sym_3431 (by norm_num) (by norm_num)) (.of_forall fun n => (hB n).2 g hg)) e.le
end aux_sym_6671.AuxNs3605.X
