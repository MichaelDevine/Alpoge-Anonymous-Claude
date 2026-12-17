module

public import Proofs.Measure.MeasureFilterDist10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}

theorem aux_eq_lem_11186 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem aux_eq_lem_14272 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : aux_sym_4518 {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [aux_sym_4518, e, aux_sym_7494 (u b)]

theorem finset_eq_lem_94 (u : Fin 2 → X) : aux_sym_4518 Finset.univ u = u 0 ⊞₂ u 1 :=
  aux_eq_lem_14272 (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem eq_zero_of_finset_lem_6 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : aux_sym_4518 s u = 0 :=
  AuxNs5943.aux_sym_4518 (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem aux_eq_lem_3505 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    aux_sym_4518 s u = u a := by
  classical
  have flat : AuxNs938 (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (aux_sym_2792 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [aux_sym_2792, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, eq_of_finset_lem_289 flat (Finset.notMem_erase a s),
    eq_zero_of_finset_lem_6 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), aux_sym_4274]
  intro i hi
  rcases eq_or_ne i a with rfl | aux_sym_8036
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) aux_sym_8036]; exact flat.zero

theorem AuxNs938.aux_sym_6586 {𝒦 : Set X} (h : AuxNs938 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.aux_lem_58 ha hb (h.box _ hc _ hd), ← h.aux_lem_58 hb hc hd, aux_sym_7494 b c, h.aux_lem_58 hc hb hd,
    ← h.aux_lem_58 ha hc (h.box _ hb _ hd)]

theorem aux_sym_8544 {𝒦 : Set X} (h : AuxNs938 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (aux_sym_6589 : ∀ i ∈ s, v i ∈ 𝒦) : aux_sym_4518 s u ⊞₂ aux_sym_4518 s v = aux_sym_4518 s fun i => u i ⊞₂ v i := by
  classical
  have cone : AuxNs5943 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4518]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => aux_sym_6589 i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 h ha hu, eq_of_finset_lem_289 h ha aux_sym_6589, eq_of_finset_lem_289 h ha fun i hi => h.box _ (hu i hi) _ (aux_sym_6589 i hi),
      ← ih hu' hv', AuxNs938.aux_sym_6586 h (hu a (by simp)) (cone.aux_sym_4518 hu') (aux_sym_6589 a (by simp)) (cone.aux_sym_4518 hv')]

theorem aux_eq_lem_5545 (ξ x : X) : aux_sym_6129 ξ (x ⊞₂ ξ) = aux_sym_6129 ξ x + aux_sym_2804 ξ ^ 2 := by
  have h₁ := dist_eq_lem_127 x ξ
  have h₂ := dist_eq_lem_127 ξ x
  rw [aux_sym_7494 ξ x] at h₂
  rw [aux_sym_6129, h₂, aux_eq_lem_15214, aux_sym_876 x]
  ring

theorem aux_eq_zero_lem_984 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : aux_sym_6129 x n = 0 ∧ aux_sym_6129 x n' = 0) (hy : aux_sym_6129 y n = 0 ∧ aux_sym_6129 y n' = 0) :
    aux_sym_6129 (x ⊞₂ y) n = 0 ∧ aux_sym_6129 (x ⊞₂ y) n' = 0 := by
  have h₁ := aux_lem_27896 n x y
  have h₂ := aux_lem_27896 n' x y
  have h₃ := aux_le_lem_7342 h (x ⊞₂ y)
  simp only [aux_sym_876 n, aux_sym_876 n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem aux_le_lem_1222 (u : ℕ → X) (N : ℕ) : (N + 1) * aux_sym_2804 (aux_sym_2528 u N) ≤ aux_sym_2804 (aux_sym_5842 u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (sum_le_of_finset_lem_20 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, aux_sym_6129 (u i) (aux_sym_2528 u N) = aux_sym_2804 (aux_sym_2528 u N) ^ 2 at h₁
  simp only [aux_sym_876 _ (aux_sym_2528 u N)] at h₁
  have h₂ := (finset_sum_le_lem_19 (aux_sym_2528 u N) u (N + 1)).trans (le_abs_self _ |>.trans (aux_le_lem_2748 _ _))
  rcases (aux_sym_6881 (aux_sym_2528 u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact aux_sym_6881 _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), aux_sym_6129 (aux_sym_2528 u N) (u i) = (N + 1) * aux_sym_2804 (aux_sym_2528 u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem dist_le_lem_291 {ξ : X} {P N : ℕ → X} (aux_sym_2786 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, aux_sym_6129 ξ (N i) = 0 ∧ aux_sym_6129 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → aux_sym_6129 (N i') (N i) = 0 ∧ aux_sym_6129 (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, aux_sym_2804 (N i) ^ 2 = C)
    (n : ℕ) : aux_sym_2804 (aux_sym_2528 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (n + 1) ∧
      dist (aux_sym_2528 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, aux_sym_6129 x (N i) = 0 ∧ aux_sym_6129 x (P i) = 0 → aux_sym_10020.aux_sym_5591 (N i) (P i) x := fun hx => by
    rw [aux_sym_10020.aux_sym_5591, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, aux_sym_6129 (aux_sym_5842 (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      aux_sym_6129 (aux_sym_5842 (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ aux_sym_6129 ξ (aux_sym_5842 (fun i => ξ ⊞₂ N i) m) = m * aux_sym_2804 ξ ^ 2 ∧
      aux_sym_2804 (aux_sym_5842 (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * aux_sym_2804 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [aux_sym_5842]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := aux_eq_zero_lem_984 (aux_sym_2786 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => aux_eq_zero_lem_984 (aux_sym_2786 i) (i₁ i (by omega)) (aux_eq_zero_lem_984 (aux_sym_2786 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [aux_sym_5842, ← aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_sym_2786 m) (par (i₁ m le_rfl)) (par (hξ m)),
        aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_sym_2786 m) (par p₁) (par (hξ m)), aux_eq_lem_5545, aux_eq_lem_15214, aux_eq_lem_15214, p₁.1, (hξ m).1,
        aux_sym_876 _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : aux_sym_2804 (aux_sym_2528 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (aux_sym_6881 _)) (aux_le_lem_1222 (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (dist_finset_le_lem_4 (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [aux_sym_876 _ ξ, aux_sym_7494 ξ, aux_eq_lem_5545, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [aux_sym_7494 _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_lem, aux_sym_876]; linarith⟩

theorem aux_eq_lem_10742 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : aux_sym_2528 u N = aux_sym_2528 v N := by
  refine dist_le_zero.1 (((dist_finset_le_lem_4 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : aux_sym_3844.{0} K}

theorem aux_lem_2137 {a a' x : M.F} (h : aux_sym_6440.aux_sym_9799 a a') (hx : aux_sym_6440.AuxNs5301 a a' x) : aux_sym_10020.aux_sym_5591 a a' x :=
  (h.aux_sym_6701 x).1 hx
theorem aux_lem_10851 {a a' : M.F} (h : aux_sym_6440.aux_sym_9799 a a') : aux_sym_6440.aux_sym_9799 a' a := (aux_sym_7494 a' a).trans h
theorem aux_lem_18574 {a a' : M.F} (h : aux_sym_6440.aux_sym_9799 a a') : AuxNs5943 {x | aux_sym_6440.AuxNs5301 a a' x} where
  zero := (h.aux_sym_6701 _).2 (aux_lem_28813 a a')
  smul c _ hx := (h.aux_sym_6701 _).2 ((aux_lem_2137 h hx).smul c)
  box _ hx _ hy := (h.aux_sym_6701 _).2 (aux_sym_10020.aux_sym_5591.box h (aux_lem_2137 h hx) (aux_lem_2137 h hy))

theorem aux_lem_9468 (Ξ x : M.F) : aux_sym_7087 Ξ x x := aux_sym_10229 (t := 0) rfl
theorem aux_lem_26128 {Ξ x y : M.F} (h : aux_sym_7087 Ξ x y) : aux_sym_7087 Ξ y x := (aux_eq_lem_4090 Ξ y x).trans h
theorem aux_lem_17280 {Ξ x y z : M.F} (h : aux_sym_7087 Ξ x y) (h' : aux_sym_7087 Ξ y z) : aux_sym_7087 Ξ x z :=
  le_antisymm ((aux_le_lem_4739 Ξ x y z).trans_eq (by rw [h, h', add_zero])) (aux_le_lem_8617 Ξ x z)
theorem aux_lem_9340 {Ξ x y : M.F} (h : aux_sym_7087 Ξ x y) (c : ℝ≥0) : aux_sym_7087 Ξ (c • x) (c • y) := by
  rw [aux_sym_7087, eq_of_nnreal_lem_303, h, mul_zero]
theorem le_of_dist_nnreal_lem {Ξ x y : M.F} {h_step_14826 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_step_14826) (y' ⊞₂ t • h_step_14826)) :
    distNnrealIInfDef Ξ x y ≤ distNnrealIInfDef h_step_14826 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem iff_of_finset_lem_6 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_7508 y ↔ AuxNs6681 I y := by
  rw [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51, inv_one, one_smul]
theorem iff_of_finset_lem_50 {I : Finset aux_sym_247} {y : W.M.F} : (aux_sym_788.aux_decl_51 I).aux_sym_10349 W y ↔ AuxNs1285 W I y := by
  rw [aux_sym_788.aux_sym_10349, aux_sym_788.aux_decl_51, inv_one, one_smul]
theorem eq_of_finset_lem_426 (I : Finset aux_sym_247) : (aux_sym_788.aux_decl_51 I).aux_sym_191 W = finsetDef_215 W I := one_smul _ _
theorem of_finset_lem_311 (g : auxDef_4947) {I J : Finset aux_sym_247} (h : Disjoint I J) :
    (aux_sym_788.mk g (I ∪ J)).AuxStruct11 ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_eq_lem_11363 {X : Type} [MulAction auxDef_4947 X] {B : aux_sym_788} {y : X} (hy : B.aux_sym_7508 y) {γ : auxDef_4947}
    (h₁ : ∀ ω, B.aux_sym_353 (γ.1 ω) ω) (h₂ : ∀ a b, B.aux_sym_5928 a b → B.aux_sym_5928 (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, aux_sym_5952⟩ := (B.g⁻¹ * γ * B.g).2
  have aux_sym_9758 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (aux_sym_5952.1 ω) ⟨n.1, fun aux_sym_5952 => n.2 (Finset.mem_sdiff.2 ⟨aux_sym_5952, hn⟩)⟩
    · obtain ⟨h_step_15334, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : aux_sym_1797 := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (aux_sym_5952.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, h_step_15334⟩
      exact e₁.trans e₂
  have := hy _ _ aux_sym_9758 Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem aux_lem_2025 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_7508 y) : aux_sym_10020.aux_sym_5591 (B.top W) (B.aux_sym_191 W) y :=
  aux_lem_2137 B.aux_sym_2786 (aux_sym_788.aux_lem_21342 h)
omit [W.IsDense] in
theorem aux_eq_zero_lem_9 (B : aux_sym_788) : B.aux_sym_191 W ⊞₂ B.top W = 0 := aux_lem_10851 B.aux_sym_2786

theorem aux_eq_lem_7479 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  simpa using (dist_eq_lem_155 h hN (x' := 0) (fun p _ => (aux_eq_zero_lem_1076 p).le) (by simpa using hN) hx
    (aux_lem_5172 Z).1.zero hy hu).2.1

theorem eq_of_finset_lem_269 {I J : Finset aux_sym_247} (hd : Disjoint J I) {Ξ h_step_45176 x y : W.M.F} (hN : AuxNs3846 h_step_45176) (h₂ : AuxNs6681 J h_step_45176)
    (h_step_53136 : AuxNs6681 I Ξ) (hx : AuxNs6681 I x) (hy : AuxNs6681 I y) : distNnrealIInfDef (Ξ ⊞₂ h_step_45176) x y = distNnrealIInfDef Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (aux_sym_788.aux_decl_51 J).aux_sym_7508 (t • h_step_45176) := iff_of_finset_lem_6.2 ((of_finset_lem_31 J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, AuxNs6681 I z → (aux_sym_788.aux_decl_51 J).aux_sym_10349 W z := fun hz => iff_of_finset_lem_50.2 (hz.aux_sym_90 hd)
  have h_step_13106 := (of_finset_lem_31 I).1.smul t _ h_step_53136
  have e : ∀ {z : W.M.F}, AuxNs6681 I z → z ⊞₂ t • (Ξ ⊞₂ h_step_45176) = t • h_step_45176 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [aux_sym_7494 z (t • Ξ), (dist_eq_lem_138 (hN.smul t) on (off h_step_13106) (off hz)).2, aux_sym_7451, aux_sym_7494 (t • Ξ), aux_sym_7494 z]
  rw [e hx, e hy]
  exact (dist_eq_lem_138 (hN.smul t) on (off ((of_finset_lem_31 I).1.box _ hx _ h_step_13106))
    (off ((of_finset_lem_31 I).1.box _ hy _ h_step_13106))).1
end Model

end aux_sym_4249.aux_sym_1256.AuxNs2796
