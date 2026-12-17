import Proofs.Padic.PadicMatrixDet7
import Proofs.Matrix.MatrixSubmoduleLinearMap64
import Proofs.Matrix.MatrixSubmoduleSubring

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 aux_sym_6671.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : aux_sym_5046 n ℚ_[l]}
theorem aux_lem_32784 : aux_sym_4879 1 (1 : aux_sym_5046 n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem aux_sym_4879.add {r : ℝ} {A B : aux_sym_5046 n ℚ_[l]} (h : aux_sym_4879 r A) (h' : aux_sym_4879 r B) : aux_sym_4879 r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem aux_sym_4879.int {r : ℝ} (h : aux_sym_4879 r (γ - 1)) (r1 : r ≤ 1) : aux_sym_4879 1 γ := sub_add_cancel γ 1 ▸ aux_sym_4879.add (fun i j => (h i j).trans r1) aux_lem_32784
theorem aux_sym_4879.aux_lem_22125 {r : ℝ} (h : aux_sym_4879 r (γ - 1)) (aux_sym_6612 : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : aux_sym_4879 r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using aux_sym_6612
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le aux_sym_6612).add h
theorem aux_sym_3431 {r : ℝ} (h : aux_sym_4879 r (γ - 1)) (aux_sym_6612 : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : aux_sym_4879 (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    aux_sym_4879 (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg aux_sym_6612 aux_sym_6612, fun i j => by simpa using mul_nonneg aux_sym_6612 aux_sym_6612⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.aux_lem_22125 aux_sym_6612 r1 m).mul h aux_sym_6612 aux_sym_6612)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem eq_zero_of_prime_norm_lem (h2 : 2 < l) (h : aux_sym_4879 ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : aux_sym_3583 n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (aux_sym_4879.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((aux_sym_3431 h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).aux_sym_317 (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem aux_eq_lem_3237 (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : aux_sym_5046 n ℚ_[l]}, aux_sym_4879 ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (eq_zero_of_prime_norm_lem h2
      (h.aux_lem_22125 (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem aux_sym_7138 (U : aux_sym_5898 n) {a : aux_sym_3583 n ℚ_[l]} (h : a ∈ auxDef_11078 ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : aux_sym_3583 n ℤ, aux_sym_7755 b ∈ U ∧
    ‖(N : ℚ_[l]) • a - aux_decl_230 ℚ_[l] (aux_sym_7755 b)‖ ≤ ε := by
  have aux_sym_9445 : ∀ (k : ℤ) (b : aux_sym_3583 n ℤ), aux_sym_7755 (k • b) = (k : ℚ) • aux_sym_7755 b ∧ aux_decl_230 ℚ_[l] (aux_sym_7755 (k • b)) = (k : ℚ_[l]) • aux_decl_230 ℚ_[l] (aux_sym_7755 b) := fun k b =>
    ⟨funext fun i => by simp [aux_sym_7755], funext fun i => by simp [aux_sym_7755, aux_decl_230]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : aux_sym_3583 n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, aux_decl_230]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, aux_sym_2902.aux_lem_11929 ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [aux_decl_230, aux_sym_7755])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [aux_sym_7755]
    · simp [aux_sym_7755, aux_decl_230]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (aux_sym_9445 k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • aux_decl_230 ℚ_[l] (aux_sym_7755 z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(aux_sym_9445 k z).2, Nat.cast_mul]
      module
    · simpa [aux_decl_230, aux_sym_7755] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem aux_iff_lem_35 {b : aux_sym_3583 n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖aux_decl_230 ℚ_[l] (aux_sym_7755 b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [aux_decl_230, aux_sym_7755] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem aux_lem_98 {v : aux_sym_3583 n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem norm_lem_11 (Lt : MatrixSumStruct n) (x : aux_sym_3583 n ℚ_[l]) : aux_sym_4879 ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : MatrixSumStruct n}
theorem eq_of_ring_hom_lem_323 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem aux_eq_lem_10834 (α : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℚ) : α.map Rat.cast *ᵥ aux_decl_230 F x = aux_decl_230 F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem aux_eq_lem_9353 (t : aux_sym_3583 n ℚ) : ad Lt F (aux_decl_230 F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, aux_decl_230, Matrix.sum_apply]
theorem aux_eq_lem_5779 {x y : aux_sym_3583 n ℚ} (h : aux_decl_230 F x = aux_decl_230 F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem aux_eq_zero_lem_2135 : aux_decl_230 F (0 : aux_sym_3583 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem aux_mem_lem_205 {U : aux_sym_5898 n} {x : aux_sym_3583 n ℚ} (h : x ∈ U) : aux_decl_230 F x ∈ auxDef_11078 F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem eq_of_linear_map_lem_37 (φ : F →ₗ[ℚ] ℚ) (α : aux_sym_5046 n ℚ) (y : aux_sym_3583 n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem mem_of_submodule_lem_9 {U : aux_sym_5898 n} {W : Submodule F (aux_sym_3583 n F)} (A : aux_sym_5046 n F) (h : ∀ x ∈ U, A *ᵥ aux_decl_230 F x ∈ W) : ∀ x ∈ auxDef_11078 F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem aux_eq_zero_lem_1278 {α β : aux_sym_5046 n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : aux_sym_3583 n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := mem_of_submodule_lem_9 (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [aux_eq_lem_10834, h x a, aux_eq_zero_lem_2135]) y (aux_sym_4674.2 fun φ => show α *ᵥ _ = 0 by
    rw [eq_of_linear_map_lem_37, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem aux_mem_lem_1918 {A B : aux_sym_5046 n F} {W : Submodule F (aux_sym_3583 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem aux_lem_995 {A : aux_sym_5046 n F} {v : aux_sym_3583 n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem aux_le_lem_4881 {A B : aux_sym_5046 n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k aux_sym_5270 v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => aux_sym_5270 i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have aux_sym_2220 : ∀ {X Y : aux_sym_5046 n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have aux_sym_10146 : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → aux_sym_3583 n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have aux_sym_9867 : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert aux_sym_9867] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, aux_sym_2220 (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, aux_sym_2220 (aux_sym_10146 j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← aux_sym_2220 (aux_sym_10146 j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [aux_sym_2220 (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, aux_lem_995 (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → aux_sym_5046 n ℤ} {γ : aux_sym_5046 n (aux_sym_1633 p)}
omit hp in
theorem aux_eq_lem_14931 (q : auxDef_9580 p) (a : aux_sym_5046 n (aux_sym_1633 p)) (v : aux_sym_3583 n (aux_sym_1633 p)) : (fun i => (a *ᵥ v) i q) = aux_sym_1686 q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem aux_iff_lem_1801 {a : aux_sym_5046 n (aux_sym_1633 p)} {x y : aux_sym_3583 n ℚ} : a *ᵥ aux_sym_10311 p x = aux_sym_10311 p y ↔ ∀ q, aux_sym_1686 q a *ᵥ aux_decl_230 _ x = aux_decl_230 _ y :=
  ⟨fun h q => (aux_eq_lem_14931 q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (aux_eq_lem_14931 q a (aux_sym_10311 p x)) i).trans (congrFun (h q) i)⟩
theorem norm_le_lem_77 (aux_sym_6587 : AuxNs6770 u γ) (q : auxDef_9580 p) (j : ℕ) (a : aux_sym_3583 n ℤ) :
    ‖aux_decl_230 ℚ_[q.1.1] (aux_sym_7755 (u (q.1.1 ^ j) *ᵥ a)) - aux_sym_1686 q γ *ᵥ aux_decl_230 _ (aux_sym_7755 a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (aux_iff_lem_2030.1 (aux_sym_2605.1 (aux_sym_6587 _ (pow_pos q.1.2.pos j) (K.aux_sym_1175 hp.out q j)) q)).aux_sym_317 (norm_nonneg _) (aux_decl_230 _ (aux_sym_7755 a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [aux_sym_2902.aux_eq_lem_11509, ← aux_eq_lem_10834]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (aux_iff_lem_35 (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem aux_eq_lem_8617 {F : Type} [Field F] [CharZero F] (a b : aux_sym_3583 n ℤ) : aux_decl_230 F (aux_sym_7755 (a - b)) = aux_decl_230 F (aux_sym_7755 a) - aux_decl_230 F (aux_sym_7755 b) :=
  funext fun i => by simp [aux_decl_230, aux_sym_7755]
theorem aux_mem_lem_1917 {U : aux_sym_5898 n} (c : AuxNs339 u U U) (aux_sym_6587 : AuxNs6770 u γ) (q : auxDef_9580 p) : ∀ x ∈ auxDef_11078 _ U, aux_sym_1686 q γ *ᵥ x ∈ auxDef_11078 _ U :=
  mem_of_submodule_lem_9 _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • aux_decl_230 _ x = aux_decl_230 _ (aux_sym_7755 A) from funext fun i => by simp [e, aux_decl_230]]
    refine (auxDef_11078 ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := aux_iff_lem_35.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ aux_sym_6691 i
    rw [aux_eq_lem_8617, ← dist_eq_norm] at this
    exact ⟨_, aux_mem_lem_205 aux_sym_8407, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (norm_le_lem_77 aux_sym_6587 q j A)) this)).trans_lt hj⟩
theorem aux_lem_22820 (aux_sym_6587 : AuxNs6770 u γ) (q : auxDef_9580 p) (h : aux_sym_2711 q.1.1 (u q.1.1) 1) : aux_sym_4879 ‖(q.1.1 : ℚ_[q.1.1])‖ (aux_sym_1686 q γ - 1) := by
  choose k hk using h
  have := (aux_sym_2605.1 (aux_sym_6587 _ q.1.2.pos (pow_one q.1.1 ▸ K.aux_sym_1175 hp.out q 1)) q).symm.trans (aux_sym_2605.1 (of_prime_lem_86 hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [aux_sym_7836.aux_sym_3395, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [aux_iff_lem_2030, aux_eq_lem_7028, map_sub, map_one] at this
end
theorem eq_zero_of_prime_lem_13 {D : AuxStruct54} {p : ℕ} [Fact p.Prime] {u γ t} (q : auxDef_9580 p) (aux_sym_6587 : AuxNs6770 u γ) (aux_sym_5923 : AuxNs2521.aux_sym_8954 (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (aux_decl_230 _ (aux_sym_7755 t)) *ᵥ a = 0) (aux_sym_8407 : ad D.L _ (aux_decl_230 _ (aux_sym_7755 t)) *ᵥ b = 0) (a2 : aux_sym_1686 q γ *ᵥ a = a) (aux_sym_6691 : aux_sym_1686 q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, aux_sym_5923⟩ := aux_sym_5923
  have az : ∀ x : aux_sym_3583 D.n ℤ, aux_sym_2902.aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) := fun x => Matrix.ext fun i j => by
    simp [ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  have aux_sym_6612 : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.aux_sym_3122 q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (aux_decl_230 _ (aux_sym_7755 t)) *ᵥ a = 0 → aux_sym_1686 q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - aux_decl_230 _ (aux_sym_7755 x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, aux_sym_3759, h⟩ := aux_sym_7138 (LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) (a := a) (aux_sym_4674.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, eq_of_linear_map_lem_37, ← aux_eq_lem_9353, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 aux_sym_3759.ne', fun j => (h _ (pow_pos aux_sym_6612 j)).imp fun x h => ⟨aux_sym_2902.aux_injective_lem_79 (by
      rw [aux_sym_2902.aux_eq_lem_11509, az, aux_sym_2902.aux_lem_11929]; exact h.1), aux_iff_lem_35.2 ?_, h.2⟩⟩
    have := ((aux_iff_lem_2030.1 (aux_sym_6587.int (q := q))).aux_sym_317 one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [aux_eq_lem_8617, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (norm_le_lem_77 aux_sym_6587 q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, aux_sym_3759, ha⟩ := k a1 a2
  obtain ⟨N', aux_sym_10678, hb⟩ := k aux_sym_8407 aux_sym_6691
  refine (smul_eq_zero_iff_right (mul_ne_zero aux_sym_3759 aux_sym_10678)).1 (aux_lem_98 (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := ha (j + m)
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one aux_sym_6612.le (aux_sym_10707 q _) (Nat.le_add_right j m)
  have h1 := aux_iff_lem_35.1 (aux_sym_5923 x y j x1 aux_sym_2778 fun i => ⟨aux_sym_9368 i, y2 i⟩)
  rw [aux_sym_2902.aux_eq_lem_11509, az, ← aux_eq_lem_10834, ← aux_eq_lem_9353] at h1
  have h2 := ((norm_lem_11 D.L _).aux_sym_317 (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (aux_sym_9616.trans le) (norm_nonneg _))
  have h3 := ((norm_lem_11 D.L (aux_decl_230 _ (aux_sym_7755 x))).aux_sym_317 (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (aux_iff_lem_35 (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (h_step_28263.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [aux_sym_6328, aux_sym_8511, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem aux_lem_6351 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (aux_sym_5630 : auxDef_10135) : auxDef_6238 := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ y y u m).1
  have o := aux_lem_4423 a
  obtain ⟨V, l, t, e⟩ := (aux_sym_5655 D U y).1 o
  have q : aux_sym_4713 V ⊓ D.pp y = aux_sym_4713 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 l)) (by
    rw [finrank_eq_lem_40 o, finrank_eq_lem_40 t.1]; exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : aux_sym_5898 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ aux_sym_8218 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (aux_eq_zero_lem_1310 t.1 _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) z
    have c := sub_mem k (l aux_sym_8407)
    exact Submodule.mem_sup.2 ⟨b, aux_sym_8407, z - b, ⟨c, (h _).2 (aux_eq_zero_lem_1310 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [aux_eq_lem_8861, aux_eq_zero_lem_1400 aux_sym_6691 _ (aux_sym_10238 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (AuxNs339 u) s s).mpr ((aux_sym_2902.k D u u' w _ _ (aux_sym_8463 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => aux_sym_5630 D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end aux_sym_6671.aux_sym_4504
