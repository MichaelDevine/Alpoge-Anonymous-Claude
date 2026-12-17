import Proofs.General.AuxLemmas933

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section aux_sym_9444

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def matrixFinsetDef_13 (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def matrixDef_20 (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma of_matrix_lem_132 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aux_sym_6598 : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab aux_sym_6598) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma of_matrix_lem_307 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aux_sym_6598 : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab aux_sym_6598)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrix_of_finset_lem {s : Finset σ} {g : Matrix σ σ R} (hg : matrixFinsetDef_13 s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : matrixFinsetDef_13 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrix_lem_31 {o : σ → ℕ} {g : Matrix σ σ R} (hg : matrixDef_20 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : matrixDef_20 o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma matrix_lem_143 {o : σ → ℕ} {g : Matrix σ σ R} (hg : matrixDef_20 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : matrixDef_20 o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma matrix_det_eq_lem_17 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrix_det_eq_lem_11 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma of_matrix_det_lem_56 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (aux_sym_2099 : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, matrixFinsetDef_13 s g → IsUnit g.det → matrixDef_20 o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : matrixFinsetDef_13 s g) (hd : IsUnit g.det) (ho : matrixDef_20 o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases h_step_3248 : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ h_step_3248)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have aux_sym_6598 : o k ≤ o i := aux_sym_2099 i hmem
    apply of_matrix_lem_132 hT hmul (Ne.symm hik) aux_sym_6598 1
    refine H _ (matrix_of_finset_lem hg hk _ _)
      (by rw [matrix_det_eq_lem_17 (Ne.symm hik)]; exact hd)
      (matrix_lem_31 ho aux_sym_6598 _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, h_step_3248, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ h_step_3248)

omit [Field K] in
private lemma matrix_det_eq_zero_of_finset_lem {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, matrixFinsetDef_13 s g → IsUnit g.det → matrixDef_20 o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, matrixFinsetDef_13 s g → IsUnit g.det → matrixDef_20 o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho h_step_3248 h0 => H g hg hd ho h_step_3248 fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t h_step_15035 ih =>
    intro g hg hd ho h_step_3248 h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho h_step_3248 fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have aux_sym_6598 : o k ≤ o j := ho k j hz.2
    apply of_matrix_lem_307 hT hmul (Ne.symm hz.1) aux_sym_6598 (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrix_det_eq_lem_11 (Ne.symm hz.1)]; exact hd)
      (matrix_lem_143 ho aux_sym_6598 _) (by rw [hcol _ _ (Ne.symm hz.1), h_step_3248]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, h_step_3248, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma aux_sym_2450 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, matrixFinsetDef_13 (s.erase k) g → IsUnit g.det → matrixDef_20 o g → Q g)
    (g : Matrix σ σ R) (hg : matrixFinsetDef_13 s g) (hd : IsUnit g.det) (ho : matrixDef_20 o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with h_step_42880
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with h_step_49467
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : matrixFinsetDef_13 (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have aux_sym_6395 : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have h_step_52196 : matrixDef_20 o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows aux_sym_6395 h_step_52196)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem of_matrix_det_lem_52 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : matrixDef_20 o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, matrixFinsetDef_13 s g → IsUnit g.det → matrixDef_20 o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, aux_sym_2099⟩ := s.exists_min_image o aux_sym_8036
    refine of_matrix_det_lem_56 hT hmul φ hφ hk aux_sym_2099 (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrix_det_eq_zero_of_finset_lem hT hmul hk hu (fun g hg hd ho h_step_3248 hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact aux_sym_2450 hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (h_step_3248 ▸ hu) hr

end aux_sym_9444

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma of_matrix_lem_45 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (AuxNs265 p)}
    (hG : IsUnit G.det) {M : Matrix σ B (AuxNs265 p)} (hM : AuxNs564 M) : AuxNs564 (G * M) := by
  let φ : AuxNs265 p →+* aux_sym_7932 p := WittVector.constantCoeff
  have hc : ∀ x : AuxNs265 p, x.coeff 0 = φ x := fun _ => rfl
  have h_step_204 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have h_step_4152 : LinearIndependent (aux_sym_7932 p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 h_step_4152)
  have h := (Matrix.linearIndependent_rows_of_isUnit h_step_204).map' _ hinj
  unfold AuxNs564
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem aux_eq_lem_5460 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (hξ : MatrixZmodNnrealStruct ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → aux_sym_1797 → ZMod (p ^ n)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (h_step_21305 : ∀ α γ, o α ≤ o γ → ∀ m, aux_sym_5807 (fun j => a (α, j)) m ≤ aux_sym_5807 (fun j => a (γ, j)) m)
    (G : Matrix σ σ (AuxNs265 p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (AuxNs265 p)) (hM : AuxNs564 M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (AuxNs265 p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (AuxNs265 p), AuxNs564 M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : AuxNs265 p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc aux_sym_6598
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : AuxNs265 p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.aux_sym_4519 Z M a b c 0 x hbc aux_sym_5944 hM fun m => h_step_21305 b c aux_sym_6598 m
  have hD : ∀ d : σ → AuxNs265 p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d aux_sym_5944 hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (of_matrix_lem_45 hh.1 hM), hh.2 M hM]⟩
  exact (of_matrix_det_lem_52 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem aux_lem_30198 : auxDef_1421 := by
  intro h_step_11714 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho aux_sym_6395 hg
  have aux_sym_5060 : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact aux_sym_6395
  have h_step_2180 : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have h_step_21305 : ∀ α γ, o α ≤ o γ → ∀ m,
      aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (α, j)) m ≤ aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (γ, j)) m := by
    intro α γ hαγ m
    rw [(h_step_11714 S o ho).2.2.1 α m, (h_step_11714 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold AuxNs6901
    rw [aux_sym_5060]
    exact of_matrix_lem_45 hG hw
  · unfold AuxNs218.aux_sym_283
    rw [aux_sym_5060]
    exact aux_eq_lem_5460 (S.cont P hP).aux_sym_5969 E hE (aux_sym_3699 o) o h_step_21305 _ hG h_step_2180 _ hw

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
