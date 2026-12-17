import Proofs.General.AuxLemmas1399

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4601
variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
structure AuxNs4519 (L : aux_sym_1884 A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.aux_sym_4644 ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤
      Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  aux_sym_10912 : 2 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.aux_sym_7170 ∧ L.h ≤ L.top ∧
      (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.aux_sym_7170 + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * logDef_7 L.S.c₀ (K + 2) L.ρ (K + 2) +
        (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * aux_sym_5225 A.F ≤ L.h ∧
    k * L.top + aux_sym_10964 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.aux_sym_9049 ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  aux_sym_5341 : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η +
      ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.aux_sym_5341 ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  aux_sym_3494 : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤
      k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧
      r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 /
      (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem aux_sym_9480 (h : L.AuxNs220) : AuxNs4519 L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, aux_sym_9945, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩,
      ⟨sz, -, H1, x⟩, ⟨-, dl, aux_sym_9049, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have aux_sym_4540 : (1 : ℝ) ≤ L.U := by linarith
  have aux_sym_9569 : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ aux_sym_4540 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ aux_sym_4540
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have aux_sym_6527 : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have aux_sym_6905 : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [aux_sym_9569 (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (aux_sym_6905.trans (pow_le_pow_right₀ aux_sym_4540 hi))
  have aux_sym_1964 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have aux_sym_5328 : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have h_step_53784 : L.x ≤ L.J := le_trans (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have aux_sym_6704 : 1 ≤ L.J := by linarith
  have aux_sym_5923 : m * L.ρ ≤ L.S.aux_sym_4644 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_step_17225 : (m : ℝ) * L.ρ ≤ L.S.aux_sym_4644 := by exact_mod_cast aux_sym_5923
  have aux_sym_7269 : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [aux_sym_9569 (show 0 < 9 by norm_num)])
        (le_mul_of_one_le_right (by positivity) aux_sym_5328)
  have h_step_19877 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have aux_sym_5470 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have aux_sym_6736 : (1 : ℝ) ≤ L.S.aux_sym_4644 := by exact_mod_cast L.S.one_le
  have c0 := L.S.aux_sym_8186.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.aux_sym_4644 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_17225 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.aux_sym_4644 →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have aux_sym_2679 : 0 ≤ L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3 := by positivity
  have aux_sym_6360 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have h_step_39399 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have aux_sym_5952 : L.J ≤ L.h := by
    rw [aux_sym_1884.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ aux_sym_4540 (show 3 ≤ 30 by norm_num)).trans
        lam).trans
      (le_self_pow₀ aux_sym_5328 two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [aux_sym_1884.top, aux_sym_1884.h]; field_simp
  have aux_sym_7170 : L.aux_sym_7170 = (L.U : ℝ) ^ 2 * L.h := by rw [aux_sym_1884.aux_sym_7170, aux_sym_1884.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have aux_sym_8380 : 0 ≤ L.top := h0.trans hT
  have h_step_50741 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_6704 two_ne_zero) (by positivity)) l₃
  have aux_sym_3731 : 0 ≤ L.μ₁ := le_trans (by positivity) h_step_50741
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_step_52731 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, aux_sym_1884.ε]; field_simp
  have h_step_37397 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_step_52731, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans
        (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial])
        (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (aux_sym_9569 hij) t0)
  have h_step_10931 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le aux_sym_4540
  refine ⟨⟨by rw [aux_sym_6527, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast h_step_19877⟩,
    ⟨hm ▸ aux_sym_5923, ?_, ex, by linarith, h_step_53784⟩, ?_,
        ⟨h0, aux_sym_7170 ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r aux_sym_6612 r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ aux_sym_4540 (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [aux_sym_9569 (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left
        (le_abs_self D) L.S.fld_2906).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _)
          (by positivity))).trans_eq
      (by rw [aux_sym_1884.top]; ring)
    have a₂ : c * L.aux_sym_7170 ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (aux_sym_7170 ▸ by positivity)).trans_eq (by rw [aux_sym_7170]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, logDef_7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14)
        (mul_nonneg (by linarith) (aux_sym_6360 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) aux_sym_6736)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((aux_sym_6360 (by linarith)).2.trans (by linarith)) (aux_sym_6360 (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (aux_sym_6360 (by linarith)).1
        ((aux_sym_6360 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [aux_sym_9569 (show 0 < 14 by norm_num)]) h_step_17225 (by positivity)
          (by positivity)))
    have t₃ := w aux_sym_2679 (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * aux_sym_5225 A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) aux_sym_5470 (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_4540 (by norm_num))
            (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans
            (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [aux_sym_1884.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, aux_sym_10964, aux_sym_6527]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) h_step_39399
    have t := term (i := 60) (aux_sym_6360 one').1 ((aux_sym_6360 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ aux_sym_4540 (show 7 ≤ 60 by norm_num)]) h_step_17225 (by positivity)
          (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [aux_sym_9569 (show 6 < 14 by norm_num), one 6]) aux_sym_8380
    linarith
  · rw [aux_sym_6527]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [aux_sym_9569 (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) aux_sym_9049
  · exact mul_le_mul_of_nonneg_right (by linarith [aux_sym_9569 (show 0 < 32 by norm_num)]) aux_sym_8380
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right h_step_17225
        (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.fld_2681.le)
    have a₂ := mul_le_mul_of_nonneg_right aux_sym_6905 (zero_le_one.trans aux_sym_6704)
    have a₃ := w (zero_le_one.trans aux_sym_6704) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans aux_sym_6704) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.aux_sym_5341 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w aux_sym_3731 (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans aux_sym_4540) aux_sym_3731]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.fld_2681.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity))
                (mul_nonneg (by positivity) L.S.fld_2906) (by positivity)
        _ = _ := by rw [h_step_52731]; ring⟩
    rw [eK, aux_sym_6527, ← hε]
    linarith [pow_le_pow_right₀ aux_sym_4540 (show 7 ≤ 25 by norm_num),
        mul_nonneg (pow_nonneg (zero_le_one.trans aux_sym_4540) 6) ε0.le]
  · rw [← hε]
    have aux_sym_1247 := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) aux_sym_6612 two_ne_zero).1
        (by linarith)
    have h_step_49796 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans aux_sym_4540)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ aux_sym_6612 (by positivity) two_ne_zero).1 (by
      have := w aux_sym_1247 (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans aux_sym_4540) aux_sym_1247])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left aux_sym_1964.le aux_sym_4540],
      (div_le_div_of_nonneg_left aux_sym_1247 (by norm_num) U).trans (by linarith), ?_⟩
    rw [aux_sym_1884.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans h_step_49796) (zero_le_one.trans aux_sym_6704),
      mul_nonneg (mul_nonneg (zero_le_one.trans aux_sym_4540) aux_sym_1247) (zero_le_one.trans aux_sym_6704)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_step_52731]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [h_step_52731]; field_simp
    rw [q₁, q₃, eK, ← hε, h_step_52731]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans aux_sym_4540) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ aux_sym_4540 (show 7 ≤ 25 by norm_num)]
end AuxNs4601

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
