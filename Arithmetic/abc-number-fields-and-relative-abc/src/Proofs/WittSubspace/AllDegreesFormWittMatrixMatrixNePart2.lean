import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceWittNs8

section PolynomialRingsNs1992

variable {A : Type} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]

def IsMatrixMatrixNePred (s : Finset A) (g : Matrix A A R) : Prop := ∀ i ∉ s, ∀ j, g i j = (1 : Matrix A A R) i j

private lemma witt_subspace_prop_of_matrix_lem_16 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (Matrix.transvection a b c * g)) :
        Q g := by
  have := hmul _ _ (hT a b (-c) hab) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma witt_subspace_prop_of_matrix_lem_34 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (g * Matrix.transvection a b c)) :
        Q g := by
  have := hmul _ _ h (hT a b (-c) hab)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrix_prop_lem_12 {s : Finset A} {g : Matrix A A R} (hg : IsMatrixMatrixNePred s g) {a : A}
    (ha : a ∈ s)
    (b : A) (c : R) : IsMatrixMatrixNePred s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrix_det_eq_lem_48 {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrix_det_eq_lem_38 {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrix_eq_lem_2678 {a b : A} (hab : a ≠ b) {d e : R}
    (hde : d * e = 1) (y : R) :
    Matrix.diagonal (Function.update 1 a d) * Matrix.transvection a b y * Matrix.diagonal
        (Function.update 1 a e) =
      Matrix.transvection a b (d * y) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Function.update_apply,
    Pi.one_apply]
  split_ifs <;> grind

private lemma matrix_det_eq_zero_lem_14 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → i ∉ t → g i k = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk h0 => H g hg hd hk fun i hi => h0 i hi (Finset.notMem_empty i)
  | insert i t core_arithmetic_le_of_exp_norm_lem ih =>
    intro g hg hd hk h0
    by_cases hz : i = k ∨ g i k = 0
    · refine ih g hg hd hk fun j hj h_step_hyp_17044 => ?_
      by_cases hji : j = i
      · subst hji; exact hz.resolve_left hj
      · exact h0 j hj (by simp [hji, h_step_hyp_17044])
    push Not at hz
    have hmem : i ∈ insert k s := by
      by_contra hi
      exact hz.2 (by rw [hg i hi k, Matrix.one_apply_ne hz.1])
    apply witt_subspace_prop_of_matrix_lem_16 hT hmul hz.1 (-(g i k * Ring.inverse u))
    refine ih _ (matrix_prop_lem_12 hg hmem _ _) (by rw [matrix_det_eq_lem_48 hz.1, hd]) ?_ ?_
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hz.1), hk]
    · intro j hj h_step_hyp_17044
      by_cases hji : j = i
      · subst hji
        rw [Matrix.transvection_mul_apply_same, hk, neg_mul, mul_assoc,
            Ring.inverse_mul_cancel _ hu, mul_one,
          add_neg_cancel]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hji]
        exact h0 j hj (by simp [hji, h_step_hyp_17044])

private lemma matrix_det_eq_zero_lem_16 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk hc h0 => H g hg hd hk hc fun j hj =>
               h0 j hj (Finset.notMem_empty j)
  | insert j t h_step_hyp_17044 ih =>
    intro g hg hd hk hc h0
    by_cases hz : j = k
    · refine ih g hg hd hk hc fun l hl hlt => h0 l hl (by simp [hlt, hz ▸ hl])
    apply witt_subspace_prop_of_matrix_lem_34 hT hmul (Ne.symm hz) (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b =
        g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    have artin_galois_le_lem_3434 : ∀ i, i ≠ k → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i j =
        g i j := by
      intro i hi
      rw [Matrix.mul_transvection_apply_same, hc i hi, mul_zero, add_zero]
    refine ih _ ?_ (by rw [matrix_det_eq_lem_38 (Ne.symm hz), hd])
        (by rw [hcol _ _ (Ne.symm hz), hk])
      (fun i hi => by rw [hcol _ _ (Ne.symm hz), hc i hi]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
      by_cases hb : b = j
      · subst hb; rw [artin_galois_le_lem_3434 i hik]; exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hk, neg_mul, mul_right_comm,
            Ring.inverse_mul_cancel _ hu,
          one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

private lemma witt_subspace_prop_of_matrix_det_lem_8 {k : A} {s : Finset A} {u : R} (hs : s.Nonempty → u = 1)
    (g : Matrix A A R)
    (hg : IsMatrixMatrixNePred (insert k s) g) (hd : g.det = 1) (hk : g k k = u) (hr : ∀ j, j ≠ k → g k j = 0) :
    IsMatrixMatrixNePred s g := by
  have hu : u = 1 := by
    rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · have hdiag : g = Matrix.diagonal (Function.update 1 k u) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [hk]
          · simp [hr j hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · rw [hg i (by simpa using hi) j]
          by_cases hj : i = j
          · subst hj; simp [hi]
          · simp [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hd
      simpa using hd
    · exact hs coeff_ne_zero_of_val_lem
  intro i hi j
  by_cases hik : i = k
  · subst hik
    by_cases hj : j = i
    · subst hj; rw [hk, hu, Matrix.one_apply_eq]
    · rw [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
  · exact hg i (by simp [hik, hi]) j

private lemma witt_subspace_prop_of_matrix_det_lem_12 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} (matrix_linear_exists_of_surj_lem : k ∉ s)
    (H : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → IsUnit (g k k) →
        (s.Nonempty → g k k = 1) → Q g)
    (g : Matrix A A R) (hg : IsMatrixMatrixNePred (insert k s) g) (hd : g.det = 1) (hu : IsUnit (g k k)) :
        Q g := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · exact H g hg hd hu fun h => absurd hs h.ne_empty
  have hjk : j ≠ k := fun h => matrix_linear_exists_of_surj_lem (h ▸ hj)
  have hjm : j ∈ insert k s := Finset.mem_insert_of_mem hj
  apply witt_subspace_prop_of_matrix_lem_16 hT hmul hjk ((1 - g j k) * Ring.inverse (g k k))
  set g₁ := Matrix.transvection j k ((1 - g j k) * Ring.inverse (g k k)) * g with hg₁
  have h_step_hyp_49900 : g₁ k k = g k k := Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hjk) _ _
  have h_step_hyp_24060 : g₁ j k = 1 := by
    rw [hg₁, Matrix.transvection_mul_apply_same, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
      add_sub_cancel]
  apply witt_subspace_prop_of_matrix_lem_16 hT hmul (Ne.symm hjk) (1 - g₁ k k)
  have h₂ : (Matrix.transvection k j (1 - g₁ k k) * g₁) k k = 1 := by
    rw [Matrix.transvection_mul_apply_same, h_step_hyp_24060, mul_one, add_sub_cancel]
  refine H _ (matrix_prop_lem_12 (matrix_prop_lem_12 hg hjm _ _)
      (Finset.mem_insert_self k s) _ _)
    (by rw [matrix_det_eq_lem_48 (Ne.symm hjk), matrix_det_eq_lem_48 hjk, hd])
        (by rw [h₂]; exact isUnit_one)
    fun _ => h₂

variable {K : Type*} [Field K]

private lemma witt_subspace_prop_of_matrix_det_lem_18 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : A} {s : Finset A}
    (H : ∀ g : Matrix A A R, IsMatrixMatrixNePred (insert k s) g → g.det = 1 → IsUnit (g k k) → Q g)
    (g : Matrix A A R) (hg : IsMatrixMatrixNePred (insert k s) g) (hd : g.det = 1) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [hd, map_one, Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simpa using h i)] at h1
    exact one_ne_zero h1
  by_cases h_le_hyp_916 : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ h_le_hyp_916)
    have hmem : i ∈ insert k s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    apply witt_subspace_prop_of_matrix_lem_16 hT hmul (Ne.symm hik) 1
    refine H _ (matrix_prop_lem_12 hg (Finset.mem_insert_self k s) _ _)
      (by rw [matrix_det_eq_lem_48 (Ne.symm hik), hd]) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, h_le_hyp_916, one_mul, zero_add]
    exact hi
  · exact H g hg hd (hφ _ h_le_hyp_916)

theorem witt_subspace_prop_of_matrix_det_lem_16 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (h1 : Q 1)
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) (g : Matrix A A R) (hd : g.det = 1) : Q g := by
  suffices ∀ s : Finset A, ∀ g : Matrix A A R, IsMatrixMatrixNePred s g → g.det = 1 → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
    exact this ▸ h1
  | insert k s matrix_linear_exists_of_surj_lem ih =>
    refine witt_subspace_prop_of_matrix_det_lem_18 hT hmul φ hφ (witt_subspace_prop_of_matrix_det_lem_12 hT hmul matrix_linear_exists_of_surj_lem fun g hg hd hu hs => ?_)
    refine matrix_det_eq_zero_lem_14 hT hmul hu (fun g hg hd hk hc => ?_) Finset.univ g hg hd rfl
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    refine matrix_det_eq_zero_lem_16 hT hmul hu (fun g hg hd hk hc hr => ?_) Finset.univ g hg hd hk hc
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    exact ih g (witt_subspace_prop_of_matrix_det_lem_8 (fun h => hk ▸ hs h) g hg hd hk hr) hd

end PolynomialRingsNs1992

section Witt

variable {p : ℕ} [Fact p.Prime]

private lemma witt_teichmuller_coeff_eq_lem_48 (x : WittSubspaceNs46 p) :
    ∃ z : WittSubspaceNs46 p, x = WittVector.teichmuller p (x.coeff 0) + (p : WittSubspaceNs46 p) * z := by
  by_cases h0 : x - WittVector.teichmuller p (x.coeff 0) = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp h0⟩
  obtain ⟨m, b, hb, hdb⟩ := WittVector.exists_eq_pow_p_mul _ h0
  have hc : (x - WittVector.teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero (x - WittVector.teichmuller p (x.coeff 0))
        (WittVector.teichmuller p (x.coeff 0))
    rw [sub_add_cancel, WittVector.teichmuller_coeff_zero] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rcases m with _ | m
  · rw [hdb, pow_zero, one_mul] at hc
    exact absurd hc hb
  · refine ⟨(p : WittSubspaceNs46 p) ^ m * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', ← hdb, add_sub_cancel]

variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A (WittSubspaceNs46 p) → Prop}

theorem matrix_prop_of_witt_teichmuller_lem (IsConvexMeasureExistsPred82 : ∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittSubspaceNs46 p)))
    (hD : ∀ a (t : (AlgClosureLoc6 p)ˣ), Q (Matrix.diagonal
        (Function.update 1 a (WittVector.teichmuller p (t : AlgClosureLoc6 p)))))
    (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (hcong : ∀ g h, (∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) → Q g → Q h) {a b : A} (hab : a ≠ b)
    (x : WittSubspaceNs46 p) :
    Q (Matrix.transvection a b x) := by
  have witt_subspace_eq_zero_lem_174 : Q (Matrix.transvection a b 0) := by rw [Matrix.transvection_zero]; exact h1
  have matrix_linear_le_lem_250 : ∀ x y, Q (Matrix.transvection a b x) → Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (x + y)) := fun x y hx hy => by
    rw [← Matrix.transvection_mul_transvection_same _ _ hab]; exact hmul _ _ hx hy
  have log_height_abs_le_lem : ∀ (k : ℕ) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (k * y)) := by
    intro k y hy
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact witt_subspace_eq_zero_lem_174
    | succ k ih => rw [Nat.cast_succ, add_one_mul]; exact matrix_linear_le_lem_250 _ _ ih hy
  have h_step_hyp_15174 : ∀ (t : AlgClosureLoc6 p) y, Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (WittVector.teichmuller p t * y)) := by
    intro t y hy
    by_cases ht : t = 0
    · rw [ht, WittVector.teichmuller_zero, zero_mul]; exact witt_subspace_eq_zero_lem_174
    have hinv : WittVector.teichmuller p ((Units.mk0 t ht : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) *
        WittVector.teichmuller p (((Units.mk0 t ht)⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have key := matrix_eq_lem_2678 hab hinv y
    simp only [Units.val_mk0] at key
    rw [← key]
    exact hmul _ _ (hmul _ _ (hD a (Units.mk0 t ht)) hy) (hD a _)
  have matrix_linear_le_lem_796 : Q (Matrix.transvection a b 1) := by simpa using IsConvexMeasureExistsPred82 a b 1 hab
  have h_step_hyp_1224 : ∀ (k : ℕ) (x : WittSubspaceNs46 p), ∃ y, Q (Matrix.transvection a b y) ∧
      (p : WittSubspaceNs46 p) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, witt_subspace_eq_zero_lem_174, by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := witt_teichmuller_coeff_eq_lem_48 x
      obtain ⟨y, hy, hzy⟩ := ih z
      refine ⟨WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittSubspaceNs46 p) * y,
          matrix_linear_le_lem_250 _ _ (h_step_hyp_15174 _ _ matrix_linear_le_lem_796) (log_height_abs_le_lem p y hy), ?_⟩
      have hxy : x - (WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittSubspaceNs46 p) * y) =
          (p : WittSubspaceNs46 p) * (z - y) := by
        rw [mul_one]; nth_rewrite 1 [hz]; ring
      rw [hxy, pow_succ']
      exact mul_dvd_mul_left _ hzy
  obtain ⟨y, hy, hxy⟩ := h_step_hyp_1224 n x
  refine hcong _ _ (fun i j => ?_) hy
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]; exact dvd_sub_comm.mp hxy
  · rw [sub_self]; exact dvd_zero _

end Witt

end WittSubspaceWittNs8

open WittSubspaceWittNs8 in
theorem matrix_ne_lem_2 : WittSubspaceWittNs8 := by
  intro p _ n A _ _ Q IsConvexMeasureExistsPred82 hD h1 hmul hcong
  have hT : ∀ a b (x : WittSubspaceNs46 p), a ≠ b → Q (Matrix.transvection a b x) :=
    fun a b x hab => matrix_prop_of_witt_teichmuller_lem IsConvexMeasureExistsPred82 hD h1 hmul hcong hab x
  exact ⟨hT, fun g hg => witt_subspace_prop_of_matrix_det_lem_16 hT h1 hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) g hg⟩

end Arithmetic2.AllDegreesForm
