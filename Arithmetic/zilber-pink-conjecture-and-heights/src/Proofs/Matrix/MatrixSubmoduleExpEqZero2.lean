import Proofs.Matrix.MatrixSubmoduleExpEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixComplexNormLt
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
theorem exp_log_eq_zero_lem_2 (w : AuxNs5349) (ι : Type) [Fintype ι] : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card ι)) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c₀ : ℕ) => ∀ C : ℕ, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card ι)).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).aux_lem_508 fun c₀ w C => (w (C + 7)).aux_lem_508 fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have aux_sym_7858 : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem aux_lem_16516 (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (w : AuxNs5349) : AuxNs3390 := fun n => by
  choose c aux_sym_10091 c0 mk using fun m => (R.matrix_lt_lem_4 aux_sym_3555 aux_sym_1247 m).ex
  obtain ⟨k, hk, aux_sym_6869⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (k m)) (aux_sym_4729.aux_sym_10314.aux_sym_326 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ h_step_33965 hw using fun m => (exp_log_eq_zero_lem_2 w (Fin m)).ex
  have aux_sym_10448 : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have aux_sym_8407 : ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card (Fin (c₀ m)))) (aux_sym_4729.aux_sym_10314.aux_sym_326 10) := fun m => inferInstance
  have aux_sym_6691 : ∀ m s, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (e m s)) (aux_sym_4729.aux_sym_10314.aux_sym_326 10) := fun m s =>
    have h1 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) ((aux_sym_4729.aux_sym_10314.aux_sym_10453 (Fintype.card (Fin m))).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (10 * C))) (aux_sym_4729.aux_sym_10314.aux_sym_326 1) :=
      inferInstance
    aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_decl_157 (x := aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_sym_9211 (T := aux_sym_4729.aux_sym_10314.aux_sym_10453 (e m)) (fun _ h => h s)
      (x := aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_decl_256 (x := be m) (y := aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_decl_256 (x := h1) (y := aux_sym_4729.aux_sym_10314.aux_sym_5701.self))))
  have bs : ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (∑ s, e m s)) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) := fun m =>
    have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.AuxStruct302 Finset.univ (e m)) _ :=
      aux_sym_4729.aux_sym_10314.aux_sym_5701.h_step_36667 (x := aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_decl_256 (x := aux_sym_8407 m) (y := aux_sym_4729.aux_sym_10314.aux_sym_5701.self)) (y := fun s => aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_decl_256 (x := aux_sym_6691 m s) (y := aux_sym_4729.aux_sym_10314.aux_sym_5701.self))
    aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_decl_157 (x := aux_sym_4729.aux_sym_10314.aux_sym_5701.aux_sym_39 (s := Finset.univ) (f := e m))
  obtain ⟨aux_sym_7342, hE, aux_sym_2622⟩ : ∃ aux_sym_7342 : ℕ → ℕ, (∀ m, aux_sym_7342 m = ∑ s, e m s) ∧
    ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_7342 m)) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) := ⟨_, fun _ => rfl, bs⟩
  have aux_sym_8675 : ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 ((k m + m + 1) * (10 * aux_sym_7342 m))) (aux_sym_4729.aux_sym_10314.aux_sym_326 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * aux_sym_7342 m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (aux_sym_10448 c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (aux_sym_122.aux_lem_24295 m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ aux_sym_5684 Y a
  have aux_sym_8753 := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := aux_lem_22053 (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := aux_sym_1771 m
  have d1 : |aux_decl_102 D| ≤ u := le_trans (by rw [aux_decl_102]; exact_mod_cast d.trans (by omega)) aux_sym_8753
  obtain ⟨F, E⟩ := N.A.aux_lem_24594 C0 u1.le p up lo rfl a0 h2 (fun i j => aux_eq_lem_3465 (aux_mem_lem_810 (aux_mem_lem_1109 i) (aux_mem_lem_1109 j)))
    (fun i j => aux_eq_lem_14256 (aux_mem_lem_1109 i) (aux_mem_lem_1109 j)) (fun i => aux_eq_lem_3465 (aux_mem_lem_517 _)) aux_eq_lem_7559 aux_ne_zero_lem_904 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.aux_sym_1508 C0 F E (N.A.ne_zero_of_linear_map_lem_3 C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have aux_sym_6077 : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : aux_sym_1601 (aux_sym_4428 D) (aux_decl_176 D y) (aux_sym_490 P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.aux_mem_lem_2784 C0 F E _ _ (aux_mem_lem_2727 i)
    convert sub_mem (N.A.aux_lem_9835 C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := aux_sym_8753.trans (le_self_pow₀ u1.le (by omega))
  have B : aux_sym_7659 D (aux_sym_8863 D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(aux_lem_18148 D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (aux_lem_18148 D).aux_lem_10059 h, (aux_lem_18148 D).inv]
    refine (N.A.aux_lem_30277 C0 u1.le p up lo S (by positivity) h1 ?_ ((aux_lem_18148 D).aux_sym_7358 h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (aux_sym_10707 le_rfl Y).trans (pu _ (by omega))⟩
  rw [← aux_sym_6077] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, aux_sym_8863 D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.aux_sym_8070 le_rfl, (aux_iff_lem_1958 (aux_sym_10142 B.1)).2 (aux_eq_lem_2665 g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((aux_lem_18148 D).inv h y).symm⟩, P, a ∘ some, ψ, (aux_iff_lem_355 (eq_of_option_lem_73 a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (aux_sym_10448 (fun m => (k m + m + 1) * (10 * aux_sym_7342 m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [eq_of_option_lem_73, ← aux_eq_lem_478, aux_eq_lem_9594]
    exact ⟨B.2.2 i, S.aux_sym_9805 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.aux_sym_10411 i j
theorem aux_lem_7537 (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : auxDef_11708 := fun _ => aux_lem_16516 aux_sym_3555 aux_sym_1247
end aux_sym_6671.aux_sym_10278.U
