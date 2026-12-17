import Proofs.Matrix.MatrixDetSubmoduleEq36

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325

theorem aux_sym_7837 (w : sumDef_224) (ι : Type) [Fintype ι] : ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).imp fun c₀ w C => (w (C + 7)).imp fun e w u χ u1 h0 p => ?_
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

theorem aux_lem_22053 {D : AuxStruct54} {P : aux_sym_5527 D.n} {y : aux_sym_3583 D.n ℝ} {c u : ℝ} {χ : Fin D.n → ℝ} (c0 : 0 < c) (aux_sym_1945 : c⁻¹ ≤ u) (m : y ∈ D.X)
    (w : aux_sym_9078.aux_sym_7418 c ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P) χ) : (∀ i j, |𝐐[D, y] (aux_sym_490 P i) (aux_sym_490 P j)| ≤ u * χ i) ∧
      ∀ x i, χ i * (aux_sym_490 P).repr x i ^ 2 ≤ u * 𝐐[D, y] x x := by
  have k : ∀ a b, 𝐐[D, y] (aux_sym_7426 ℝ P *ᵥ a) (aux_sym_7426 ℝ P *ᵥ b) = a ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P) *ᵥ b := fun a b => by
    rw [aux_sym_1750, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have z : ∀ {a b : ℝ}, c * a ≤ b → 0 ≤ b → a ≤ u * b := fun l aux_sym_3389 =>
    ((le_inv_mul_iff₀ c0).2 l).trans (mul_le_mul_of_nonneg_right aux_sym_1945 aux_sym_3389)
  refine ⟨fun i j => z ?_ (w.2.1 i).le, fun x i => z ?_ ((aux_sym_1771 m).aux_sym_4426 _)⟩
  · rw [aux_lem_5812, aux_lem_5812, k, single_dotProduct, one_mul, mulVec_single_one]
    exact w.2.2.1 i j
  · have := (w.2.2.2 _).trans_eq (k (aux_sym_7426 ℝ P⁻¹ *ᵥ x) _).symm
    rw [mulVec_mulVec, (aux_eq_lem_10532 P).1, one_mulVec] at this
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => χ i * (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)) c0.le).trans this

theorem aux_lem_30277 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (w : sumDef_224) : finsetCardDef_81 := fun n => by
  choose c c0 mk using R.aux_lem_14144 aux_sym_3555 aux_sym_1247
  choose k hk using fun m => pow_unbounded_of_one_lt (c m)⁻¹ one_lt_two
  choose c₀ hw using fun m => aux_sym_7837 w (Fin m)
  have aux_sym_10448 : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e he using fun m => hw m (10 * C)
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * ∑ s, e m s), fun D X _ _ d l =>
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
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (aux_sym_10448 (fun m => (k m + m + 1) * (10 * ∑ s, e m s)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)))
  · rw [eq_of_option_lem_73, ← aux_eq_lem_478, aux_eq_lem_9594]
    exact ⟨B.2.2 i, S.aux_sym_9805 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.aux_sym_10411 i j

theorem aux_lem_17343 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : auxDef_2841 := fun _ => aux_lem_30277 aux_sym_3555 aux_sym_1247

end aux_sym_6671.aux_sym_10278.U
