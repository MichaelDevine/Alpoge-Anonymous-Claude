import Proofs.NumberField.NumberFieldMvpolyMatrix8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly23
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818
open MvPolynomial hiding funext
open Matrix aux_sym_10004 Filter
open Module (finrank)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N e k : ℕ} {f : aux_sym_328 K N e} {ε ε' : ℝ}

theorem aux_le_lem_2390 {a C : ℝ} (e2 : 2 ≤ e) (h : ∀ n, ∃ m, n ≤ m ∧ (e : ℝ) ^ m * a ≤ C) : a ≤ 0 := not_lt.1 fun a0 => by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  obtain ⟨m, l, h⟩ := h n
  exact (((le_div_iff₀ a0).2 h).trans_lt hn).not_ge (by exact_mod_cast l.trans (Nat.lt_pow_self e2).le)
theorem aux_le_lem_797 (f : aux_sym_328 K N e) : ∃ C, ∀ z, |ht (f.aux_sym_47 z) - e * ht z| ≤ C := by
  obtain ⟨C, h⟩ := AuxNs.eval_le_of_mvpoly_aeval_lem f.F e f.hom f.aux_sym_5360
  refine ⟨C / finrank ℚ K, fun z => ?_⟩
  rw [ht, ht, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h z) (aux_sym_295 K).le
theorem aux_lem_29261 (h : ε ≤ ε') : AuxNs2056 f ε ⊆ AuxNs2056 f ε' := fun _ a => ⟨a.1, a.2.imp fun _ b n => (b n).trans (by gcongr)⟩
theorem aux_mem_lem_1501 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : ∀ x ∈ AuxNs2056 f ε, (f.aux_decl_214 n).aux_sym_47 x ∈ AuxNs2056 f ε' := fun x a =>
  aux_lem_29261 h ⟨aux_sym_328.aux_ne_zero_lem_1096 _ a.1, a.2.imp fun _ b m => by
    rw [aux_sym_328.aux_eq_lem_807, ← Function.iterate_add_apply]
    exact (b _).trans_eq (by push_cast; ring)⟩
theorem aux_lem_22970 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : (f.aux_decl_214 n).AuxNs8 (AuxNs2056 f ε) (AuxNs2056 f ε') := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact aux_mem_lem_1501 n h x a⟩
theorem aux_lem_15438 (h : e * ε ≤ ε') : f.AuxNs8 (AuxNs2056 f ε) (AuxNs2056 f ε') := fun x a => by
  simpa [aux_sym_328.aux_eq_lem_807] using aux_lem_22970 1 (by rwa [pow_one]) x a
theorem aux_lem_27820 {c : K} (h : c ≠ 0) : ∀ x ∈ AuxNs2056 f ε, c • x ∈ AuxNs2056 f ε := fun x a => ⟨smul_ne_zero h a.1, a.2.imp fun _ b n => by
  rw [← aux_sym_328.aux_eq_lem_807, aux_sym_328.aux_eq_lem_12521, aux_sym_8026, aux_eq_lem_6960 _ (pow_ne_zero _ h), aux_sym_328.aux_eq_lem_807]; exact b n⟩
theorem aux_lem_25237 (u : GL (Fin (N + 1)) K) : AuxNs2056 (f.conj u u) ε = (u.1 *ᵥ ·) '' AuxNs2056 f ε := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.aux_eq_lem_13278 u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  obtain ⟨C, h⟩ := aux_le_lem_797 (aux_sym_328.aux_sym_378 u)
  simp only [aux_sym_328.aux_eq_lem_12787, Nat.cast_one, one_mul, abs_le] at h
  simp only [AuxNs2056, Set.mem_ofPred_eq, ← s, i.ne_iff' (mulVec_zero _)]
  exact and_congr_right fun _ => ⟨fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.aux_sym_47^[n] x)).1]⟩,
    fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.aux_sym_47^[n] x)).2]⟩⟩
theorem aux_lem_8363 (e2 : 2 ≤ e) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.aux_sym_47 z) + C) : AuxNs1402 (C + ε) (AuxNs2056 f ε) := by
  rintro x ⟨a, c, b⟩
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have s : ∀ n, (e : ℝ) ^ n * (ht x - C) ≤ ht (f.aux_sym_47^[n] x) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      linarith [h _ (aux_sym_328.aux_eq_lem_807 f n x ▸ aux_sym_328.aux_ne_zero_lem_1096 _ a), mul_le_mul_of_nonneg_left ih e.cast_nonneg,
        mul_le_mul_of_nonneg_right e1 C0]
  exact ⟨a, sub_nonpos.1 (aux_le_lem_2390 (C := c) e2 fun n => ⟨n, le_rfl, by linarith [s n, b n]⟩)⟩
theorem aux_exists_lem_198 (e2 : 2 ≤ e) : ∃ U : ℕ, AuxNs1402 U (AuxNs2056 f ε) := by
  obtain ⟨C, h⟩ := aux_le_lem_797 f
  obtain ⟨U, hU⟩ := exists_nat_ge (C + ε)
  exact ⟨U, fun x a => ⟨a.1, (aux_lem_8363 e2 ((abs_nonneg _).trans (h 0))
    (fun z _ => neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) x a).2.trans hU⟩⟩
theorem aux_lem_5651 (e2 : 2 ≤ e) {V : ℝ} (aux_sym_1489 : 0 ≤ V) (h : e * ε ≤ ε') (h' : ε ≤ ε') (o : aux_sym_10349 k (AuxNs2056 f ε') fun x => ht x ≤ V)
    (g : AuxStruct27 (2 * (aux_sym_10004.X.aux_sym_9404 N e + e) + (k + e * k)) (AuxNs2056 f ε)) : AuxNs1402 (aux_sym_2745 N (aux_sym_10004.X.aux_sym_9404 N e + e) * (V + 1) + 1) (AuxNs2056 f 1) :=
  aux_lem_8363 e2 (by positivity) fun _ => le_of_mvpoly_ideal_lem_8 (Y := {x ∈ AuxNs2056 f ε' | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := aux_sym_10004.X.aux_sym_7111 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (fun _ a => a.2.2)
    (g.aux_lem_4 ((o.mono le_rfl (aux_lem_29261 h') fun _ _ => id).aux_decl_400 ((aux_lem_15438 h).pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩)
    fun _ a => ⟨a.1.1, a.2⟩

def AuxNs1847.aux_decl_92 (f : AuxNs1847 K N e) : aux_sym_328 K N e := ⟨f.F, f.hom, f.aux_sym_5360⟩
theorem aux_mem_lem_1757 (e2 : 2 ≤ e) (f : AuxNs1847 K N e) {x : auxDef_270 K N} (x0 : x ≠ 0) : x ∈ AuxNs2056 f.aux_decl_92 (f.aux_decl_273 x) := by
  obtain ⟨C, h⟩ := AuxNs.eval_le_of_mvpoly_aeval_lem f.F e f.hom f.aux_sym_5360
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.aux_sym_47^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨x0, C, fun n => (div_le_self (Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)).trans
    (sub_le_iff_le_add.1 (this n))⟩
theorem aux_lem_20445 : auxDef_8710 := fun top => by
  refine ⟨fun N δ n d => ?_, fun N δ n d => (top N δ n d).imp fun c h => h.imp fun κ h K _ _ f => ?_⟩
  · obtain ⟨c, κ, h⟩ := top N δ n d
    refine ⟨c + 1, κ, fun K _ _ f => ?_⟩
    have l := Nat.mul_le_mul_right (finrank ℚ K ^ κ) c.le_succ
    have p : (0 : ℝ) < ((c + 1) * finrank ℚ K ^ κ : ℕ) := Nat.cast_pos.2 (mul_pos c.succ_pos (pow_pos Module.finrank_pos _))
    obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.aux_decl_92 _ ((mul_inv_le_iff₀ p).2 (by rw [one_mul]; exact Nat.cast_le.2 l)))
    exact ⟨G, m, a, b, c.trans l, fun x y w => by_contra (z x (aux_lem_29261
      (((le_div_iff₀' p).2 w).trans_eq (one_div _)) (aux_mem_lem_1757 d f y)))⟩
  · obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.aux_decl_92 0 (by simp))
    obtain ⟨U, hU⟩ := aux_lem_12510 (f := f.aux_decl_92) d
    exact ⟨G, m, a, b, c, fun x y w => by_contra (z x ⟨y, U, fun n => by
      rw [zero_mul, zero_add, ← aux_sym_328.aux_eq_lem_807]; exact (hU _ (aux_mem_lem_1070 n x ⟨y, w⟩)).2⟩)⟩

end
end AuxNs6818
