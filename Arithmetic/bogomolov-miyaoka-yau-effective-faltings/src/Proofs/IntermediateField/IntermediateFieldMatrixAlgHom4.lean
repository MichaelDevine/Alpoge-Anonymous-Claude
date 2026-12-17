import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMatrixNeZero2
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEqZero3
import Proofs.IntermediateField.IntermediateFieldValuationMatrix22
import Proofs.IntermediateField.IntermediateFieldValuationFinrank9

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs18.AuxNs58 AuxNs897

theorem aux_sym_5790 : auxDef_10057 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ω hω
  have key : ∀ β ∈ P, ∃ a m : ℕ, 0 < a ∧ a ≤ m ∧ ω ≠ 0 ∧ b.1 ω ^ m = M.v (S.aux_sym_2786 β).1 (M.par β) ^ a := fun β h => by
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 (hP.sub h)
    obtain ⟨h1, h2⟩ := hω β h
    replace h2 := h2 (hP.sub h)
    rw [show M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 c by
      rw [← hM.ext (S.aux_sym_2786 β).1, ← hc, map_mul, aux_eq_lem_2278 hM.pre, mul_one]] at h2 ⊢
    have p1 : (0 : ℝ) < b.1 c := by simpa [pos_iff_ne_zero] using c0
    have p2 : (b.1 c : ℝ) < b.1 ω := h2
    obtain ⟨q, hq⟩ := aux_sym_9516.aux_eq_lem_9099 (o.k.aux_sym_5298 hB) b ω
    obtain ⟨q', hq'⟩ := aux_sym_9516.aux_eq_lem_9099 (o.k.aux_sym_5298 hB) b c
    rw [aux_sym_6360] at hq hq'
    have q0 : 0 < q := by
      have := Real.log_neg (p1.trans p2) (show (b.1 ω : ℝ) < 1 from h1)
      exact_mod_cast (show (0 : ℝ) < q by linarith)
    have aux_sym_1323 : q < q' := by exact_mod_cast (show (q : ℝ) < q' by linarith [Real.log_lt_log p1 p2])
    have aux_sym_6612 := div_pos q0 (q0.trans aux_sym_1323)
    have e : (((q / q').num.toNat : ℕ) : ℚ) = (q / q').den * (q / q') := by
      rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.2 aux_sym_6612).le]
    refine ⟨(q / q').num.toNat, (q / q').den, by simpa using aux_sym_6612, ?_, fun h0 => by simp [h0] at h2,
      NNReal.coe_injective (Real.log_injOn_pos (pow_pos (p1.trans p2) _) (pow_pos p1 _) ?_)⟩
    · have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℚ) (q / q').den) ((div_le_one (q0.trans aux_sym_1323)).2 aux_sym_1323.le)
      exact_mod_cast e ▸ this
    · have e' : (((q / q').num.toNat : ℕ) : ℝ) * q' = (q / q').den * q := by
        exact_mod_cast by rw [e, mul_assoc, div_mul_cancel₀ _ (q0.trans aux_sym_1323).ne']
      simp only [NNReal.coe_pow, Real.log_pow]
      rw [← hq, ← hq'] at e'
      linarith
  choose! a m a0 am h using key
  refine ⟨∏ β ∈ P, m β, Finset.prod_pos fun β hβ => (a0 β hβ).trans_le (am β hβ), fun N hN hd => ?_⟩
  choose! e he using fun β (hβ : β ∈ P) => (Finset.dvd_prod_of_mem m hβ).trans hd
  have one : ∀ β ∈ P, 1 ≤ a β * e β ∧ a β * e β ≤ N := fun β hβ =>
    ⟨mul_pos (a0 β hβ) (Nat.pos_of_mul_pos_left (he β hβ ▸ hN)), (Nat.mul_le_mul_right _ (am β hβ)).trans (he β hβ).ge⟩
  refine ⟨fun β => if β ∈ P then a β * e β else if S.aux_sym_2786 β ∈ P then a (S.aux_sym_2786 β) * e (S.aux_sym_2786 β) else 1,
    fun β => ?_, fun β => ?_, fun β hβ => ⟨(h β hβ).1, by rw [if_pos hβ, pow_mul, ← (h β hβ).2, ← pow_mul, ← he β hβ]⟩⟩
  · have := AuxNs3227.aux_decl_391 o.k hB hM hP β
    rw [S.aux_sym_5386]
    split_ifs <;> tauto
  · split_ifs with h1 h2
    exacts [one _ h1, one _ h2, ⟨le_rfl, hN⟩]

theorem aux_sym_9781 : auxDef_3899 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA ω N k hk
  have pre := hP.model.pre
  have aux_sym_6643 : ∀ β ∈ P, w (io β) ≠ 0 := fun β h e => by
    obtain ⟨c, c0, -, hc⟩ := (pre.par β).2.2 (hP.sub h)
    exact c0 ((algebraMap Ω F).injective (by rw [← hc, hA.width β h, e]))
  refine ⟨fun j => if ∃ β ∈ P, io β = j then ω / w j else 1, fun β h => ?_, fun j h => if_neg fun ⟨β, h1, h2⟩ =>
    h β h1 h2, fun j => ?_⟩
  · rw [if_pos ⟨β, h, rfl⟩, hA.width β h, Algebra.smul_def, ← map_mul, div_mul_cancel₀ _ (aux_sym_6643 β h)]
  split_ifs with h
  · obtain ⟨β, h, rfl⟩ := h
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 (by simpa using aux_sym_6643 β h)), ← pre.ext (S.aux_sym_2786 β).1, ← hA.width β h, map_mul,
      aux_eq_lem_2278 pre, mul_one, ← pow_le_pow_iff_left₀ zero_le zero_le (show N ≠ 0 by have := hk.one β; omega),
      (hk.pow β h).2]
    exact pow_le_pow_of_le_one zero_le (pre.par β).1.2.2 (hk.one β).2
  · simp

theorem aux_sym_6380 : auxDef_8024 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP N G k hN hG ho hk
  obtain ⟨m0, mul⟩ := o.aux_sym_3262.mul L Ω F t hB X b S M hM.pre
  obtain ⟨g1, g2, aux_sym_8244⟩ := (mul G hG.aux_sym_1281).1 N
  rw [zpow_natCast] at g1 g2 aux_sym_8244
  have d0 := (o.twist L Ω F t hB hg X b S M hM P hP).1
  have aux_sym_10678 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have aux_sym_7269 : ∀ i, S.d i + 2 + N * S.val i < auxDef_3817 M (G ^ N) i := fun i => by
    rw [(aux_sym_8244 i).2.1]
    nlinarith [hG.deg i, d0 i]
  refine ⟨⟨g1, by rw [g2, hG.aux_sym_6598, natCast_zsmul, mul_smul], fun i => by
    nlinarith [aux_sym_7269 i, Int.natCast_nonneg (S.val i)]⟩, fun ε hε q hq => ?_⟩
  have : ∀ n : ℕ, AuxStruct59 M (fun β => G β ^ N * q β ^ min n (k β)) ∧
      ∀ i, auxDef_3817 M (G ^ N) i - n * S.val i ≤ auxDef_3817 M (fun β => G β ^ N * q β ^ min n (k β)) i := fun n => by
    induction n with
    | zero => simpa using ⟨g1, fun _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨aux_sym_7635, aux_sym_4725⟩ := o.ideal L Ω F t hB X b S M hM.pre (P.filter fun β => n < k β)
        ((Finset.filter_subset _ _).trans hP.sub) ε hε (aux_decl_323 M _ ε) fun _ => rfl
      obtain ⟨aux_sym_7167, -, aux_sym_4350⟩ := (mul _ ih.1).2.1 _ aux_sym_7635
      rw [show (fun β => G β ^ N * q β ^ min (n + 1) (k β)) = (fun β => G β ^ N * q β ^ min n (k β)) *
        aux_decl_323 M (P.filter fun β => n < k β) ε from funext fun β => ?_]
      · refine ⟨aux_sym_7167, fun i => ?_⟩
        rw [(aux_sym_4350 i).2.1]
        push_cast
        linarith [ih.2 i, aux_sym_4725 i]
      · simp only [Pi.mul_apply, aux_decl_323, Finset.mem_filter, ho]
        by_cases h : n < k β
        · simp only [h, and_true, ← hq, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), pow_succ, mul_assoc]
        · simp [h, min_eq_right (not_lt.1 h), min_eq_right ((not_lt.1 h).trans n.le_succ)]
  obtain ⟨h1, h2⟩ := this N
  simp only [min_eq_right (hk _)] at h1 h2
  exact ⟨h1, fun i => by linarith [aux_sym_7269 i, h2 i]⟩

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
