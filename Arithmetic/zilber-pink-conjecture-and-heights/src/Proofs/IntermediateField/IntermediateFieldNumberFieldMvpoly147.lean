import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly165
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly161
import Proofs.NumberField.NumberFieldMvpolyFinrank40

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
attribute [local irreducible] aux_sym_4729.A
theorem aux_lem_27667 : aux_sym_4729.H.auxDef_11616 := by
  intro aux_sym_10256 aux_sym_5212 cls s1 s2 S D ζ aux_sym_6930 m₀ aux_sym_7755 aux_sym_1814 aux_sym_3389 aux_sym_10448
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  choose m c aux_sym_7848 qc sp using fun t => (show aux_sym_4729.AuxNs2420.AuxNs2056 t by cases t; exacts [s2, s1]) D _ ζ aux_sym_7755.aux_sym_9820 m₀ aux_sym_6930 aux_sym_7755.aux_sym_7755 aux_sym_3389 aux_sym_1814
  choose e aux_sym_8398 he using fun t => aux_sym_4729.AuxNs4961.aux_decl_311 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (aux_sym_7755.up (aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl)) (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_3389) (aux_sym_7848 t) (qc t) (aux_sym_4729.AuxNs4961.aux_sym_7933 aux_sym_10448))
  choose d aux_sym_10135 hd using fun t => aux_sym_3620.aux_sym_1315.ex <| ((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).add (aux_sym_3620.aux_sym_1315.const 1)).add
    ((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).mul ((((aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t)).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow (c t))).mul aux_sym_3620.aux_sym_1315.aux_decl_6).pow (e t)))
  replace aux_sym_10135 : ∀ t, d t ≤ aux_sym_4729.A 340 aux_sym_6930 := fun t => by
    rw [aux_sym_10135]
    have := qc t
    have := aux_sym_8398 t
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := aux_sym_10135 true
    have := aux_sym_10135 false
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun aux_sym_1793 s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((aux_sym_10256 D U y (aux_sym_6671.L.aux_lem_4423 a1)).2.1 N).1 den
  have aux_sym_10678 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have aux_sym_7933 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have aux_sym_5940 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have aux_sym_3199 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := AuxNs334 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (aux_sym_9380 (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, AuxNs3849 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ AuxStruct27 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ aux_sym_9380 (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, aux_sym_1197, n⟩ := aux_sym_5212 k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, aux_sym_1197, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr aux_sym_3199 hk hq
    have hd := hd t P aux_sym_3199
    have aux_sym_4884 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd aux_sym_4884
    have aux_sym_3382 := Nat.mul_le_mul aux_sym_4884 aux_sym_4884
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P aux_sym_3382
    have aux_sym_8753 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos aux_sym_4884 (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have aux_sym_6486 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 aux_sym_4884
    have aux_sym_6643 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := AuxStruct21.aux_lem_504 (W := aux_sym_995 (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
        refine ((he t I x k' y' U N _ v r w aux_sym_8407 (aux_sym_7089 _ aux_sym_8753).1 aux_sym_6691 ⟨a1, a2⟩ pr (aux_sym_3199.trans u1) (aux_sym_5404.trans aux_sym_8753)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (aux_sym_7089 _ aux_sym_8753).2).resolve_left fun h => aux_sym_1793 (aux_lem_9130 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have aux_sym_7858 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end aux_sym_6671.H.U
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
attribute [local irreducible] aux_sym_4729.A
theorem aux_lem_10386 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (S : aux_sym_10109) (D : AuxStruct54) (sz : ∃ c ≤ aux_sym_6930, aux_sym_4729.H.auxDef_7212 S D c) (aux_sym_6549 : ∃ c ≤ aux_sym_6930, aux_sym_4729.H.auxDef_13753 S D c) :
    ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4246 (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', aux_sym_6549⟩ := aux_sym_6549
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := aux_lem_2825 hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have aux_sym_3055 := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have aux_sym_2416 := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans aux_sym_3055) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at aux_sym_3055 aux_sym_2416 u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have aux_sym_8753 : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := aux_exists_lem_182 g.1
  have st : ∀ n : ℕ, (S.C D).AuxNs211 k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact aux_lem_21221 h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine aux_lem_21221 (sz y k₀ _ g.1 ((aux_sym_6549 y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ =>
        no ⟨U, X, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine aux_lem_21221 (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem aux_lem_11014 {D : AuxStruct54} {C : D.AuxNs171} {c c' : ℕ} (h : aux_sym_4729.AuxNs4246 C c) (l : c ≤ c') : aux_sym_4729.AuxNs4246 C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (aux_lem_21221 · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem aux_sym_799 : aux_sym_4729.H.auxDef_5481 := fun S D _ aux_sym_8675 sz aux_sym_6549 => let ⟨_, q, h⟩ := aux_lem_10386 aux_sym_8675 S D sz aux_sym_6549; aux_lem_11014 h q
theorem aux_lem_17594 : aux_sym_4729.H.auxDef_3133 := fun aux_sym_1814 aux_sym_9883 aux_sym_6549 ht S D R i => by
  have aux_sym_8675 := i.aux_sym_9322.aux_sym_7269
  have u : R ≤ aux_sym_4729.A 20 R := aux_sym_4729.AuxNs4961.aux_sym_151 le_rfl
  obtain ⟨ζ, a, z, e, m, b, aux_sym_10448⟩ := aux_sym_9883 D _ R aux_sym_8675 i.r i.cl i.aux_sym_10448
  exact aux_lem_11014 (ht S D (aux_sym_4729.A 380 R) (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_7933 i.sz) (aux_sym_4729.AuxNs4961.aux_decl_311 (aux_sym_6549 S D ζ _ m ⟨i.aux_sym_9322.up u, z, ⟨aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675, i.r.trans u, a, aux_sym_4729.H.aux_lem_25990 i.cl u⟩,
    aux_sym_4729.AuxNs4961.aux_sym_7933 i.aux_sym_2765, aux_sym_4729.AuxNs4961.aux_sym_7933 i.aux_sym_6827, e⟩ (aux_sym_1814 S D) (b.trans u) (aux_sym_4729.AuxNs4961.aux_sym_7933 aux_sym_10448)))) (aux_sym_4729.AuxNs4961.aux_eq_lem_6854.le.trans (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)))
end aux_sym_6671.aux_sym_4730.aux_sym_5800
