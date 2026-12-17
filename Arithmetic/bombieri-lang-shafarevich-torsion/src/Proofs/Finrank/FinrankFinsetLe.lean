import Proofs.General.AuxLeLemmas33
import Proofs.NumberField.NumberFieldTendstoNhdsEq
import Proofs.NumberField.NumberFieldMvpolyFinrankEqZero
set_option autoImplicit false

namespace AuxNs6005.Z
open AuxNs3482 AuxNs3482.C Function
attribute [local irreducible] aux_sym_8248 W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem aux_lem_11896 (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def aux_sym_5701 (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem aux_sym_5701.comp (h : aux_sym_5701 i c f) (h' : aux_sym_5701 i c' g) : aux_sym_5701 i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem aux_le_lem_3308 (h : 3 ≤ i) (k x : ℕ) : aux_sym_8248 k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [aux_sym_8248]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', aux_eq_lem_13993]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := aux_sym_8248 k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem aux_lem_1771 (h : 3 ≤ i) (k : ℕ) : aux_sym_5701 i (k + 6) (T k) := fun x => by
  have b : aux_sym_6058 (aux_sym_8248 5 x) := le_trans (by simp [aux_sym_8248]) (aux_lem_19385 5 x.zero_le)
  rw [T]
  exact ((aux_lem_19385 k ((Le.add (j := 0) (Le.aux_decl_256 (aux_le_lem_8309 5 x)) (Le.aux_lem_283 le_rfl) b).trans_eq (aux_eq_lem_8616 _ _ _))).trans_eq (aux_eq_lem_8616 _ _ _)).trans
    (aux_le_lem_3308 h _ _)
theorem aux_sym_5701.aux_sym_333 (h : aux_sym_5701 i c f) (aux_sym_5959 : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : aux_sym_5701 (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((aux_lem_28344 (ack_mono_right i) h _ x).trans ((aux_lem_11896 _ _ _).trans (ack_mono_right _ (aux_decl_769 2 k ((Le.aux_decl_256 (aux_le_lem_4708 _ _)).add
    ((Le.aux_lem_283 hc).mul (Le.aux_decl_256 le_rfl))))))).trans (aux_sym_5701.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (aux_lem_1771 (by omega) (k + 2)) x)
theorem aux_lem_2305 : aux_sym_5701 4 17 W := fun x => by
  rw [W]
  exact ((aux_le_lem_3308 le_rfl _ _).trans ((aux_lem_11896 _ _ _).trans (ack_mono_right _ (aux_decl_769 1 9 (Le.add Le.aux_sym_373 (Le.aux_decl_256 le_rfl)))))).trans
    (aux_sym_5701.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (aux_lem_1771 (by omega) 10) x)
theorem aux_le_lem_7597 (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((aux_lem_1771 le_rfl k x).trans (aux_lem_11896 _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem aux_sym_373 {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((auxDef_268 aux_sym_5807)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : aux_sym_5701 5 _ (auxDef_268 aux_sym_5807) := (aux_lem_1771 (by omega) 12).comp ((aux_lem_2305.aux_sym_333 (by omega) 110).comp (aux_lem_1771 (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (aux_decl_769 4 0 ((((Le.aux_decl_256 (aux_sym_8093 0)).add Le.aux_sym_373).mul (Le.aux_decl_256 (aux_sym_8093 0))).pow (Le.aux_decl_256 (aux_sym_8093 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((aux_decl_769 1 9 ((Le.aux_decl_256 le_rfl).add Le.aux_sym_373) le_rfl).trans (aux_le_lem_7597 _ _)).trans (ack_mono_right _ (((aux_lem_28344 (ack_mono_right 5) b _ _).trans
    (aux_lem_11896 _ _ _)).trans (ack_mono_right _ (((aux_decl_769 3 4 ((((Le.aux_decl_256 hM).add (Le.aux_decl_256 (aux_sym_8093 4))).add (Le.aux_decl_256 (aux_sym_8093 4))).add
      (Le.mul Le.aux_sym_373 ((Le.aux_decl_256 hM).add Le.aux_sym_373))) le_rfl).trans (aux_le_lem_7597 _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open AuxNs4500.aux_sym_22 AuxNs5267.S in
theorem top : auxDef_6280 := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := number_field_mvpoly_eq_zero_lem (k := AuxNs.aux_sym_7787) N (Module.finrank ℚ K)
  have b := aux_sym_373 two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((auxDef_268 aux_sym_5807)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.aux_sym_5360 rfl aux_sym_10583.aux_decl_372 _
    Height.logHeight_nonneg (fun e L hL => by
      choose P aux_sym_918 aux_sym_3199 using hL
      refine (AuxNs4500.aux_decl_70 P aux_sym_918).imp fun C hC x => ?_
      rw [show L (AuxNs5267.aux_sym_22.aux_sym_4751 fun s j => e s (x j)) = _ from funext fun t => (aux_sym_3199 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((sum_le_lem_290 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => finrank_eq_of_alg_hom_lem_3 (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := aux_decl_336 two f x.rep
      refine AuxNs4500.aux_sym_10453.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red aux_sym_5807 (fun _ _ h => aux_le_lem_3138 (aux_le_lem_5015 le_rfl h) h) (fun k => aux_le_lem_3138 (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open AuxNs5267.S in
theorem aux_sym_250 (h : aux_sym_270) : auxDef_122 := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.aux_decl_273 e
  rw [aux_eq_lem_1517 f _ (left_ne_zero_of_smul (e.symm.trans_ne (aux_ne_zero_lem_910 f x.rep_nonzero n))), aux_eq_lem_2147 f two, aux_eq_lem_2147 f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open AuxNs5267.S in
theorem aux_sym_10411 (h : aux_sym_270) : AuxNs4035 := fun N δ two K _ _ f x x0 aux_sym_10535 => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (aux_ne_zero_lem_910 f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => aux_sym_10535 ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (aux_ne_zero_lem_910 f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, aux_eq_lem_1517 f _ c.ne_zero, aux_eq_lem_2147 f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end AuxNs6005.Z
