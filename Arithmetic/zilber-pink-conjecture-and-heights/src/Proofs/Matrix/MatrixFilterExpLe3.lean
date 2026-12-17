module

public import Proofs.Topology.EventuallyFilterLogLe5
public import Proofs.Topology.EventuallyFilterExp5
public import Proofs.Topology.FilterFinsetSum4
public import Proofs.Euclidean.EuclideanFilterDist4
import Proofs.Topology.TendstoEventuallyFilter6
import Proofs.Matrix.MatrixFinsetCard12

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051 AuxNs2925

private theorem aux_le_lem_3520 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : AuxStruct18 Λ} (hF : F.IsMonotoneForDyadicRestriction)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : AuxNs3436 AuxNs5159.aux_decl_103 S (aux_sym_6806 (aux_sym_9569 a T₁) (aux_sym_9569 β T₂))) :
    F.val (aux_sym_2072 S id) ≤ a * F.val (aux_sym_2072 T₁ id) + β * F.val (aux_sym_2072 T₂ id) := by
  refine (AuxStruct18.AuxNs462.le' hF ((h₁.1.aux_sym_9569 a).aux_sym_6806 (h₂.1.aux_sym_9569 β))
    (aux_ne_zero_lem_132 (aux_sym_9249 h₁.2 a) (aux_sym_9249 h₂.2 β)) h id).trans ?_
  exact (F.aux_sym_351 _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem log_card_le_lem_64 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (aux_sym_7379 → Q) → ℚ} (hL : AuxStruct11 L e b)
    (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : logCardSumDef_5 ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : aux_sym_10202 ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.IsMonotoneForDyadicRestriction)
    (hc₁ : ∀ D : (aux_sym_7379 → Q) → ℚ,
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_89 m D) id) ≤ F.val (aux_sym_2072 D euclideanDef_4) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_sym_156 (finsetDef_94 m) distDef_15 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (aux_sym_2072 (L 0) euclideanDef_4) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, h_step_44711, hD0, h_step_38058⟩ := aux_lem_16274 (L 0)
  have h₁ : Integral (aux_decl_89 m D) ∧ aux_decl_89 m D ≠ 0 := ⟨aux_lem_16392 h_step_44711, aux_ne_zero_lem_213 hm hD0⟩
  have h := aux_le_lem_3520 (AuxStruct18.AuxNs462.aux_sym_254 hF auxDef_4567) h₁
    ⟨aux_sym_8192, aux_ne_zero_lem_617 (aux_nonempty_lem_30 hm)⟩ (aux_lem_700 hL h_step_1806
      (fun _ _ hh p G => log_card_le_lem_41 hb hm hh hε hu L (fun G y => (h_step_38058 _ G y).ge) p G) h₁
      ⟨aux_sym_8192, aux_ne_zero_lem_617 (aux_nonempty_lem_30 hm)⟩ hε hm hβ)
  have h0 := log_card_le_lem_2 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [h_step_38058])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem log_card_le_lem_30 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsMonotoneForDyadicRestriction →
      ∀ (D : (aux_sym_7379 → Q) → ℚ) (Z : (aux_sym_7379 → Q) → ℤ),
      (∀ z, |(aux_sym_4875 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (aux_sym_2072 D euclideanDef_4) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_step_18030⟩ := ((eventually_filter_le_lem_108 hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := aux_lem_455 hm
  have hr := aux_sym_9895 (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈aux_sym_10202 ε' m q (ρ + 2) + 1⌉₊
  have h_step_6493 : (β : ℝ) ≤ aux_sym_10202 ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ aux_sym_10202 ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have h_step_21208 : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have h_step_36346 : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le h_step_36346)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := card_lem_144 h_step_21208 hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_step_36346 (Nat.le_ceil K))
  have hV := log_card_le_lem_64 (ρ := ρ) (β := β) hS (aux_le_lem_1310 (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [aux_sym_2772, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 h_step_18030)
  set L := Real.log (Fintype.card Q)
  have h_step_14704 : 0 ≤ L := Real.log_natCast_nonneg _
  have h_step_42554 : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have h_step_48468 := mul_le_mul_of_nonneg_right h_step_6493 h_step_14704
  unfold aux_sym_10202 at h_step_48468
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) h_step_14704, mul_nonneg hε.le h_step_14704]

end aux_sym_4249
