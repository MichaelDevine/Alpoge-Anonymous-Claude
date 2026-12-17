module

public import Proofs.Topology.EventuallyFilterLogLe
public import Proofs.Topology.TendstoEventuallyFilter
public import Proofs.Topology.FilterFinsetSum
public import Proofs.Euclidean.EuclideanFilterDist2
import Proofs.Topology.TendstoEventuallyFilter3
import Proofs.Matrix.MatrixFinsetCard3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051 AuxNs2925

private theorem aux_le_lem_3520 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : AuxStruct18 Λ} (hF : F.IsMonotoneForDyadicRestriction) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : AuxNs3436 AuxNs5159.aux_decl_103 S (aux_sym_6806 (aux_sym_9569 a T₁) (aux_sym_9569 β T₂))) :
    F.val (aux_sym_2072 S id) ≤ a * F.val (aux_sym_2072 T₁ id) + β * F.val (aux_sym_2072 T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (AuxStruct18.AuxNs462.le' hF ((h₁.1.aux_sym_9569 _).aux_sym_6806 (h₂.1.aux_sym_9569 _)) (aux_ne_zero_lem_132 (aux_sym_9249 h₁.2 _) (aux_sym_9249 h₂.2 _)) h id).trans
    (F.aux_sym_351 ..)

private theorem log_card_le_lem_64 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (aux_sym_7379 → Q) → ℚ} (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : logCardSumDef_5 ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : aux_sym_10202 ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.IsMonotoneForDyadicRestriction)
    (hc₁ : ∀ D : (aux_sym_7379 → Q) → ℚ, (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_decl_89 m D) id) ≤ F.val (aux_sym_2072 D euclideanDef_4) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.aux_sym_254 auxDef_4567).val (aux_sym_2072 (aux_sym_156 (finsetDef_94 m) distDef_15 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (aux_sym_2072 (L 0) euclideanDef_4) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := aux_lem_16274 (L 0)
  have h₁ : Integral (aux_decl_89 m D) ∧ aux_decl_89 m D ≠ 0 := ⟨aux_lem_16392 hint, aux_ne_zero_lem_213 hm hD0⟩
  have h₂ := And.intro (aux_sym_8192 (E := finsetDef_94 m) (len := distDef_15) (ρ := Real.log (Fintype.card Q)))
    (aux_ne_zero_lem_617 (len := distDef_15) (ρ := Real.log (Fintype.card Q)) (aux_nonempty_lem_30 hm))
  have hle := aux_lem_700 hL h_step_1806 (fun h k hh => log_card_le_lem_41 hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have aux_sym_1515 := aux_le_lem_3520 (F := F.aux_sym_254 auxDef_4567) (AuxStruct18.AuxNs462.aux_sym_254 hF auxDef_4567) h₁ h₂ hle
  have aux_sym_8976 := log_card_le_lem_2 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at aux_sym_8976
  push_cast at *
  linarith

theorem log_card_le_lem_30 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsMonotoneForDyadicRestriction → ∀ (D : (aux_sym_7379 → Q) → ℚ) (Z : (aux_sym_7379 → Q) → ℤ),
      (∀ z, |(aux_sym_4875 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (aux_sym_2072 D euclideanDef_4) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_step_12596⟩ := ((eventually_filter_le_lem_108 hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := aux_lem_455 hm
  set β := ⌈aux_sym_10202 ε' m q (ρ + 2) + 1⌉₊
  have aux_sym_5417 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((aux_sym_5417.eventually_ge_atTop (Real.log 2 / ε')).and (aux_sym_5417.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, h_step_43767, hconst⟩ := hq₀ _ hQ
  have h_step_21208 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans h_step_21208) (Nat.le_ceil K)
  have key := log_card_le_lem_64 (card_lem_144 h_step_21208 hE hD') (aux_le_lem_1310 (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 h_step_43767) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have aux_sym_8433 : F.val (aux_sym_2072 (aux_sym_2772 D Z 0) euclideanDef_4) = F.val (aux_sym_2072 D euclideanDef_4) := F.smul two_ne_zero D euclideanDef_4
  have h_step_37774 : aux_sym_10202 ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [aux_sym_10202, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ aux_sym_10202 ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (aux_sym_9895 hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [aux_sym_8433, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 h_step_12596) hu
  rw [h_step_37774] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end aux_sym_4249
