module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero42
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Galois.GaloisNumberFieldAlgHom4
public import Proofs.Topology.PrimeFilterDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs39

theorem aux_eq_lem_10842 {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : aux_sym_8728 D N} (h1 : aux_sym_141.AuxNs5544.zmodDef_91 P x = aux_sym_141.AuxNs5544.zmodDef_91 P y)
    (h2 : aux_sym_141.AuxNs5544.aux_decl_1007 P M x = aux_sym_141.AuxNs5544.aux_decl_1007 P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [aux_sym_141.AuxNs5544.zmodDef_91, aux_sym_141.AuxNs5544.aux_decl_1007] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have aux_sym_6804 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have h_step_6418 : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt h_step_6418] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem aux_eq_lem_4691 (E : AuxNs3964 L) {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : aux_sym_9505 E.w.W Z = aux_sym_9505 E.w.W Z' := by
  unfold aux_sym_9505
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem dist_sum_le_of_finset_lem_3 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_le_of_log_card_lem_2 (E : AuxNs3964 L) {S : aux_sym_141.AuxNs5544.AuxNs6424}
    (X : aux_sym_141.AuxNs5544.AuxNs4832 S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (aux_sym_8728 E.w.D S.P × aux_sym_8728 E.w.D (S.aux_sym_11007 j))) ≤ T) :
    dist (aux_sym_9505 E.w.W (X.X' j)) (aux_sym_9505 E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * aux_sym_9833.aux_sym_2300 τ T := by
  have hsplit : aux_sym_9505 E.w.W (X.X' j) =
      aux_sym_9505 E.w.W fun ω => (X.δ j ω, aux_sym_141.AuxNs5544.aux_decl_1007 S.P (S.aux_sym_11007 j) (X.X' j ω)) := by
    apply aux_eq_lem_4691 E
    intro ω ω'
    beta_reduce
    rw [← X.aux_eq_lem_15275 j ω, ← X.aux_eq_lem_15275 j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact aux_eq_lem_10842 (S.aux_eq_lem_5057 j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have h_step_23191 : Loc (X.X' j) := by
    refine (X.aux_lem_18355 (j + 1) (by omega)).1.aux_decl_1006 ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have h_step_10613 : Loc fun ω => (X.δ j ω, aux_sym_141.AuxNs5544.aux_decl_1007 S.P (S.aux_sym_11007 j) (X.X' j ω)) := by
    refine h_step_23191.aux_decl_1006 ?_
    intro ω ω' e
    beta_reduce
    rw [← X.aux_eq_lem_15275 j ω, ← X.aux_eq_lem_15275 j ω', e]
  have h_step_31942 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.aux_sym_4795.1.aux_decl_1006 ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have h_step_12701 : Loc (X.H j) := by
    refine (h_step_31942.aux_decl_1006 X.aux_lem_31658).aux_decl_1006 ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have h_step_29367 : Loc (X.δ j) := by
    refine h_step_23191.aux_decl_1006 ?_
    intro ω ω' e
    rw [← X.aux_eq_lem_15275 j ω, ← X.aux_eq_lem_15275 j ω', e]
  have h_step_38632 : Loc fun ω => (X.δ j ω, X.H j ω) := h_step_29367.aux_sym_352 h_step_12701
  have hpr : aux_sym_297 (fun ω => (X.δ j ω, aux_sym_141.AuxNs5544.aux_decl_1007 S.P (S.aux_sym_11007 j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, aux_sym_141.AuxNs5544.aux_decl_1007 S.P (S.aux_sym_11007 j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => aux_sym_141.AuxNs5544.aux_decl_1007 S.P (S.aux_sym_11007 j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.card_le_lem_55 j hj).trans hτ
  rw [hsplit]
  exact dist_le_of_log_card_lem_3 E.w.W h_step_10613 h_step_38632 hpr hτ2 hT

end MeasureGaloisNs39

open MeasureGaloisNs39 in
theorem aux_sym_2300 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 F.finsetDef_305) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := AuxNs4305.AuxNs6825.dist_eq_zero_lem_8 (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hB : aux_sym_2804 F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hcR : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h_step_45884 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_5477 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo := E.aux_sym_7415.1.2.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_45884
  have h_step_49283 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := h_step_49283
      _ ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := h_step_5477
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold AuxNs3964.Υ AuxNs3964.P
    push_cast
    exact E.fld_1571
  have h_step_51132 : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have h_step_25930 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have h_step_42762 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_step_1054).trans (by linarith)
  have h_step_32110 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_step_44532 : (100 : ℝ) ≤ E.Z ^ (k + 5) := aux_sym_5944.trans (le_self_pow₀ aux_sym_1266 (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (h_step_44532.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have h_step_26612 : aux_sym_9833.aux_sym_2300 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs34.aux_le_lem_4853 h_step_44532 (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (aux_sym_9505 E.w.W (F.X.X' j)) (aux_sym_9505 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * aux_sym_9833.aux_sym_2300 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have h_step_39101 : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine dist_le_of_log_card_lem_2 E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold aux_sym_141.AuxNs5544.AuxNs6424.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.aux_sym_3030 := Nat.mul_le_mul_left _ F.fld_2561
          _ ≤ F.S.N F.r := F.aux_sym_2393
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have h_step_7190 : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have aux_sym_4786 : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ h_step_7190]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (aux_sym_8728 E.w.D F.S.P × aux_sym_8728 E.w.D (F.S.aux_sym_11007 j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.aux_eq_lem_5057 j, mul_pow]
      have h_step_20634 : F.S.N j ≤ E.top := by
        rcases (F.side j h_step_39101.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have h_step_7190 : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have h_step_8977 : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log h_step_7190 (by exact_mod_cast h_step_20634)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold AuxNs3964.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left h_step_8977 (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil h_step_42762 (mul_nonneg (Nat.cast_nonneg _) h_step_32110) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left h_step_55398 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ aux_sym_1266
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ aux_sym_1266 (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.fld_1136 j) (mul_pos hβ h_step_1054).le
  have aux_sym_706 : 0 ≤ 2 * aux_sym_9833.aux_sym_2300 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.finsetDef_305 (finsetDef_164 F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * aux_sym_9833.aux_sym_2300 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold AuxNs1635.finsetDef_305 finsetDef_164
    refine (dist_sum_le_of_finset_lem_3 _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have aux_sym_8433 : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * aux_sym_9833.aux_sym_2300 ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) aux_sym_706 (mul_pos hβ h_step_1054).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_8433
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.fld_2145
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ h_step_1054).le
    positivity
  have hD : dist F.finsetDef_305 (finsetDef_164 F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (aux_sym_8433.trans (mul_le_mul_of_nonneg_right hr hx0))
  have h_step_38342 : E.S.b F.B (E.S.aux_sym_344 F.finsetDef_305) - E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F)) ≤
      dist F.B F.B * aux_sym_2804 F.finsetDef_305 + aux_sym_2804 F.B * dist F.finsetDef_305 (finsetDef_164 F) :=
    E.S.aux_sym_195.dist_le_lem_138 F.B F.B F.finsetDef_305 (finsetDef_164 F)
  rw [dist_self, zero_mul, zero_add] at h_step_38342
  have h_step_2030 : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have h_step_45489 : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ h_step_45489]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have aux_sym_4717 : aux_sym_2804 F.B * dist F.finsetDef_305 (finsetDef_164 F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc aux_sym_2804 F.B * dist F.finsetDef_305 (finsetDef_164 F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg h_step_1054.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_step_2030 hβ.le
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6460

end
