import Proofs.Norm.AlgHomNormEq

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_190
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

theorem aux_le_lem_6293 (C : aux_sym_190 K t) {ev aux_sym_7117 aux_sym_2730 h_step_25357 : A} (aux_sym_3836 : aux_sym_10149 ev) (aux_sym_4629 : aux_sym_10149 aux_sym_7117) (aux_sym_3549 : aux_sym_10149 aux_sym_2730) (h_step_25497 : aux_sym_10149 h_step_25357) {m : ℝ}
    (v0 : ev ≠ 0) (hj : aux_sym_6 aux_sym_7117 ≤ aux_sym_6 ev) (hm : 0 ≤ m)
    (hA : aux_sym_6 ((C.z - 1) ^ 2 + aux_sym_7117 * (C.z - 1) - (ev * (1 + T)) ^ 2) < aux_sym_6 ev ^ 2)
    (hB : aux_sym_6 ((C.x - T) ^ 2 + aux_sym_7117 * (C.x - T) * T - (ev * (1 + T)) ^ 2) < aux_sym_6 ev ^ 2)
    (h12 : aux_sym_6 (T * C.x' - C.x * C.t' - aux_sym_2730 * C.x * T) ≤ m)
    (aux_sym_4030 : aux_sym_6 (C.z' - h_step_25357 * C.z) ≤ m) :
    ∃ γ, aux_sym_10149 γ ∧ aux_sym_6 (C.p - (γ + aux_sym_2730 - h_step_25357) * C.x * C.z) ≤ m / aux_sym_6 ev := by
  have vp : 0 < aux_sym_6 ev := aux_sym_10510 v0
  have hT : ∀ (R : aux_sym_22 K t) v, R.ρ v T ≠ 0 := fun R v e => R.aux_sym_2812 v (by rw [e]; exact (R.G v).C.zero_mem)
  have aux_sym_5848 : aux_sym_6 ((ev * (1 + T)) ^ 2) ≤ aux_sym_6 ev ^ 2 := by
    rw [aux_lem_21375]; exact pow_le_pow_left₀ (aux_sym_3290 _) (aux_le_lem_6500 _ _) 2
  have aux_sym_5889 := C.aux_sym_5889
  have aux_sym_9587 := C.aux_sym_9587
  have aux_sym_7356 : aux_sym_4202 1 (C.z - 1) := by gg
  have gs' : aux_sym_4202 1 (C.x - T) := by gg
  obtain ⟨S, aux_sym_5370, -, aux_sym_3946⟩ := aux_sym_3836.aux_sym_148 (aux_le_lem_3943 hj aux_sym_5848 hA (aux_sym_3290 _))
  obtain ⟨S', h_step_29712, -, h_step_28293⟩ := aux_sym_3836.aux_sym_148 (aux_le_lem_3943 (f := C.x - T) (c := aux_sym_7117 * T) (w := (ev * (1 + T)) ^ 2)
    ((aux_le_lem_6500 _ _).trans hj) aux_sym_5848 ((congrArg aux_sym_6 (by ring)).trans_lt hB) (aux_sym_3290 _))
  obtain ⟨J, h_step_38518, aux_sym_2291, -⟩ := aux_sym_3836.aux_sym_148 hj
  have aux_sym_2291 := aux_sym_2291 aux_sym_4629
  have h_step_8575 := aux_sym_3946 1 aux_sym_7356
  have h_step_8162 := h_step_28293 1 gs'
  have c1 : aux_sym_6 (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (aux_sym_3836.pow 2).aux_sym_9148 (by
    rw [aux_lem_21375]; refine (congrArg aux_sym_6 ?_).trans_lt hA; rw [aux_sym_5370, h_step_38518]; ring)
  have c2 : aux_sym_6 (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (aux_sym_3836.pow 2).aux_sym_9148 (by
    rw [aux_lem_21375]; refine (congrArg aux_sym_6 ?_).trans_lt hB; rw [h_step_29712, h_step_38518]; ring)
  have gt' := C.gt'
  obtain ⟨γ, h_step_16219, -, h_step_45595⟩ := C.aux_ne_zero_lem_141 (k := 2) (f := T) (g := C.t') (aux_sym_4202.mono aux_sym_4202.aux_decl_268 (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have aux_sym_883 : aux_sym_4202 2 Q := by rw [hQ]; gg
  have h_step_43384 : T * (C.x' - (γ + aux_sym_2730) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - aux_sym_2730 * C.x * T) := by
    linear_combination (-C.x) * hQ
  have h_step_38355 : (C.z * C.t' - T * C.z') - (γ - h_step_25357) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - h_step_25357 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : aux_sym_6 Q * aux_sym_6 ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, h_step_18009, h_step_3272⟩ := aux_sym_4817 Q
    have aux_sym_9284 : 0 < aux_sym_6 Q := by nlinarith [aux_sym_3290 Q]
    have h_step_10996 : c0 ≠ 0 := aux_ne_zero_lem_888 (by rw [h_step_3272]; exact aux_sym_9284)
    obtain ⟨q, aux_sym_2439, -, aux_sym_5088⟩ := h_step_18009.aux_sym_148 h_step_3272.ge
    have h_step_18537 := aux_sym_5088 2 aux_sym_883
    have aux_sym_8639 : aux_sym_6 q = 1 := by
      have h := h_step_18009.aux_lem_30898 q
      rw [← aux_sym_2439, h_step_3272] at h
      exact mul_left_cancel₀ aux_sym_9284.ne' (h.symm.trans (mul_one _).symm)
    have aux_sym_3453 : aux_sym_10149 (c0 * ev) := h_step_18009.mul aux_sym_3836
    have h_step_8156 : aux_sym_6 (c0 * ev) = aux_sym_6 Q * aux_sym_6 ev := by rw [h_step_18009.aux_lem_30898, h_step_3272]
    have h_step_15801 : m < aux_sym_6 (c0 * ev) := by rw [h_step_8156]; exact hN
    have aux_sym_5159 := C.aux_sym_5159
    have h_step_27899 : aux_sym_4202 2 ((C.z * C.t' - T * C.z') - (γ - h_step_25357) * T * C.z - Q) := by gg
    have h_step_45750 : aux_sym_6 ((C.z * C.t' - T * C.z') - (γ - h_step_25357) * T * C.z - Q) ≤ aux_sym_6 (c0 * ev) := by
      rw [h_step_38355, aux_sym_5370, aux_sym_2439]
      exact aux_le_lem_8268 ((congrArg aux_sym_6 (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (aux_le_lem_6500 _ _))
        ((aux_le_lem_6008 _ _).trans (aux_sym_4030.trans h_step_15801.le))
    obtain ⟨e', ee', -, ge'⟩ := aux_sym_3453.aux_sym_148 h_step_45750
    have h_step_24069 := ge' 2 h_step_27899
    have r1 : aux_sym_6 (e' - S * q) < 1 := aux_sym_3453.aux_sym_9148 ((congrArg aux_sym_6 (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - h_step_25357 * C.z)) by linear_combination h_step_38355 - ee' + Q * aux_sym_5370 + ev * S * aux_sym_2439)).trans_lt
      (by rw [aux_eq_lem_9090]; exact ((aux_le_lem_6008 _ _).trans aux_sym_4030).trans_lt h_step_15801))
    have aux_sym_423 := C.aux_sym_423
    have aux_sym_3303 : aux_sym_4202 2 (C.x' - (γ + aux_sym_2730) * C.x - Q) := by gg
    have aux_sym_2622 : aux_sym_6 (C.x' - (γ + aux_sym_2730) * C.x - Q) ≤ aux_sym_6 (c0 * ev) := by
      rw [← C.aux_decl_445 hT, h_step_43384, h_step_29712, aux_sym_2439]
      exact aux_lem_11114 ((congrArg aux_sym_6 (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (aux_le_lem_6500 _ _))
        (h12.trans h_step_15801.le)
    obtain ⟨e, aux_sym_2758, -, ge⟩ := aux_sym_3453.aux_sym_148 aux_sym_2622
    have h_step_37291 := ge 2 aux_sym_3303
    have r2 : aux_sym_6 (T * e - S' * q) < 1 := aux_sym_3453.aux_sym_9148 ((congrArg aux_sym_6 (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - aux_sym_2730 * C.x * T by linear_combination (-T) * aux_sym_2758 + h_step_43384 + Q * h_step_29712 + ev * S' * aux_sym_2439)).trans_lt
      (h12.trans_lt h_step_15801))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have aux_sym_10449 : aux_sym_4202 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, aux_sym_2141, hq, h_step_26305, he, aux_sym_7719, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨h_step_18537, aux_sym_10449, h_step_37291, h_step_24069, h_step_8575, h_step_8162⟩
    have hq : R.aux_sym_8606 2 fun x => R.ρ x q := hq
    have h_step_26305 : R.aux_sym_8606 3 fun x => R.ρ x w := h_step_26305
    have he : R.aux_sym_8606 2 fun x => R.ρ x e := he
    have aux_sym_7719 : R.aux_sym_8606 2 fun x => R.ρ x e' := aux_sym_7719
    have hS : R.aux_sym_8606 1 fun x => R.ρ x S := hS
    have hS' : R.aux_sym_8606 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have aux_sym_6438 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 aux_sym_6438
      exact AuxStruct114.aux_eq_lem_4118 (R.aux_sym_2812 x) (aux_sym_22.aux_sym_135 aux_sym_2291 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (aux_sym_7719.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 aux_sym_6438)
    choose κ h_step_7316 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have aux_sym_6438 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 aux_sym_6438
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * aux_sym_6438 + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := aux_sym_22.aux_eq_lem_1409 (j := 2) (k := 3) (y := fun x => R.T x) o aux_sym_2141 h_step_7316 0 0
      (aux_sym_22.aux_sym_8606.up o aux_sym_2141 (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (h_step_26305.congr fun x => by rw [hwx x]; ring)
    have aux_sym_7014 : aux_sym_6 (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (h_step_45595 c0 q g h_step_18009 h_step_10996 (by rw [← hQ, aux_sym_2439]) cg aux_sym_7014).ne aux_sym_8639
  have mm : m ≤ m / aux_sym_6 ev := by rw [le_div_iff₀ vp]; nlinarith [aux_lem_8509 ev]
  have hQb : aux_sym_6 Q ≤ m / aux_sym_6 ev := by rw [le_div_iff₀ vp]; exact hN
  have h_step_8288 : aux_sym_6 (C.x' - (γ + aux_sym_2730) * C.x - Q) ≤ m / aux_sym_6 ev := by
    rw [← C.aux_decl_445 hT, h_step_43384, h_step_29712]
    refine aux_lem_11114 ?_ (h12.trans mm)
    calc aux_sym_6 (ev * S' * Q) ≤ aux_sym_6 ev * aux_sym_6 Q := (aux_lem_30898 _ _).trans (mul_le_mul_of_nonneg_right (aux_le_lem_6500 _ _) (aux_sym_3290 _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / aux_sym_6 ev := mm
  refine ⟨γ, h_step_16219, ?_⟩
  have h_step_20903 : C.p - (γ + aux_sym_2730 - h_step_25357) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + aux_sym_2730) * C.x - Q)) - C.x * (C.z' - h_step_25357 * C.z) := by
    rw [C.hp]; ring
  rw [h_step_20903]
  exact aux_le_lem_8268 ((aux_le_lem_6008 _ _).trans (aux_lem_11114 hQb h_step_8288)) ((aux_le_lem_6008 _ _).trans (aux_sym_4030.trans mm))

end aux_sym_5167.AuxNs1900.aux_sym_190
