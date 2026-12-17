module
public import Proofs.NumberField.NumberFieldMod51
public import Proofs.NumberField.NumberFieldZmodFinset2
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs1233
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs6046 aux_sym_9833.Field.AuxNs6046.AuxNs4789 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065}
  {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {p₀ : aux_sym_360 L} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)}

namespace AuxNs3621

variable (G) in
theorem aux_lt_lem_16 : 0 < G.S * G.u * G.B₀ * G.aux_sym_447 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.aux_lt_lem_1205)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem log_le_lem_666 : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (aux_lt_lem_16 G))

variable (w) in
theorem card_le_lem_2 : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.aux_decl_33 1).index_nonempty)

theorem log_le_lem_109 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (log_le_lem_666 G)).trans hF.size_le

theorem exp_le_lem_70 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.aux_sym_447) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) := by exact_mod_cast aux_lt_lem_16 G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact log_le_lem_109 hF hm

theorem log_card_le_lem_50 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.aux_sym_447) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := log_le_lem_109 hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem log_le_lem_782 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := log_le_lem_109 hF (by
        nlinarith [card_le_lem_2 w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (card_le_lem_2 w))])

variable (G) in
theorem aux_le_lem_4169 : G.aux_sym_447 ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.aux_sym_9065 ^ 4 * G.aux_sym_2665 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.fld_2980
  have h3 : (G.aux_sym_447 : ℝ) ≤ w.aux_sym_9065 ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.fld_2301

variable (G) in
theorem aux_le_lem_9348 (a : ℕ) : G.B₀ ≤ G.aux_sym_10933 a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem aux_le_lem_4414 (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem aux_le_lem_2021 (a : ℕ) : G.aux_sym_10933 a ≤ G.S * G.u * G.B₀ * G.aux_sym_447 := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.aux_sym_10933 a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem aux_le_lem_9790 (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.aux_sym_447 := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem aux_le_lem_9510 : G.aux_sym_447 ≤ G.S * G.u * G.B₀ * G.aux_sym_447 :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.aux_lt_lem_1205)

variable (G) in
theorem aux_le_lem_383 : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem aux_le_lem_6525 (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.aux_sym_447 := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.aux_sym_5529
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.aux_lt_lem_1205
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem aux_le_lem_269 : G.aux_sym_2665 ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.fld_2980) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem aux_eq_zero_lem_1931 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem aux_le_lem_9137 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end AuxNs3621

open AuxNs3621 in
theorem aux_le_lem_9304 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (auxDef_6721 G k γ : ℝ) := by
  refine hF.aux_sym_7128.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (aux_le_lem_4169 G).trans (aux_le_lem_9348 G a)
  · exact (aux_le_lem_4169 G).trans (aux_le_lem_4414 G _)

open AuxNs3621 in
theorem aux_le_lem_10299 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (auxDef_11316 G k γ : ℝ) := by
  refine hF.aux_sym_7128.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (aux_le_lem_4169 G).trans (aux_le_lem_9348 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_10933 (k + 1 + j) from if_pos h]
      exact (aux_le_lem_4169 G).trans (aux_le_lem_9348 G _)
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_447 from if_neg h]

open AuxNs3621 in
theorem log_card_le_lem_100 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (auxDef_6721 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_2021 G a)
  · exact log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_9790 G _)

open AuxNs3621 in
theorem log_card_le_lem_35 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (auxDef_11316 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_2021 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_10933 (k + 1 + j) from if_pos h]
      exact log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_2021 G _)
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_447 from if_neg h]
      exact log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_9510 G)

open AuxNs3621 in
theorem log_card_le_lem_68 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.aux_sym_10933 k) ≤ sc.T :=
  log_card_le_lem_50 hF (NeZero.pos _) (aux_le_lem_2021 G k)

open AuxNs3621 in
theorem exp_card_le_lem_4 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) (k : ℕ) :
    (Fintype.card (auxDef_7395 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_le_lem_41 G k)).trans (exp_le_lem_70 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open AuxNs3621 in
theorem exp_card_le_lem_5 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) (k : ℕ) :
    (Fintype.card (auxDef_12692 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_le_lem_271 G k)).trans (exp_le_lem_70 hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open AuxNs3621 in
theorem aux_le_lem_10539 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (auxDef_6721 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.aux_sym_10933 k := by
  have hN : G.aux_sym_10933 k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (auxDef_6721 G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.fld_2973 (Nat.cast_nonneg _)
    _ = G.aux_sym_10933 k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open AuxNs3621 in
theorem aux_le_lem_5429 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (auxDef_11316 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.aux_sym_10933 k := by
  have hq := G.q₀.2.pos
  have key : auxDef_11316 G k (.inr j) * G.u ≤ G.aux_sym_10933 k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_10933 (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show auxDef_11316 G k (.inr j) = G.aux_sym_447 from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.aux_sym_447 * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (aux_le_lem_4169 G) le_rfl
        _ = G.aux_sym_10933 k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (auxDef_11316 G k (.inr j) : ℝ) * sc.T ^ c ≤ (auxDef_11316 G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.fld_2973 (Nat.cast_nonneg _)
    _ ≤ G.aux_sym_10933 k := by exact_mod_cast key

theorem card_le_lem_49 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.fld_1346
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem aux_le_lem_8017 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (AuxNs3621.card_le_lem_2 w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := card_le_lem_49 hF

open AuxNs3621 in
theorem number_field_log_le_lem_2 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact log_le_lem_782 hF (Nat.cast_nonneg _) (by exact_mod_cast aux_le_lem_6525 G (by omega))

open AuxNs3621 in
theorem number_field_log_le_lem_3 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.aux_sym_2665 := by
    split_ifs
    · exact G.aux_sym_7599 k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.aux_sym_2665 * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.aux_sym_7599 k) hc1 (by positivity) (zero_le_one.trans G.fld_2980)
        _ = G.aux_sym_2665 := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine log_le_lem_782 hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (aux_le_lem_6525 G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (aux_le_lem_383 G)
  linarith [aux_le_lem_269 G]

theorem number_field_log_le_lem (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, AuxNs3621.aux_eq_zero_lem_1931, add_zero, Real.log_one]
  exact AuxNs3621.aux_le_lem_9137 hF

end aux_sym_10207.AuxNs316.AuxNs1233
