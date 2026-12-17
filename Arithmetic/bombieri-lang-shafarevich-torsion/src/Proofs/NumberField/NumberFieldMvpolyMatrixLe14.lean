import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldMvpolyMatrixLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.aux_sym_7037 (aux_sym_2926 auxDef_12900)
open aux_sym_4033.AuxNs4685 (aux_eq_lem_2601)

namespace NumberFieldMvpolyNs34
theorem aux_sym_273 {m u Z : ℝ} (u1 : 1 ≤ u) (aux_sym_10725 : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem aux_sym_9828 {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (aux_sym_2679 : 0 ≤ X) (H1 : 1 ≤ H) : aux_sym_2926 c r (X * H) ≤ aux_sym_2926 c r X * H ^ (2 * c₀) ^ c := by
  rw [aux_sym_2926, aux_sym_2926, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem aux_sym_216 (o : AuxStruct3) (aux_sym_3452 : auxDef_12900) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : aux_sym_6570 s N K} (hF : AuxNs2921 n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {aux_sym_2847 : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (h_step_11463 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : aux_sym_10349 M fun O => comapDef_7 n d a b O F)
    (hq : ∀ F' : aux_sym_6570 s N K, AuxNs2921 n d a b F' → aux_sym_10349 q fun O => comapDef_7 n d a b O F' → AuxNs6688 (N - (n + 1)) d O F')
    (aux_sym_10106 : ∀ F' : aux_sym_6570 s N K, AuxNs2921 n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, AuxNs32 H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, AuxNs211 (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : aux_sym_6570 s N K, AuxNs2921 n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (aux_sym_10349 M fun O => AuxNs6688 (N - (n + 1)) d O F') →
      (∀ α, AuxNs32 H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ aux_sym_2847 c₀) →
        numberFieldFinrankAlgHomDef_6 (c₀ * r) (aux_sym_2926 c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → numberFieldFinrankAlgHomDef_6 (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ aux_sym_2926 c₁ r Δ ∧
      auxDef_13687 (M * t) 1 g ∧ ∀ α, AuxNs32 (aux_sym_2926 (aux_sym_2847 c₀) r (M * Δ * H)) ((aux_sym_6299 g.val F).coeff α))
    (hm : ∀ c ≤ c₂, aux_sym_2847 c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, AuxNs211 (aux_sym_2926 c r (M * Δ)) ((aux_sym_6299 g.val F).coeff α) := by
  have aux_sym_9404 := o.aux_sym_6299
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ aux_sym_2926 c r H := fun c H h => (aux_sym_3452 c 0 r r 0 H H r1 h).1
  have aux_sym_1247 : ∀ k : ℕ, (k : ℝ) ≤ aux_sym_2926 k r (M * Δ) := fun k => (aux_sym_3452 0 0 r r k _ 1 r1 hX).2.1
  have aux_sym_2187 : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → aux_sym_2926 c r H ≤ aux_sym_2926 c' r H' := fun h l l' => (aux_sym_3452 _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have aux_sym_10729 : ∀ c, 1 ≤ aux_sym_2926 c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have aux_sym_2765 : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ aux_sym_2926 c r (M * Δ) → y ≤ aux_sym_2926 c' r (M * Δ) → x * y ≤ aux_sym_2926 (c + c' + 1) r (M * Δ) := fun aux_sym_3129 h h' =>
    (mul_le_mul h h' aux_sym_3129 (zero_le_one.trans (aux_sym_10729 _))).trans (aux_sym_3452 _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ aux_sym_2926 c' r (M * Δ) → c ≤ c'' → aux_sym_2926 c r x ≤ aux_sym_2926 (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (aux_sym_2187 x1 l h).trans ((aux_sym_3452 _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have aux_sym_9569 : ∀ (c k : ℕ), aux_sym_2926 c r (M * Δ) ^ k ≤ aux_sym_2926 (c + k) r (M * Δ) := fun c k => (aux_sym_3452 c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, aux_sym_6690, sz⟩, aux_sym_6281⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ aux_sym_2926 c₁ r Δ ∧ auxDef_13687 (M * t) 1 g ∧ ∀ α, AuxNs32 (m + 1 : ℕ) ((aux_sym_6299 g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := NumberFieldMvpolyNs25.all (aux_sym_6299 (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : AuxNs2921 n d a b (aux_sym_6299 g.val F) := (((o.fld_484 s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, aux_sym_7933, h_step_44865, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := aux_eq_lem_2601 O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := aux_sym_6690 O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.fld_135 s N n d a b K O F hF.aux_sym_3079).2.2 (hG O (aux_eq_lem_2601 O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, aux_sym_2954⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ aux_sym_2847 c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 aux_sym_2954.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have aux_sym_8407 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ aux_sym_2926 (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (aux_sym_2765 (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (aux_sym_2765 t.cast_nonneg (aux_sym_1247 q) (t1.trans (aux_sym_2187 a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have aux_sym_6691 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, aux_sym_10151⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ aux_sym_2926 c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ aux_sym_2926 e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) aux_sym_6691 aux_sym_8407 le_rfl⟩
  obtain ⟨g', t', u0, u1, h_step_33570, sz'⟩ := h1 c₀ h_step_44865 (aux_sym_2926 e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (aux_sym_10729 e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((aux_sym_9404 s N K F).2.2.2.2.2.1 L _).1, (aux_sym_9404 s N L _).2.1] at this
      exact NumberFieldMvpolyNs25.mono this (mul_le_mul_of_nonneg_right aux_sym_10151 H0)⟩
  have h_step_27990 : 1 ≤ M * Δ * aux_sym_2926 e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (aux_sym_10729 e)
  have aux_sym_8753 : 1 ≤ H ^ (2 * c₀) ^ aux_sym_2847 c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, aux_sym_4170⟩ : ∃ z, z = 2 * cm + e + 2 ∧ aux_sym_2926 (aux_sym_2847 c₀) r (M * Δ * (aux_sym_2926 e r (M * Δ) * H)) ≤ aux_sym_2926 z r (M * Δ) * H ^ (2 * c₀) ^ aux_sym_2847 c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (aux_sym_9828 (h_step_11463.trans h_step_44865) (zero_le_one.trans h_step_27990) H1).trans (mul_le_mul_of_nonneg_right
      (cp h_step_27990 (aux_sym_2765 (zero_le_one.trans (aux_sym_10729 e)) (l1 0 _ hX) le_rfl) (hm _ aux_sym_7933)) (zero_le_one.trans aux_sym_8753))
  rw [mul_comm 2, pow_mul] at aux_sym_2954
  generalize H ^ (2 * c₀) ^ aux_sym_2847 c₀ = u at aux_sym_2954 aux_sym_8753 aux_sym_4170
  have le : (m : ℝ) ≤ aux_sym_2926 z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (aux_sym_10729 z)) (zero_le_one.trans aux_sym_8753))).1 (not_lt.1 (aux_sym_6281 _
    ⟨g', t', u0, u1, h_step_33570, fun α => NumberFieldMvpolyNs25.mono (sz' α) (aux_sym_4170.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ aux_sym_2926 (2 + z + 1 + 2) r (M * Δ) := aux_sym_2954.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans aux_sym_8753)
    ((aux_sym_273 aux_sym_8753 (aux_sym_10729 z) (aux_sym_2954.trans (Nat.cast_succ m)) le).trans (aux_sym_2765 (zero_le_one.trans (aux_sym_10729 z)) (aux_sym_1247 2) le_rfl)) 2).trans (aux_sym_9569 _ 2))
  obtain ⟨w, aux_sym_6643, -, hT⟩ := aux_sym_10106 _ hF' _ (aux_sym_10729 _) fun α => NumberFieldMvpolyNs25.mono (sz α) fin
  have aux_sym_3055 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6643.ne'
  rw [← ((aux_sym_9404 s N K _).2.2.2.1 d hF.aux_sym_3079).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ aux_sym_3055, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ aux_sym_3055, one_smul, Units.inv_mul]⟩, fun α => GaloisNumberFieldNs19.mono (hT α)
      ((aux_sym_2765 (pow_nonneg (zero_le_one.trans (aux_sym_10729 _)) _) (aux_sym_1247 c₆) (aux_sym_9569 _ c₆)).trans (aux_sym_2187 hX (by omega) le_rfl))⟩
end NumberFieldMvpolyNs34

theorem aux_le_lem_4160 : AuxStruct3 → AuxStruct338 → computableDef_113 → auxDef_9258 → matrixCoeffDef_3 → finrankComputableCoeffDef → finrankComputableCoeffDef_2 → finrankCoeffDef_2 fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e aux_sym_1403 ⟨q, aux_sym_8218, hq⟩ ⟨c₆, aux_sym_6327, aux_sym_10106⟩ ge ⟨c₁, c1, aux_sym_2847, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.fld_1204 f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.fld_1204 f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ aux_sym_2847 c) (mu two ((e.fld_1204 _ aux_sym_2847).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := aux_sym_1403 c₁ c1
  obtain ⟨aux_sym_533, aux_sym_6895, aux_sym_6506, lR⟩ := aux_sym_1403 aux_sym_2847 cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * aux_sym_533 (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two aux_sym_6327) (mu two (aux_sym_6895.comp c2))) (mu two c2)) aux_sym_8218) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, h_step_11463⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact NumberFieldMvpolyNs34.aux_sym_216 (c₁ := c₁ N) (cm := aux_sym_533 (c₂ σ)) o e.aux_sym_9467 hF finrank_pos h_step_11463 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (aux_sym_10106 σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb h_step_11463)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (aux_sym_6506 h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end aux_sym_7646.E
