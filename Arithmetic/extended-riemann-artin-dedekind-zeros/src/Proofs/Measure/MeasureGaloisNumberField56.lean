module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldLe211
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldAlgHomLe18
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero23
public import Proofs.Measure.MeasureGaloisNumberFieldExists7
public import Proofs.Measure.MeasureGaloisNumberFieldLe230
public import Proofs.Measure.MeasureGaloisNumberFieldLe156
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_lem_9298 {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    AuxNs2909 (aux_sym_352 X fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := aux_sym_3104.1 hU
  have hs := Indep.aux_sym_4519 hY hXY.symm fun x : aux_sym_8728 w.D q' =>
    Equiv.addRight (fun _ : κ => zmodDef_268 (w.aux_decl_33 1) q (-aux_sym_1850 (w.aux_decl_33 1) x))
  exact aux_sym_3104.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem aux_decl_418 {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → aux_sym_4209 L)
    (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (hS : ∀ k, AuxNs5212 w sc c B m (S k)) (hsum : AuxNs5212 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → aux_sym_10827 m (S k) (S l) = 0) (aux_sym_3145 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q')
    (h_step_55426 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q)
    (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    AuxNs2909 (aux_sym_352 X fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ∧
      dist ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂
          aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o))
        (R.aux_sym_3555 (∑ k, S k) q' X ⊞₂ aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k))
               (aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := aux_lem_9298 X h_step_54834 hU
  obtain ⟨hX, h_step_6856, -⟩ := aux_sym_3104.1 hU
  have h_step_21955 : ∀ k, AuxNs2909 (h_step_54834 k) := ((aux_iff_lem_1763 (E := h_step_54834)).1 h_step_6856).1
  have h_step_16454 : Loc (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) := (aux_sym_3104.1 hAU).2.1.1
  have h_step_7981 := (aux_sym_3104.1 hAU).2.1
  obtain ⟨hm1, hmn, g, h_step_4520, h_step_47962, -⟩ := id hsum
  have hn : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  obtain ⟨-, hT', aux_sym_7719, -⟩ := AuxStruct286.aux_eq_lem_9253 sc m
  have hT := sc.aux_sym_5686
  have he0 := sc.aux_sym_1729
  have h_step_31128 := sc.aux_sym_3445
  have h_step_14050 : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc := w.card_le_lem_138
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_14040 : w.aux_sym_9065 ≤ (AuxStruct286.depth sc m).T :=
    (le_self_pow₀ h_step_18879 (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_4520.2.2.2
  have aux_sym_7472 : w.AuxStruct101 (AuxStruct286.depth sc m).ω := h_step_4520.2.2.1.aux_sym_1790
  have h_step_30688 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_15694 : H (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ≤ sc.T ^ 2 := by
    refine (aux_sym_9833.log_card_le_lem_38 h_step_16454).trans ?_
    have aux_sym_5417 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have h_step_24792 : Real.log (Fintype.card (κ → aux_sym_8728 w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [h_step_24792]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul h_step_30688 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, AuxNs5949 m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, h_step_23016⟩ := hS k
    exact ⟨(h_step_23016 τ).1, (h_step_23016 τ).2.2⟩
  have h_step_30031 : ∀ i : κ × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have h_step_44633 : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => aux_sym_3145 i.1 i.2
  have aux_sym_4786 : AuxNs5212 w sc c B m (0 : aux_sym_4209 L) :=
    ⟨hm1, hmn, g, h_step_4520, h_step_47962, fun τ => ⟨aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251.MeasureGaloisNs159.aux_lem_26925 m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_38957, -⟩ := h_step_4520.1
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_34208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_step_37521 h_step_45916.le
    rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_36733 : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ h_step_17974 hc
    rw [pow_one] at this
    exact this.trans h_step_38957
  have h_step_20827 : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_step_42554 := h_step_4520.2.2.2
    rcases le_or_gt w.aux_sym_9065 10 with h | h
    · nlinarith
    · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_step_17542 : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_36733 h_step_31128.le, mul_le_mul_of_nonneg_right h_step_34208 (by linarith : (0 : ℝ) ≤ sc.T)]
  have h_step_11548 : 1 ≤ sc.lo := by linarith
  have h_step_1806 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q' := by
    intro P hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) h_step_43370
    have h_step_31370 : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have h_step_1237 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 m
    have h_step_53183 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 h_step_31128.le, mul_le_mul_of_nonneg_left h_step_17542 h_step_31370,
        mul_le_mul_of_nonneg_left h_step_20827 h_step_31370]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left h_step_11548 h_step_31370, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ h_step_53183]
      nlinarith [mul_le_mul_of_nonneg_left h_step_1237 (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast h_step_1237.trans h2
  have h_step_40849 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ aux_sym_2439]; linarith
  have hx := R.fld_2934 m S (fun _ => q) h_step_54834 (fun _ => (1 : ℝ≥0)) h_step_30688 hS (fun _ => hq) h_step_21955 (fun _ => le_rfl)
  have hx' := R.fld_2934 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.fld_2934 (ν := Unit) m (fun _ => (0 : aux_sym_4209 L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => aux_sym_4786) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have h_step_5851 : ∀ y : w.W.M.F, (aux_sym_4518 (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [aux_sym_4518]
  simp only [one_smul] at hx hx' hx0
  rw [h_step_5851] at hx' hx0
  rw [R.zero] at hx0
  have h_step_40667 : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n))
      (ε : ℝ) (V : Unit → aux_sym_1797 → 𝓞 L), w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n ε E' V → AuxNs2909 (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n)),
      AuxNs2909 (fun o i => E' i o) → ∀ i, w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n 0 (E' i) = 0 := fun P E' h_step_42058 i =>
    aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251.MeasureGaloisNs159.eq_zero_of_zmod_lem_15 w.aux_sym_345 P _ (((aux_iff_lem_1763 (E := E')).1 h_step_42058).1 i)
  have h_step_42763 : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n)),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E' (fun _ => w.algHomDef_175 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ∧
      AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.aux_sym_3555 P (AuxStruct286.depth sc m).n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_54834 i.1) (fun o' => -w.algHomDef_175 1 X o') o))) ∧
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.aux_sym_3555 P (AuxStruct286.depth sc m).n
          (i.2 • aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_54834 i.1) (fun o' => -w.algHomDef_175 1 X o') o)))
        (fun k => w.algHomDef_175 1 (h_step_54834 k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
    obtain ⟨he1, h_step_8840⟩ := h_step_1806 P hP
    obtain ⟨E', h_step_4168, h_step_29075, aux_sym_5952, h_step_29080⟩ :=
      MeasureGaloisNs100.zmod_lem_126 w hSp (n := (AuxStruct286.depth sc m).n) (Or.inr h1) h_step_8840 X h_step_54834 hU
    exact ⟨E', ⟨h_step_4168.1, fun α τ' => (h_step_4168.2 α τ').trans (by linarith)⟩, h_step_29075, aux_sym_5952,
      ⟨h_step_29080.1, fun α τ' => (h_step_29080.2 α τ').trans (by linarith)⟩⟩
  have hN : aux_sym_2804 (aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129.le_of_finset_lem_146 w _ _).trans ?_
    have h1 : ∀ k, aux_sym_2804 (R.aux_sym_3555 (S k) q (h_step_54834 k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.card_le_lem_167 hc aux_sym_514 (hS k) hq (h_step_21955 k)
      have h3 : 0 ≤ aux_sym_2804 (R.aux_sym_3555 (S k) q (h_step_54834 k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, aux_sym_2804 (R.aux_sym_3555 (S k) q (h_step_54834 k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have aux_sym_6804 : aux_sym_2804 (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [aux_sym_2804, dist_self]; positivity
  have h_step_11900 : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have h_step_25846 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) h_step_14050]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [aux_sym_4518, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o))
            (R.aux_sym_3555 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine dist_le_of_alg_hom_zmod_lem h_step_14040 aux_sym_7472 hx hx' h_step_16454 h_step_16454 h_step_15694 h_step_15694 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
            haveI : NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_step_4168, h_step_29075, aux_sym_5952, h_step_29080⟩ := h_step_42763 h1 P hP
            refine ⟨_, E', h_step_29080, h_step_4168, ?_⟩
            have hc' := MeasureGaloisNs113.aux_lem_575 w   hSp (fun i => S i.1 i.2) h_step_30031 hle h_step_44633 (fun k l _ aux_sym_8910 => absurd (Fintype.card_le_one_iff.1 h1 k l) aux_sym_8910) h_step_7981 E' (h_step_40667 P E' _ _ h_step_4168)
              h_step_29075 (fun i a => w.aux_sym_3555 P (AuxStruct286.depth sc m).n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (a i.1))) aux_sym_5952
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_step_14050]
    · have key : dist ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o))
            (R.aux_sym_3555 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine dist_le_of_alg_hom_zmod_lem h_step_14040 aux_sym_7472 hx hx' h_step_16454 h_step_16454 h_step_15694 h_step_15694 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, h_step_42058, hd, -⟩ :=
            MeasureGaloisNs203.alg_hom_zmod_le_of_card_lem S hc hS hsum hdisj aux_sym_3145 hcard h2 hq hq' h_step_55426 X h_step_54834 hU P hP
          refine ⟨E, E', hE, h_step_42058, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_step_14050]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [aux_sym_4518]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ aux_sym_6129 ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ∧
            aux_sym_6129 ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine le_of_alg_hom_zmod_lem h_step_14040 aux_sym_7472 hx hx0 h_step_16454 h_step_16454 h_step_15694 h_step_15694 zero_le_one le_rfl hN aux_sym_6804 ?_
            intro P hP
            have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
            haveI : NeZero ((P : ℕ) ^ (AuxStruct286.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_step_4168, h_step_29075, aux_sym_5952, h_step_29080⟩ := h_step_42763 h1 P hP
            refine ⟨_, E', h_step_29080, h_step_4168, ?_⟩
            have hc' := MeasureGaloisNs113.aux_eq_zero_lem_1579     w hSp (fun i => S i.1 i.2) h_step_30031 hle h_step_44633 (fun k l _ aux_sym_8910 => absurd (Fintype.card_le_one_iff.1 h1 k l) aux_sym_8910) h_step_7981 E'
              (h_step_40667 P E' _ _ h_step_4168) h_step_29075 (fun i a => w.aux_sym_3555 P (AuxStruct286.depth sc m).n (i.2 • aux_sym_1850 (w.aux_decl_33 1) (a i.1))) aux_sym_5952
            simp only [Pi.zero_apply, hz P E' (h_step_40667 P E' _ _ h_step_4168), aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251.MeasureGaloisNs159.eq_zero_of_finset_lem_21,
              aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680, one_smul]
            erw [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_step_11900]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ aux_sym_6129 ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ∧
            aux_sym_6129 ((aux_sym_4518 Finset.univ fun k => R.aux_sym_3555 (S k) q (h_step_54834 k)) ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine le_of_alg_hom_zmod_lem h_step_14040 aux_sym_7472 hx hx0 h_step_16454 h_step_16454 h_step_15694 h_step_15694 zero_le_one le_rfl hN aux_sym_6804 ?_
          intro P hP
          obtain ⟨E, E', hE, h_step_42058, -, hip⟩ :=
            MeasureGaloisNs203.alg_hom_zmod_le_of_card_lem S hc hS hsum hdisj aux_sym_3145 hcard h2 hq hq' h_step_55426 X h_step_54834 hU P hP
          refine ⟨E, E', hE, h_step_42058, ?_⟩
          simp only [Pi.zero_apply, hz P E' (h_step_40667 P E' _ _ h_step_42058), aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251.MeasureGaloisNs159.eq_zero_of_finset_lem_21,
            aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680, one_smul]
          erw [aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680]
          exact abs_le.1 hip
      simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_step_11900]
        _ = _ := by ring

end aux_sym_10207.AuxNs205
