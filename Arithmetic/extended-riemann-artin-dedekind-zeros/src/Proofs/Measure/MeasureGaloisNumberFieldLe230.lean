module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldExists7
public import Proofs.Measure.MeasureGaloisNumberField179
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero23
public import Proofs.Measure.MeasureGaloisNumberFieldLe90
public import Proofs.Measure.MeasureGaloisNumberFieldLe296
public import Proofs.Measure.MeasureGaloisNumberFieldLe151
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero5
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureGaloisNumberFieldEq64
public import Proofs.Galois.GaloisNumberFieldFinrankLt
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Galois.GaloisNumberFieldAlgHomLe19
public import Proofs.Metric.ZmodDistExpEqZero3
public import Proofs.Measure.MeasureZmodDistLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs203
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs205.MeasureGaloisNs61

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem alg_hom_zmod_le_of_card_lem {w : AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → aux_sym_4209 L)
    (hc : 1 ≤ c) (hS : ∀ k, AuxNs5212 w sc c B m (S k)) (hsum : AuxNs5212 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → aux_sym_10827 m (S k) (S l) = 0) (aux_sym_3145 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (h_step_38926 : 2 ≤ Fintype.card κ) (hq : aux_sym_7570 w sc m q)
    (hq' : aux_sym_7570 w sc m q') (h_step_55426 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : aux_sym_1797 → aux_sym_8728 w.D q')
    (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q) (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n)),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E (fun k => w.algHomDef_175 1 (h_step_54834 k)) ∧
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n sc.τ E' (fun _ => w.algHomDef_175 1 X) ∧
      dist ((aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.aux_sym_27 P (aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)))
        ((aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |aux_sym_6129 (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P (AuxStruct286.depth sc m).n (S i.1 i.2) (E i))
               (w.aux_sym_27 P (aux_sym_9505 w.W (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, h_step_5876, -, -⟩ := hS k₀
  have h_step_5868 : P ∈ w.aux_sym_5458 := h_step_5876.2.2.1.2.1 hP
  rw [AuxStruct286.aux_eq_lem_8452 hm1 hmn]
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_31128 := sc.aux_sym_3445
  have he0 := sc.aux_sym_1729
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_5876.2.2.2
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_20334 : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_54209 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans h_step_20334.le
  have aux_sym_6640 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have h_step_33949 : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ aux_sym_6640 (by norm_num)).trans h_step_54209
  have h_step_21241 : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := aux_le_lem_201 hT aux_sym_6640 h_step_54209 aux_sym_1538 hdc aux_sym_10160
  have h_step_23114 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := aux_le_lem_7106 w hc (hS k₀) hq' hP
  have h_step_48168 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := aux_le_lem_7106 w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one aux_sym_4786).2 (by linarith))
    linarith [sc.fld_2523]
  have h_step_53543 : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left h_step_31128.le (by norm_num) hT
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_6804 : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have h_step_16116 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := h_step_48168.trans (h_step_53543.trans (by linarith))
    rw [div_le_iff₀ aux_sym_2439] at this
    linarith
  have h_step_33891 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have h_step_27832 : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have h_step_40917 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q aux_sym_6804
    omega
  have h_step_10610 : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast h_step_40917
    linarith
  have h_step_21086 : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast h_step_21086.ne'⟩
  obtain ⟨h_step_49720, hU', h_step_30175⟩ := MeasureGaloisNs196.card_le_lem_378 w h_step_33891 X h_step_54834 hU
  have h_step_46695 : (P : ℕ) ^ m ≤ q' := by
    have h_step_53183 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := h_step_23114.trans (h_step_53543.trans (by linarith))
    rw [div_le_one h_step_53183] at this
    exact_mod_cast this
  obtain ⟨E', h_step_4168, hind, aux_sym_5952, h_step_29080⟩ := MeasureGaloisNs100.zmod_lem_126 w h_step_5868 (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) h_step_46695 X h_step_49720 hU'
  have h_step_53114 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right aux_sym_6640 (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left h_step_23114 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ aux_sym_4786 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_step_53114 h_step_31128.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ h_step_21086]
    have := mul_le_mul_of_nonneg_left h_step_10610 h_step_31128.le
    linarith
  have aux_sym_9222 : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left h_step_48168 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ aux_sym_4786 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_step_21241 h_step_31128.le]
  have h_step_8632 : Loc (fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => auxDef_3892 (w.aux_decl_33 1) (p.2 k) (-aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) p.1))
  have h_step_3680 : Loc (fun o k => w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => auxDef_3892 (w.aux_decl_33 1) (p.2 k) (-aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) p.1))
  have h_step_13798 : Function.Injective (fun (z : κ → aux_sym_8728 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_step_27832)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_step_27832)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → aux_sym_8728 w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul h_step_33949 hq.2 (by positivity) aux_sym_4786.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : aux_sym_297 (fun o => (fun k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ≠
      fun k j => (((w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (MeasureGaloisNs83.zmod_le_lem_19 w h_step_27832 X h_step_54834 h_step_49720 hU').trans ?_
    have aux_sym_8421 : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right h_step_33949 (by positivity)
    have h5 := h_step_30175.trans aux_sym_9222
    have aux_sym_10106 : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left h_step_31128.le (by linarith)
    linarith
  have hdy : dist (w.aux_sym_27 P (aux_sym_9505 w.W fun o k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o))
      (w.aux_sym_27 P (aux_sym_9505 w.W fun o k => w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.dist_le_lem_156 P _ _).trans ?_
    rw [← AuxNs6869.AuxNs1830.AuxNs3556.aux_eq_lem_2669 w.W _ h_step_13798 (fun o k => w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o)]
    exact dist_sqrt_le_of_log_lem w sc h_step_8632 (Loc.comp' h_step_3680 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have h_step_44820 : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have h_step_41736 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) h_step_44820
  have h_step_30031 : ∀ i : κ × (L ≃ₐ[ℚ] L), AuxNs5949 m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, h_step_54922⟩ := hS i.1
    exact (h_step_54922 i.2).1
  have h_step_22516 : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, h_step_54922⟩ := hS i.1
    exact (h_step_54922 i.2).2.2 j μ
  have h_step_6597 : ∀ k l τ, k ≠ l → integralNnrealFinsetDef m (S k τ) (S l τ) = 0 := by
    intro k l τ aux_sym_8910
    have h0 := hdisj k l aux_sym_8910
    unfold aux_sym_10827 at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => le_of_nnreal_lem_14 _ _ _)).1 h0 τ (Finset.mem_univ _)
  have h_step_9687 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ aux_sym_8910 => by
    rw [aux_sym_9833.eq_of_prime_nnreal_lem_5 w.aux_sym_545 (le_refl _) 
      (aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs211.aux_ne_zero_lem_321 hc (hS k) hP τ)
      (aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs211.aux_ne_zero_lem_321 hc (hS l) hP τ)]
    exact h_step_6597 k l τ aux_sym_8910
  have h_step_44198 : AuxNs2909 (fun o i => E' i o) := by convert h_step_4168.1
  have h_step_41740 := MeasureGaloisNs113.aux_lem_575 w h_step_5868 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_step_30031 h_step_22516 (fun i => aux_sym_3145 i.1 i.2) h_step_9687 (aux_sym_1069.aux_sym_10511 (AuxNs1073.aux_lem_29902 w X h_step_49720 hU')) E' h_step_44198 hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → aux_sym_8728 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.aux_sym_3555 P m (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (z i.1))) aux_sym_5952
  have hIp := MeasureGaloisNs113.aux_eq_zero_lem_1579 w h_step_5868 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_step_30031 h_step_22516 (fun i => aux_sym_3145 i.1 i.2) h_step_9687 (aux_sym_1069.aux_sym_10511 (AuxNs1073.aux_lem_29902 w X h_step_49720 hU')) E' h_step_44198
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → aux_sym_8728 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.aux_sym_3555 P m (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (z i.1))) aux_sym_5952
  refine ⟨fun i o => E' ((), i.2) o + w.aux_sym_3555 P m (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_49720 i.1) (fun o' => -w.algHomDef_175 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := of_alg_hom_zmod_lem_12 w h_step_29080 h_step_30175
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨h_step_4168.1, fun α τ' => (h_step_4168.2 α τ').trans (by linarith)⟩
  · refine (dist_le_lem_112 _ _ _
      (w.aux_sym_27 P (aux_sym_9505 w.W fun o k => w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact h_step_41740
    · have h_step_49059 : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left h_step_49059 he0.le]
  · refine (dist_le_lem_286 _ _ _ hIp).trans ?_
    have hnb := aux_le_lem_3726 w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_step_30031 h_step_22516 _ aux_sym_5952
    have aux_sym_5417 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, h_step_43370⟩ := sc.aux_sym_7862 P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have h_step_17229 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have h_step_5984 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_43370
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' h_step_17229
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_5984 (by positivity)
        _ ≤ sc.T := sc.log_fld_46
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt aux_sym_5417
    have h_step_7409 : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, GaloisNumberFieldNs73.alg_hom_card_eq_lem w]
    have h_step_53955 : aux_sym_2804 (aux_sym_4518 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.aux_sym_3555 P m (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (w.auxDef_6287 1 (h_step_49720 i.1) (fun o' => -w.algHomDef_175 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← h_step_7409]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h_step_53037 : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul h_step_53955 hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end aux_sym_10207.AuxNs205.MeasureGaloisNs203
