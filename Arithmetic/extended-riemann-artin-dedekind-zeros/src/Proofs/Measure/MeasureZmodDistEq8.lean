module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureZmodNnrealLe13
import Proofs.Measure.MeasurableMeasureIntegrable95
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs2771

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

namespace MeasureZmodNs70

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_lem (x y : w.A.M.F) : dist x y ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 x y := by
  unfold aux_sym_6129
  ring

theorem aux_le_lem_9371 (sc : AuxStruct286) (hT : auxDef_12108 sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_step_42554 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h_step_42554.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hr

theorem aux_le_lem_9951 (sc : AuxStruct286) (hT : auxDef_12108 sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_9371 sc hT (by norm_num) hc) (Real.rpow_nonneg aux_sym_4786.le _)

theorem aux_le_lem_1251 (sc : AuxStruct286) (hT : auxDef_12108 sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 aux_sym_4786.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one aux_sym_4786.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)

theorem aux_eq_lem_10844 (sc : AuxStruct286) (hT : auxDef_12108 sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
  norm_num

theorem aux_le_lem_706 (sc : AuxStruct286) (hT : auxDef_12108 sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := aux_le_lem_9371 sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem aux_lem_16389 {W : aux_sym_1797 → ZMod Q'} {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q}
    (h : AuxNs2909 fun o => (W o, (B o, X o))) :
    AuxNs2909 W ∧ AuxNs2909 B ∧ AuxNs2909 X ∧ AuxNs2909 (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : AuxNs2909 (aux_sym_352 B X) := AuxNs2909.snd (E := W) (E' := aux_sym_352 B X) h
  exact ⟨AuxNs2909.aux_decl_90 (E := W) (E' := aux_sym_352 B X) h, AuxNs2909.aux_decl_90 hBX, AuxNs2909.snd hBX, hBX,
    AuxNs2909.aux_lem_150 (E := W) (E' := aux_sym_352 B X) h, (AuxNs2909.aux_lem_150 hBX).symm⟩

theorem of_zmod_lem_246 {W : aux_sym_1797 → ZMod Q'} {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q}
    (h : AuxNs2909 fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    AuxNs2909 (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := aux_lem_16389 h
  have hs := Indep.aux_sym_4519 hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end MeasureZmodNs70

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem zmod_dist_le_of_log_lem_2 (h_step_30175 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_8064 : w.AuxNs3805 sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_step_50461 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_27501 : w.AuxNs3805 sc Q' a)
    {ζ : ZmodDistLogStruct2 w sc q a} (hζ : ZmodNnrealStruct ζ) {W : aux_sym_1797 → ZMod Q'} {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q}
    (h_step_15845 : AuxNs2909 fun o => (W o, (B o, X o))) :
    dist (h_step_27501.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (aux_sym_8064.Y B) ^ 2 ≤
      dist (aux_sym_2264.Y (fun o => B o + ((X o).val : ZMod Q))) (aux_sym_8064.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := MeasureZmodNs70.aux_lem_16389 h_step_15845
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_step_12375⟩ := MeasureZmodNs70.of_zmod_lem_246 h_step_15845
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV h_step_12375
  simp only [← add_assoc] at hV h_step_12375
  have hS : AuxNs2909 fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.aux_sym_4519 hB (AuxNs2909.aux_lem_150 hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with h_step_49860
  set S := fun o => B o + ((X o).val : ZMod Q) with h_step_38171
  set F := aux_sym_9505 w.A.toAuxStruct53 B with hF
  have h0 : aux_sym_6129 (h_step_27501.Y V) (aux_sym_8064.Y B) = 0 :=
    aux_eq_zero_lem_338 h_step_12375 (aux_lem_25551 w.A.prod (h_step_27501.mean V hV)) (h_step_27501.fix V hV) (aux_sym_8064.fix B hB)
  have hn1 := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w h_step_27501 hV)
  have hn2 := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w aux_sym_2264 hS)
  have aux_sym_5417 : Real.log Q ≤ sc.T / 2 := h_step_49029.trans (MeasureZmodNs70.aux_le_lem_706 sc hT)
  have h_step_45126 : aux_sym_76 B (aux_sym_1850 X) = S := by
    funext o
    simp [aux_sym_76, aux_sym_1850, h_step_38171]
  have hc := ζ.cell Q hQ aux_sym_5417 aux_sym_2264 B X hBX
  rw [h_step_45126] at hc
  have h_step_20572 : AuxNs3846 (ζ.Y X) := aux_lem_25551 w.A.prod (ζ.mean X hX)
  have aux_sym_8200 := (dist_eq_lem_155 (Z := X) (Z' := B) hXB h_step_20572 (x' := 0) (fun p _ => by simp)
    (by rwa [aux_sym_4274]) (ζ.fix X hX) (aux_lem_5172 X).1.zero (aux_sym_9660 hB.1) (aux_sym_8064.fix B hB)).2.1
  rw [aux_sym_3680, aux_eq_zero_lem_235, zero_add] at aux_sym_8200
  have hsup := aux_lem_27896 (aux_sym_8064.Y B) (aux_sym_2264.Y S) F
  have hlip := dist_le_lem_5 (aux_sym_8064.Y B) (aux_sym_2264.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := aux_sym_6881 (aux_sym_8064.Y B)
  have h_step_34359 := AuxNs2771.le_of_zmod_lem_71 hT aux_sym_8064 hB
  have hg : aux_sym_2804 (aux_sym_8064.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := MeasureZmodNs70.aux_le_lem_9371 sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (aux_sym_2804 (aux_sym_8064.Y B) - 1)]
  have hd : aux_sym_2804 (aux_sym_8064.Y B) * dist (aux_sym_2264.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc aux_sym_2804 (aux_sym_8064.Y B) * dist (aux_sym_2264.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ aux_sym_2804 (aux_sym_8064.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := aux_sym_876 (aux_sym_8064.Y B) (ζ.Y X ⊞₂ F)
  have c2 := aux_sym_876 (aux_sym_8064.Y B) F
  have aux_sym_10146 := aux_sym_876 (aux_sym_2264.Y S) (aux_sym_8064.Y B)
  have he := MeasureZmodNs70.aux_le_lem_1251 sc hT
  have hr := MeasureZmodNs70.aux_eq_lem_10844 sc hT
  have hm := MeasureZmodNs70.aux_le_lem_9951 sc hT (c := 206) (by norm_num)
  rw [MeasureZmodNs70.dist_lem, MeasureZmodNs70.dist_lem, h0]
  nlinarith

theorem zmod_dist_le_of_log_lem_9 (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (h_step_50461 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) (aux_sym_8064 : w.AuxNs3805 sc Q g) (h_step_27501 : w.AuxNs3805 sc Q' a) {ζ : ZmodDistLogStruct2 w sc q a}
    (hζ : ZmodNnrealStruct ζ) {W : aux_sym_1797 → ZMod Q'} {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod q}
    (h_step_15845 : AuxNs2909 fun o => (W o, (B o, X o))) :
    dist (h_step_27501.Y (fun o => W o + ((X o).val : ZMod Q'))) (aux_sym_8064.Y B) ^ 2 ≤
      dist (ζ.Y X) (aux_sym_8064.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := MeasureZmodNs70.aux_lem_16389 h_step_15845
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_step_12375⟩ := MeasureZmodNs70.of_zmod_lem_246 h_step_15845 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV h_step_12375
  set V := fun o => W o + ((X o).val : ZMod Q') with h_step_49860
  have h0 : aux_sym_6129 (h_step_27501.Y V) (aux_sym_8064.Y B) = 0 :=
    aux_eq_zero_lem_338 h_step_12375 (aux_lem_25551 w.A.prod (h_step_27501.mean V hV)) (h_step_27501.fix V hV) (aux_sym_8064.fix B hB)
  have h1 : aux_sym_6129 (ζ.Y X) (aux_sym_8064.Y B) = 0 :=
    aux_eq_zero_lem_338 hXB (aux_lem_25551 w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (aux_sym_8064.fix B hB)
  have hn1 := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w h_step_27501 hV)
  have hn2 := abs_le.mp (hζ.aux_sym_9005 X hX)
  have aux_sym_3753 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := MeasureZmodNs70.aux_le_lem_9371 sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right aux_sym_3753 aux_sym_4786.le
  have he := MeasureZmodNs70.aux_le_lem_1251 sc hT
  have hr := MeasureZmodNs70.aux_eq_lem_10844 sc hT
  have hm := MeasureZmodNs70.aux_le_lem_9951 sc hT (c := 101) (by norm_num)
  rw [MeasureZmodNs70.dist_lem, MeasureZmodNs70.dist_lem, h0, h1]
  nlinarith

end aux_sym_10207.aux_sym_7357.AuxNs2771
