module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist19
public import Proofs.Measure.MeasureZmodDistLe55
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
public import Proofs.Measure.MeasureExists
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.ZMod.ZmodPrimeNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1753

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_le_lem_4372 {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (aux_sym_10642 : 0 ≤ v) (aux_sym_6804 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (aux_sym_6589 : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have h_step_36398 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_9170 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_step_36398 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_step_36398
  have h_step_19575 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_34715 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num]
    rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_add aux_sym_4786]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have aux_sym_9449 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_47183 : 1 / T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
  have h_step_208 : N ≤ P + 1 := by nlinarith
  have h_step_15484 : 0 ≤ P * e := by positivity
  have h_step_45827 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right h_step_9170 he0) h_step_19575
  have aux_sym_10106 : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right h_step_9170 h_step_15484) h_step_34715
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right h_step_208 he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have h_step_40484 : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have aux_sym_398 : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) aux_sym_10642
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem zmod_log_le_lem_17 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, auxDef_12108 sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AuxNs3805 sc Q b) → Nonempty (w.AuxNs3805 sc Q₂ b) → (∃ ζ' : ZmodDistLogStruct2 w sc q' b, ZmodNnrealStruct ζ') →
    ∀ {h_step_8617 : ZmodDistLogStruct2 w sc q b}, ZmodNnrealStruct h_step_8617 → ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X →
      aux_sym_2804 ((aux_sym_1960 θ h_step_8617.toAuxStruct302).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ h_step_50752 _hdvd hq' hQ h_step_49029 hQ₂ h_step_24580 ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ h_step_8617 h_step_30632 X hX
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', h_step_46668⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.aux_exists_lem_9 (Θ := ZMod q') X hX
  have h_step_26285 : AuxNs2909 (aux_sym_352 X X') := h_step_46668
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : aux_sym_1797 → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_step_7446 : AuxNs2909 (aux_sym_352 Z X') := by
    convert AuxNs2909.aux_lem_5600 h_step_26285 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [aux_sym_5944]
    funext o
    simp [sub_eq_add_neg]
  have h_step_18853 : AuxNs2909 Z := h_step_7446.aux_decl_90
  have h_step_13705 : AuxNs2909 X' := h_step_7446.snd
  have h_step_38697 : aux_sym_4249.aux_sym_1256.Indep Z X' := h_step_7446.aux_lem_150
  have h_step_8627 : aux_sym_4249.aux_sym_1256.Indep X X' := h_step_26285.aux_lem_150
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [aux_sym_5944]
  have h_step_45126 : aux_sym_76 Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [aux_sym_76, aux_sym_5944]
  have h_step_22689 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)).trans hq'
  have h_step_3981 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)).trans hQ
  have h_step_53183 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_13705.H, ZMod.card]
    exact (Real.log_le_log h_step_53183 (h_step_22689.trans h_step_3981)).trans h_step_49029
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : aux_sym_34 X (h_step_8617.Y X) := h_step_8617.fix X hX
  have h_step_4797 : aux_sym_34 Z (h_step_8617.Y Z) := h_step_8617.fix Z h_step_18853
  have h_step_1505 : aux_sym_34 X' (θ • aux_sym_9505 w.A.toAuxStruct53 X') := (aux_lem_5172 X').1.smul θ _ (aux_sym_9660 h_step_13705.1)
  have hfst : ∀ {Γ Δ : Type} (E : aux_sym_1797 → Γ) (E' : aux_sym_1797 → Δ), auxDef_10189 E (aux_sym_352 E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : aux_sym_1797 → Γ) (E' : aux_sym_1797 → Δ), auxDef_10189 E' (aux_sym_352 E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have h_step_50233 : AuxNs3134 (h_step_8617.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') :=
    aux_sym_34.aux_lem_32935 ((aux_lem_5172 (aux_sym_352 X X')).1.box _ (hfX.mono (hfst X X')) _ (h_step_1505.mono (hsnd X X'))) h_step_26285.1
  have h_step_50927 : AuxNs3134 (h_step_8617.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') :=
    aux_sym_34.aux_lem_32935 ((aux_lem_5172 (aux_sym_352 Z X')).1.box _ (h_step_4797.mono (hfst Z X')) _ (h_step_1505.mono (hsnd Z X'))) h_step_7446.1
  have h1 := dist_le_of_zmod_log_lem_8 (ζ := h_step_8617) (θ := θ) h_step_50752 hθ hQ h_step_49029 hT J hQ₂ h_step_24580 J₂ h_step_30632 h_step_13705.1 h_step_13705 hH h_step_18853 h_step_38697
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [h_step_45126] at h1
  have h_step_31711 : aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') =
      aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X) := by
    rw [aux_sym_7494, eq_of_nnreal_lem_38 h_step_13705 h_step_8627.symm hfX le_rfl, tsub_self, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_7494, aux_sym_10020.aux_sym_4274]
  have h_step_12891 : aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X') =
      aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z) := by
    rw [aux_sym_7494, eq_of_nnreal_lem_38 h_step_13705 h_step_38697.symm h_step_4797 le_rfl, tsub_self, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_7494, aux_sym_10020.aux_sym_4274]
  have aux_sym_1538 : dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) ≤ aux_decl_302 sc 2 := by
    have h := dist_le_of_nnreal_lem_42 h_step_50233 h_step_50927 θ
    rw [h_step_31711, h_step_12891] at h
    exact h.trans h1
  have hfu : aux_sym_34 Z (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) := of_nnreal_lem_120 h_step_18853.1 h_step_4797 θ
  have hcell := zmod_dist_le_of_log_lem_12 (ζ := h_step_8617) (ζ' := ζ') hq' hQ h_step_49029 hT J h_step_30632 hζ' h_step_7446
  rw [hXZ] at hcell
  have hind : aux_sym_6129 (ζ'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) =
      aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 Z) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) :=
    aux_sym_4366.aux_eq_lem_10659 h_step_38697.symm (aux_lem_25551 w.A.prod (ζ'.mean X' h_step_13705)) (ζ'.fix X' h_step_13705)
      (aux_sym_9660 h_step_18853.1) hfu
  have aux_sym_903 := aux_lem_27896 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) (h_step_8617.Y X) (aux_sym_9505 w.A.toAuxStruct53 Z)
  rw [aux_sym_876 _ (h_step_8617.Y X), aux_sym_876 _ (aux_sym_9505 w.A.toAuxStruct53 Z), aux_sym_876 _ (h_step_8617.Y X ⊞₂ _)] at aux_sym_903
  have aux_sym_5010 := dist_le_lem_38 (h_step_8617.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (ζ'.Y X' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z)
    (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) 0
  rw [aux_eq_zero_lem_235, aux_eq_zero_lem_235] at aux_sym_5010
  have h_step_53406 : 0 ≤ dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) 0 := dist_nonneg
  have aux_sym_3668 := mul_le_mul_of_nonneg_right hcell h_step_53406
  have h2 : aux_sym_6129 (h_step_8617.Y X) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) ≤
      aux_decl_302 sc 2 * dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hfw : aux_sym_34 X (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) := of_nnreal_lem_120 hX.1 hfX θ
  have h_step_34222 : AuxNs3134 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) := aux_sym_34.aux_lem_32935 hfw hX.1
  have hpc := dist_le_lem_121 (aux_lem_5172 X).1 (aux_lem_5172 X).2 (h_step_8617.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53)
  have aux_sym_5848 : aux_sym_6129 (h_step_8617.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) =
      aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) ^ 2 := by
    rw [aux_eq_lem_11924 hB hfX θ]
    exact hpc.2.1
  have aux_sym_9255 : B.aux_sym_191 w.A.toAuxStruct53 ⊞₂ B.top w.A.toAuxStruct53 = 0 := by
    rw [aux_sym_7494]
    exact aux_sym_788.aux_sym_2786 B
  have hp : aux_sym_5591 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53) (h_step_8617.Y X) := by
    have h := AuxNs2796.aux_lem_2025 (W := w.A.toAuxStruct53) (AuxNs2796.aux_lem_19688 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (aux_sym_5591.eq_of_nnreal_lem_505 aux_sym_9255 hp 0 θ).2
  rw [zero_add, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at hsplit
  have h_step_52744 : 0 ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 X) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) :=
    aux_le_lem_4315 aux_lem_8376 aux_lem_10197 hX h_step_34222
  have h3 : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) ^ 2 ≤ aux_sym_6129 (h_step_8617.Y X) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) := by
    have hb := aux_lem_27896 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) (h_step_8617.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53)
      (θ • B.top w.A.toAuxStruct53)
    rw [hsplit, aux_sym_876 _ (h_step_8617.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53), aux_sym_5848, aux_sym_876 _ (θ • B.top w.A.toAuxStruct53),
      aux_sym_1725, aux_sym_788.Is.top (W := w.A.toAuxStruct53) hB, aux_sym_876 _ (h_step_8617.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg h_step_52744]
  have hq3 := dist_le_lem_38 (h_step_8617.Y X) 0 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z))
  rw [aux_eq_zero_lem_1076, aux_eq_zero_lem_1076] at hq3
  have h_step_35581 : dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) 0 ≤
      dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) +
        dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) 0 := by
    linarith [dist_triangle (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) 0,
      dist_comm (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y Z)) (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X))]
  have aux_sym_6804 : 0 ≤ dist (h_step_8617.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) 0 := dist_nonneg
  have aux_sym_1236 := mul_le_mul_of_nonneg_left aux_sym_1538 aux_sym_6804
  have h_step_12318 := mul_le_mul_of_nonneg_left (add_le_add_left aux_sym_1538 (dist (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) 0)) he0
  have h_step_21979 := mul_le_mul_of_nonneg_left h_step_35581 he0
  have aux_sym_6589 : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) ^ 2 ≤
      aux_decl_302 sc 2 * (aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 θ (h_step_8617.Y X)) + aux_decl_302 sc 2) + aux_sym_2804 (h_step_8617.Y X) * aux_decl_302 sc 2 := by
    show dist _ 0 ^ 2 ≤ aux_decl_302 sc 2 * (dist _ 0 + aux_decl_302 sc 2) + dist (h_step_8617.Y X) 0 * aux_decl_302 sc 2
    change aux_sym_2804 _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, h_step_50514⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.aux_exists_lem_9 (Θ := ZMod Q) X hX
  have hg := (aux_sym_10207.aux_sym_7357.MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 J (AuxNs2909.snd (h_step_50514 : AuxNs2909 (aux_sym_352 X Y₀)))).trans hT.2.1
  have hN : aux_sym_2804 (h_step_8617.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (h_step_30632.aux_sym_9005 X hX)).2
    linarith
  exact aux_le_lem_4372 hT.1 (aux_sym_6881 _) (aux_sym_6881 _) hN aux_sym_6589

end aux_sym_10207.aux_sym_7357.AuxNs1753
