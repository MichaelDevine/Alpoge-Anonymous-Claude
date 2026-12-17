module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureDistLogLe2
public import Proofs.Measure.MeasureZmodDistLe56

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs109

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.MeasureZmodNs32

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0}


private theorem dist_le_of_zmod_log_lem_3 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (aux_sym_10635 : w.AuxNs3805 sc Q b) (J₂ : w.AuxNs3805 sc Q₂ a) {ζ : ZmodDistLogStruct2 w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : auxDef_12108 sc) {Z : aux_sym_1797 → ZMod Q₂} {X : aux_sym_1797 → ZMod q} (h_step_24688 : AuxNs2909 (aux_sym_352 Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (aux_sym_76 Z (aux_sym_1850 X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨aux_sym_5944, hX, h_step_21674⟩ := aux_sym_3104.1 h_step_24688
  obtain ⟨B, hB, h_step_27542⟩ := aux_lem_9289 (ZMod Q) (Loc.aux_sym_352 aux_sym_5944.1 hX.1)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_11263 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono h_step_27542 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 Z X)
  have h_step_8942 : Indep Z (aux_sym_352 B X) := (Indep.aux_lem_58 h_step_27542 h_step_21674).2
  have h_step_39383 : AuxNs2909 (aux_sym_352 B X) := aux_sym_3104.2 ⟨hB, hX, hBX⟩
  obtain ⟨h_step_44638, -⟩ := Indep.aux_sym_4519 hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : aux_sym_1797 → ZMod Q := aux_sym_76 B (aux_sym_1850 X) with h_step_18410
  have h_step_11593 : auxDef_10189 C (aux_sym_352 B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, aux_sym_76, aux_sym_1850, h1, h2]
  obtain ⟨h_step_26324, h_step_7902⟩ := Indep.aux_sym_4519 aux_sym_5944 h_step_8942 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set aux_sym_4833 : aux_sym_1797 → ZMod Q₂ := aux_sym_76 Z (aux_sym_1850 X) with h_step_38129
  have h_step_8516 : Indep aux_sym_4833 (aux_sym_352 B X) := h_step_7902
  have h_step_50935 : auxDef_10189 aux_sym_4833 (aux_sym_352 Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [aux_sym_4833, aux_sym_76, aux_sym_1850, h1, h2]
  obtain ⟨h_step_32482, h_step_44711⟩ := Indep.aux_sym_4519 h_step_26324 h_step_8516 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : aux_sym_1797 → ZMod Q₂ := fun ω => aux_sym_4833 ω - (((C ω).val : ℤ) : ZMod Q₂) with h_step_29743
  have h_step_27603 : Indep D (aux_sym_352 B X) := h_step_44711
  have h_step_52837 : AuxNs2909 D := h_step_32482
  have h_step_7549 : Indep D C := Indep.mono h_step_27603 (aux_sym_1069.aux_lem_22342 _) h_step_11593
  have h_step_35767 : Indep D B := Indep.mono h_step_27603 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 B X)
  have h_step_50941 : AuxNs2909 (aux_sym_352 D C) := aux_sym_3104.2 ⟨h_step_52837, h_step_44638, h_step_7549⟩
  have h_step_15050 : aux_sym_76 D (aux_sym_1850 C) = aux_sym_4833 := by
    funext ω
    simp only [aux_sym_76, aux_sym_1850, D]
    ring
  obtain ⟨h_step_50981, h_step_53596⟩ := Indep.aux_sym_4519 h_step_52837 h_step_27603 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set aux_sym_6518 : ZMod Q → ℤ := fun x => (x.val : ℤ) with h_step_30784
  set E : aux_sym_1797 → ZMod Q₂ := aux_sym_76 D (aux_sym_6518 ∘ B) with h_step_50942
  have h_step_24411 : Indep E (aux_sym_352 B X) := h_step_53596
  have h_step_28441 : AuxNs2909 E := h_step_50981
  set aux_sym_10213 := aux_sym_9505 w.A.toAuxStruct53 B with h_step_43326
  have h_step_45040 : aux_sym_10213.aux_sym_181 = 0 := aux_sym_10207.AuxNs207.aux_eq_zero_lem_1193 B hB.1
  have h_step_40385 : aux_sym_34 (aux_sym_352 B X) aux_sym_10213 := AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_10186 B X) (aux_sym_9660 hB.1)
  have h_step_22422 : aux_sym_34 (aux_sym_352 B X) (ζ.Y X) := AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 B X) (ζ.fix X hX)
  have h_step_23395 : aux_sym_34 (aux_sym_352 B X) (aux_sym_10635.Y C) := AuxNs4868.aux_lem_28815 h_step_11593 (aux_sym_10635.fix C h_step_44638)
  have aux_sym_773 : aux_sym_34 (aux_sym_352 Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    AuxNs5947.aux_sym_459 (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_10186 Z X) (J₂.fix Z aux_sym_5944))
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 Z X) (ζ.fix X hX))
  have h_step_45349 : aux_sym_34 (aux_sym_352 Z X) (J₂.Y aux_sym_4833 ⊞₂ ζ.Y X) :=
    AuxNs5947.aux_sym_459 (AuxNs4868.aux_lem_28815 h_step_50935 (J₂.fix aux_sym_4833 h_step_26324))
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 Z X) (ζ.fix X hX))
  have aux_sym_1851 : (J₂.Y Z ⊞₂ ζ.Y X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, J₂.mean Z aux_sym_5944, ζ.mean X hX]; ring
  have aux_sym_7868 : (J₂.Y aux_sym_4833 ⊞₂ ζ.Y X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, J₂.mean aux_sym_4833 h_step_26324, ζ.mean X hX]; ring
  have c1 := dist_eq_lem_20 (w := w) h_step_27542.symm aux_sym_1851 aux_sym_7868 aux_sym_773 h_step_45349 (aux_sym_9660 hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ aux_sym_10213 = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213) :=
    aux_eq_lem_14063 h_step_8942 (J₂.mean Z aux_sym_5944) (J₂.fix Z aux_sym_5944) h_step_22422 h_step_40385
  have r2 : (J₂.Y aux_sym_4833 ⊞₂ ζ.Y X) ⊞₂ aux_sym_10213 = J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213) :=
    aux_eq_lem_14063 h_step_8516 (J₂.mean aux_sym_4833 h_step_26324) (J₂.fix aux_sym_4833 h_step_26324) h_step_22422 h_step_40385
  rw [r1, r2]
  have hcell : dist (aux_sym_10635.Y C ⊞₂ aux_sym_10213) (ζ.Y X ⊞₂ aux_sym_10213) ≤ 1 / sc.T := ζ.cell Q hQ h_step_49029 aux_sym_10635 B X h_step_39383
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213)) (J₂.Y Z ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y aux_sym_4833 ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) (J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213)) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have h_step_53135 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y aux_sym_4833 ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213) = (J₂.Y aux_sym_4833 ⊞₂ aux_sym_10635.Y C) ⊞₂ aux_sym_10213 :=
    (aux_eq_lem_14063 h_step_8516 (J₂.mean aux_sym_4833 h_step_26324) (J₂.fix aux_sym_4833 h_step_26324) h_step_23395 h_step_40385).symm
  have h_step_45126 := dist_le_of_zmod_nnreal_lem_15 hT J₂ aux_sym_10635 hab h_step_50941 h_step_53135
  rw [h_step_15050] at h_step_45126
  have t2 : dist ((J₂.Y aux_sym_4833 ⊞₂ aux_sym_10635.Y C) ⊞₂ aux_sym_10213) ((J₂.Y D ⊞₂ aux_sym_10635.Y C) ⊞₂ aux_sym_10213) ≤ 24 * sc.e + 16 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_step_45126
  have aux_sym_9222 : (J₂.Y D ⊞₂ aux_sym_10635.Y C) ⊞₂ aux_sym_10213 = (J₂.Y D ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C := by
    rw [aux_eq_lem_14063 h_step_27603 (J₂.mean D h_step_52837) (J₂.fix D h_step_52837) h_step_23395 h_step_40385, aux_sym_7494 (aux_sym_10635.Y C) aux_sym_10213,
      ← aux_eq_lem_14063 h_step_27603 (J₂.mean D h_step_52837) (J₂.fix D h_step_52837) h_step_40385 h_step_23395]
  obtain ⟨hs1, aux_sym_4074, h_step_49251⟩ := aux_le_lem_8075 hQ₂
  have h_step_14151 : H B ≤ sc.G := by
    have h1 := aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 hB.1
    rw [ZMod.card] at h1
    linarith [sc.aux_sym_10381]
  have hκ : ∀ c : ZMod Q, |((aux_sym_6518 c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ h_step_11263.ne', h_step_30784]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have aux_sym_5649 := aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 w J₂ h_step_52837 hB.1 h_step_35767 h_step_14151 aux_sym_6518 hs1 hκ
  have hfp := aux_le_lem_1682 hT aux_sym_4074 h_step_49251
  have aux_sym_8421 : dist ((J₂.Y D ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C) ((J₂.Y E ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine aux_sym_5649.trans ?_
    linarith
  have aux_sym_9739 : (J₂.Y E ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C = J₂.Y E ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213) := by
    rw [aux_eq_lem_14063 h_step_24411 (J₂.mean E h_step_28441) (J₂.fix E h_step_28441) h_step_40385 h_step_23395, aux_sym_7494 aux_sym_10213 (aux_sym_10635.Y C)]
  have h_step_24444 : ∀ ω, |((aux_sym_1850 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [aux_sym_1850, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_step_5048 : Indep B (aux_sym_1850 X) := Indep.mono hBX (aux_sym_1069.aux_lem_22342 _) (by
    intro ω ω' h; simp only [aux_sym_1850, h])
  have h_step_3873 := aux_le_lem_4354 hB h_step_5048 h_step_24444
  have h_step_26938 : ∀ ω, aux_sym_1850 C ω = aux_sym_1850 B ω + aux_sym_1850 X ω → E ω = Z ω := by
    intro ω hω
    have h_step_22505 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [aux_sym_1850] using this
    simp only [E, D, aux_sym_4833, aux_sym_76, aux_sym_1850, Function.comp, aux_sym_6518]
    rw [h_step_22505]
    ring
  have h_step_15165 : aux_sym_297 (fun ω => aux_sym_1850 E ω ≠ aux_sym_1850 Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (aux_sym_4249.AuxNs1028.AuxNs1232.aux_le_lem_3747 fun ω h => ?_) h_step_3873
    intro hω
    apply h
    simp only [aux_sym_1850] at hω ⊢
    rw [h_step_26938 ω hω]
  obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := aux_le_lem_8075 hQ
  have aux_sym_3024 := aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w J₂ J₂ h_step_28441 aux_sym_5944 aux_sym_1386 h_step_15165
  have hfq := aux_le_lem_1682 hT aux_sym_5010 hq3
  have aux_sym_7625 : dist (J₂.Y E ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) (J₂.Y Z ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine aux_sym_3024.trans ?_
    linarith
  rw [t1] at s2
  rw [aux_sym_9222] at t2
  rw [← aux_sym_9739] at aux_sym_7625
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213)) (J₂.Y Z ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) (J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (aux_sym_10635.Y C ⊞₂ aux_sym_10213)) ((J₂.Y E ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C)
    (J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C) ((J₂.Y D ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C)
    (J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213))
  have aux_sym_5663 := dist_triangle ((J₂.Y D ⊞₂ aux_sym_10213) ⊞₂ aux_sym_10635.Y C) ((J₂.Y aux_sym_4833 ⊞₂ aux_sym_10635.Y C) ⊞₂ aux_sym_10213)
    (J₂.Y aux_sym_4833 ⊞₂ (ζ.Y X ⊞₂ aux_sym_10213))
  rw [dist_comm] at aux_sym_7625 aux_sym_8421 t2
  have aux_sym_3246 := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add aux_sym_7625 (le_trans d3 (add_le_add aux_sym_8421
    (le_trans aux_sym_5663 (add_le_add t2 s2)))))))
  refine aux_sym_3246.trans (le_of_eq ?_)
  ring

theorem of_log_lem_31 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.AuxNs3805 sc Q a)
    (h_step_53617 : w.AuxNs3805 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_11747 : w.AuxNs3805 sc Q₂ a)
    {ζ : ZmodDistLogStruct2 w sc q b} (hζ : ZmodNnrealStruct ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) :
    Le (zmodDef_178 Q q) J.toAuxStruct96.toAuxStruct302 ζ.toAuxStruct302 (aux_decl_302 sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_step_34477 => ?_⟩
  have h_step_45126 : (fun o => zmodDef_178 Q q (A o) (X o)) = aux_sym_76 A (aux_sym_1850 X) := by
    funext o; simp [zmodDef_178, aux_sym_76, aux_sym_1850]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => zmodDef_178 Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ aux_decl_302 sc 1
  rw [h_step_45126]
  obtain ⟨h_step_49552, -, h_step_41636⟩ := AuxNs4868.log_le_lem_289 hT h_step_49029
  obtain ⟨-, -, h_step_51442⟩ := AuxNs4868.log_le_lem_289 hT h_step_24580
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_step_29879, h_step_54251, -⟩ := eq_of_log_nnreal_lem_2 hT h_step_49029 J
  have hY : ∀ V, h_step_29879.Y V = J.Y V := fun V => congrFun (congrArg AuxStruct302.Y h_step_54251) V
  have h_step_37853 : AuxNs2909 (aux_sym_352 A X) := h_step_34477
  obtain ⟨hA, hX, h_step_18699⟩ := aux_sym_3104.1 h_step_37853
  obtain ⟨W₀, hW, h_step_17553⟩ := aux_lem_9289 (ZMod Q₂) (Loc.aux_sym_352 hA.1 hX.1)
  obtain ⟨h_step_39244, h_step_10202⟩ := Indep.aux_sym_4519 hA h_step_18699 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : aux_sym_1797 → ZMod Q := aux_sym_76 A (aux_sym_1850 X) with h_step_26469
  have h_step_16595 : AuxNs2909 A' := h_step_39244
  have h_step_44648 : Indep A' X := h_step_10202
  have h_step_9796 : auxDef_10189 A' (aux_sym_352 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', aux_sym_76, aux_sym_1850, h1, h2]
  have h_step_1993 : auxDef_10189 (aux_sym_352 A' X) (aux_sym_352 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', aux_sym_76, aux_sym_1850, h1, h2]
  have h_step_128 : Indep W₀ (aux_sym_352 A' X) := Indep.mono h_step_17553 (aux_sym_1069.aux_lem_22342 _) h_step_1993
  have h_step_32862 : Indep (aux_sym_352 W₀ A) X := (Indep.aux_lem_58 h_step_17553 h_step_18699).1
  have h_step_1931 : Indep (aux_sym_352 W₀ A') X := (Indep.aux_lem_58 h_step_128 h_step_44648).1
  have h_step_40153 : Indep W₀ A := Indep.mono h_step_17553 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 A X)
  have h_step_32794 : Indep W₀ A' := Indep.mono h_step_128 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 A' X)
  have h_step_23400 : AuxNs2909 (aux_sym_352 W₀ A) := aux_sym_3104.2 ⟨hW, hA, h_step_40153⟩
  have h_step_8235 : AuxNs2909 (aux_sym_352 W₀ A') := aux_sym_3104.2 ⟨hW, h_step_16595, h_step_32794⟩
  set AuxNs5377 := aux_sym_9505 w.A.toAuxStruct53 W₀ with h_step_5656
  have h_step_42 : AuxNs5377.aux_sym_181 = 0 := aux_sym_10207.AuxNs207.aux_eq_zero_lem_1193 W₀ hW.1
  have h_step_5327 : aux_sym_34 (aux_sym_352 W₀ A) AuxNs5377 := AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_10186 W₀ A) (aux_sym_9660 hW.1)
  have h_step_5642 : aux_sym_34 (aux_sym_352 W₀ A') AuxNs5377 := AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_10186 W₀ A') (aux_sym_9660 hW.1)
  have fx : aux_sym_34 (aux_sym_352 A X) (J.Y A ⊞₂ ζ.Y X) :=
    AuxNs5947.aux_sym_459 (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_10186 A X) (J.fix A hA))
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 A X) (ζ.fix X hX))
  have fx' : aux_sym_34 (aux_sym_352 A X) (J.Y A' ⊞₂ ζ.Y X) :=
    AuxNs5947.aux_sym_459 (AuxNs4868.aux_lem_28815 h_step_9796 (J.fix A' h_step_16595))
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 A X) (ζ.fix X hX))
  have aux_sym_4537 : (J.Y A ⊞₂ ζ.Y X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, J.mean A hA, ζ.mean X hX]; ring
  have h_step_22784 : (J.Y A' ⊞₂ ζ.Y X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, J.mean A' h_step_16595, ζ.mean X hX]; ring
  have c0 := dist_eq_lem_20 (w := w) h_step_17553.symm aux_sym_4537 h_step_22784 fx fx' (aux_sym_9660 hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ AuxNs5377 = (J.Y A ⊞₂ AuxNs5377) ⊞₂ ζ.Y X :=
    aux_eq_lem_7826 h_step_32862 (J.mean A hA) h_step_42
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 W₀ A) (J.fix A hA)) h_step_5327 (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ AuxNs5377 = (J.Y A' ⊞₂ AuxNs5377) ⊞₂ ζ.Y X :=
    aux_eq_lem_7826 h_step_1931 (J.mean A' h_step_16595) h_step_42
      (AuxNs4868.aux_lem_28815 (aux_sym_1069.aux_sym_2975 W₀ A') (J.fix A' h_step_16595)) h_step_5642 (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := h_step_29879.cell Q₂ hQ₂ h_step_51442 h_step_11747 W₀ A h_step_23400
  have aux_sym_514 := h_step_29879.cell Q₂ hQ₂ h_step_51442 h_step_11747 W₀ A' h_step_8235
  rw [hY] at hc1 aux_sym_514
  obtain ⟨h_step_18853, h_step_12450⟩ := Indep.aux_sym_4519 hW h_step_17553 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : aux_sym_1797 → ZMod Q₂ := aux_sym_76 W₀ (aux_sym_1850 A) with h_step_35724
  have h_step_34811 : AuxNs2909 Z := h_step_18853
  have h_step_46256 : Indep Z (aux_sym_352 A X) := h_step_12450
  have h_step_24688 : Indep Z X := Indep.mono h_step_46256 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 A X)
  have h_step_27974 : AuxNs2909 (aux_sym_352 Z X) := aux_sym_3104.2 ⟨h_step_34811, hX, h_step_24688⟩
  have h_step_10891 : auxDef_10189 Z (aux_sym_352 W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, aux_sym_76, aux_sym_1850, h1, h2]
  obtain ⟨h_step_31756, -⟩ := Indep.aux_sym_4519 hW h_step_128 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : aux_sym_1797 → ZMod Q₂ := aux_sym_76 W₀ (aux_sym_1850 A') with h_step_38301
  have h_step_15483 : AuxNs2909 Z' := h_step_31756
  have h_step_45241 : auxDef_10189 Z' (aux_sym_352 W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', aux_sym_76, aux_sym_1850, h1, h2]
  have aux_sym_8244 : (h_step_11747.Y Z ⊞₂ ζ.Y X) ⊞₂ AuxNs5377 = (h_step_11747.Y Z ⊞₂ AuxNs5377) ⊞₂ ζ.Y X :=
    aux_eq_lem_7826 h_step_32862 (h_step_11747.mean Z h_step_34811) h_step_42 (AuxNs4868.aux_lem_28815 h_step_10891 (h_step_11747.fix Z h_step_34811)) h_step_5327 (ζ.fix X hX)
  have aux_sym_10718 : (h_step_11747.Y Z' ⊞₂ ζ.Y X) ⊞₂ AuxNs5377 = (h_step_11747.Y Z' ⊞₂ AuxNs5377) ⊞₂ ζ.Y X :=
    aux_eq_lem_7826 h_step_1931 (h_step_11747.mean Z' h_step_15483) h_step_42 (AuxNs4868.aux_lem_28815 h_step_45241 (h_step_11747.fix Z' h_step_15483)) h_step_5642
      (ζ.fix X hX)
  have h_step_20283 := dist_le_of_zmod_log_lem_3 hab h_step_53617 h_step_11747 (ζ := ζ) hQ h_step_41636 hQ₂ hT h_step_27974
  obtain ⟨h_step_26324, -⟩ := Indep.aux_sym_4519 h_step_34811 h_step_24688 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have h_step_18042 : AuxNs2909 (aux_sym_76 Z (aux_sym_1850 X)) := h_step_26324
  have h_step_24444 : ∀ ω, |((aux_sym_1850 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [aux_sym_1850, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_step_15336 : Indep A (aux_sym_1850 X) := Indep.mono h_step_18699 (aux_sym_1069.aux_lem_22342 _) (by
    intro ω ω' h; simp only [aux_sym_1850, h])
  have h_step_3873 := aux_le_lem_4354 hA h_step_15336 h_step_24444
  have h_step_29256 : ∀ ω, aux_sym_1850 A' ω = aux_sym_1850 A ω + aux_sym_1850 X ω → Z' ω = aux_sym_76 Z (aux_sym_1850 X) ω := by
    intro ω hω
    have h_step_22505 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [aux_sym_1850] using this
    simp only [Z', Z, aux_sym_76, aux_sym_1850]
    rw [h_step_22505]
    ring
  have h_step_39272 : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 Z (aux_sym_1850 X)) ω ≠ aux_sym_1850 Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (aux_sym_4249.AuxNs1028.AuxNs1232.aux_le_lem_3747 fun ω h => ?_) h_step_3873
    intro hω
    apply h
    simp only [aux_sym_1850] at hω ⊢
    rw [h_step_29256 ω hω]
  obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := aux_le_lem_8075 hQ
  have aux_sym_3024 := aux_sym_9833.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 w h_step_11747 h_step_11747 h_step_18042 h_step_15483 aux_sym_1386 h_step_39272
  have hfq := aux_le_lem_1682 hT aux_sym_5010 hq3
  have e1 : dist ((J.Y A ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ((h_step_11747.Y Z ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((h_step_11747.Y Z ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ((h_step_11747.Y (aux_sym_76 Z (aux_sym_1850 X)) ⊞₂ ζ.Y X) ⊞₂ AuxNs5377) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← aux_sym_8244]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_step_20283
  have aux_sym_7858 : dist ((h_step_11747.Y (aux_sym_76 Z (aux_sym_1850 X)) ⊞₂ ζ.Y X) ⊞₂ AuxNs5377) ((h_step_11747.Y Z' ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← aux_sym_10718]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine aux_sym_3024.trans ?_
    linarith
  have aux_sym_755 : dist ((h_step_11747.Y Z' ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ AuxNs5377) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact aux_sym_514
  have aux_sym_3246 := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add aux_sym_7858 aux_sym_755)))))
  refine aux_sym_3246.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have h_step_51932 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.aux_sym_2272
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have h_step_34974 : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
  have hfin := aux_le_lem_10390 hT
  linarith

end aux_sym_10207.aux_sym_7357.MeasureZmodNs109
