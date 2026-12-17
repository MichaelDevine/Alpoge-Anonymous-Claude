module

public import Proofs.Finset.FinsetOptionSumEq6

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
open Flat (aux_sym_9435)
variable {H : AuxNs3734} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def aux_sym_2102 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem aux_lt_lem_1150 (R G : ℝ) : 0 < aux_sym_2102 R G := Real.exp_pos _

theorem exp_log_le_of_norm_lem_5 {Q : Type} [Fintype Q] (q : Q → AuxNs119) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((aux_sym_9435 (Sum.elim (fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) q) -
      aux_sym_9435 fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) * Real.log (Fintype.card Bool) / G) ≤
      aux_sym_2102 R G := by
  have hV := le_of_norm_lem_10 (Sum.elim (fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) q) hh hR (by
    rintro (⟨v, aux_sym_6589⟩ | p)
    · simp only [aux_sym_5163, mem_insert, mem_singleton] at aux_sym_6589
      rcases aux_sym_6589 with rfl | rfl
      · exact .inl (by simpa [AuxNs3734.aux_sym_195] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.aux_le_lem_9664 hh s
  rw [aux_sym_2102, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def auxDef_4387 (P : aux_sym_10453 H K') (Z : aux_sym_10453 H K) (h s : ℝ) : aux_sym_10314 :=
  ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s).auxDef_14259 .o fun x => (aux_sym_111 P h (aux_sym_5829 (aux_decl_669 H K) Z h s .o x)).aux_sym_9299 F

theorem aux_ne_zero_lem_95 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) : ∀ m, (aux_sym_111 P h m).T ≠ 0
  | false => aux_ne_zero_lem_590
  | true => hP

private theorem aux_le_lem_8716 (a : aux_sym_10314) : 0 ≤ aux_sym_10314.ex F G a := by
  unfold aux_sym_10314.ex; split_ifs <;> positivity

theorem le_of_norm_lem_21 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) (Z : aux_sym_10453 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.aux_sym_3228 K ⊞ Z).ex F h s G ≤ (auxDef_4387 F P Z h s).ex F G * aux_sym_2102 R G := by
  have h1 : ((P.aux_sym_3228 K ⊞ Z).auxDef_12847 h s).aux_sym_7606 (auxDef_12238 P Z h s) := aux_sym_10314.aux_lem_31727 _ _ _ _
  refine ((h1.trans (aux_lem_25801 P Z h s).1).aux_lem_7908 F hG).trans ?_
  refine (aux_sym_10314.exp_log_le_of_finset_lem_2 F _ _ _ (aux_lem_14896 (aux_decl_669 H K) Z h s) (v₀ := .o) (by simp [aux_sym_5163])
    (aux_sym_111 P h) (aux_ne_zero_lem_95 hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (aux_le_lem_8716 F _))
  refine exp_log_le_of_norm_lem_5 _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [aux_sym_111, AuxNs3734.aux_sym_195] using hR)
    | aux_sym_8526 l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem le_of_norm_lem_20 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) (Z : aux_sym_10453 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (auxDef_4387 F P Z h s).ex F G ≤ (P.aux_sym_3228 K ⊞ Z).ex F h s G * aux_sym_2102 R G := by
  refine (aux_sym_10314.aux_le_lem_2903 F ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s) .o (aux_sym_5829 (aux_decl_669 H K) Z h s .o) (aux_sym_111 P h)
    (aux_ne_zero_lem_95 hP) hG).trans (((aux_lem_25801 P Z h s).2.aux_lem_7908 F hG).trans ?_)
  exact (aux_sym_10314.exp_log_le_of_finset_lem_3 F _ _ _ (aux_lem_14896 (P.aux_sym_3228 K) Z h s) (v₀ := .o) (by simp [aux_sym_5163]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (exp_log_le_of_norm_lem_5 _ hG hh hR fun l => .inl (hd l))
      (aux_le_lem_8716 F _))

theorem aux_lem_15967 {P : aux_sym_10453 H K'} {P' : aux_sym_10453 H K''} (aux_sym_6589 : (P.auxDef_12847 h h).aux_sym_9299 F ≤ (P'.auxDef_12847 h h).aux_sym_9299 F)
    (Z : aux_sym_10453 H K) : (auxDef_4387 F P Z h s).aux_sym_7606 (auxDef_4387 F P' Z h s) := by
  refine aux_lem_31326 id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (aux_sym_111 P h b).aux_sym_9299 F ≤ (aux_sym_111 P' h b).aux_sym_9299 F
    | false => le_rfl
    | true => aux_sym_6589
  simp only [auxDef_4387, aux_sym_10314.aux_decl_350, aux_sym_10314.auxDef_14259, aux_sym_10314.aux_sym_5931, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem of_norm_lem_2 {P : aux_sym_10453 H K'} {P' : aux_sym_10453 H K''} (hP : (P.auxDef_12847 h h).T ≠ 0)
    (aux_sym_6589 : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (aux_sym_2102 R G ^ 2) (P.aux_sym_3228 K) (P'.aux_sym_3228 K) := by
  have hP' : (P'.auxDef_12847 h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((aux_sym_10314.aux_lem_17856 F h hP).trans_le aux_sym_6589).trans_eq (ite_eq_left e : aux_sym_10314.ex F h _ = 0))
  have hrv : (P.auxDef_12847 h h).aux_sym_9299 F ≤ (P'.auxDef_12847 h h).aux_sym_9299 F := by
    rw [aux_sym_10453.ex, aux_sym_10453.ex] at aux_sym_6589
    simpa [aux_sym_10314.ex, hP, hP', div_le_div_iff_of_pos_right hh] using aux_sym_6589
  intro Z
  calc _ ≤ _ := le_of_norm_lem_21 F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((aux_lem_15967 F hrv Z).aux_lem_7908 F hG).trans
      (le_of_norm_lem_20 F hP' Z hG hh.le hR hd)) (aux_lt_lem_1150 R G).le
    _ = _ := by ring

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
