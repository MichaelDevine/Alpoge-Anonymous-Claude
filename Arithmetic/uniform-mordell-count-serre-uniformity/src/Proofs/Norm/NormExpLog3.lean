module

public import Proofs.Finset.FinsetOptionSumEq3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
open Flat (aux_sym_9435)
variable {H : AuxNs3734} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def aux_sym_2102 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem aux_lt_lem_1150 (R G : ℝ) : 0 < aux_sym_2102 R G := Real.exp_pos _

theorem exp_log_le_of_norm_lem_5 {Q : Type} [Fintype Q] (q : Q → AuxNs119) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((aux_sym_9435 (Sum.elim (fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) q) - aux_sym_9435 fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) *
      Real.log (Fintype.card Bool) / G) ≤ aux_sym_2102 R G := by
  have h1 : aux_sym_9435 (Sum.elim (fun v : aux_sym_5163 H.L => H.aux_sym_195 h s v) q) ≤ h + Real.pi * R := by
    refine le_of_norm_lem_10 _ hh hR ?_
    rintro (⟨v, aux_sym_6589⟩ | p)
    · simp only [aux_sym_5163, mem_insert, mem_singleton] at aux_sym_6589
      rcases aux_sym_6589 with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.aux_le_lem_9664 hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [aux_sym_2102, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def auxDef_4387 (P : aux_sym_10453 H K') (Z : aux_sym_10453 H K) (h s : ℝ) : aux_sym_10314 :=
  ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s).auxDef_14259 .o fun x => (aux_sym_111 P h (aux_sym_5829 (aux_decl_669 H K) Z h s .o x)).aux_sym_9299 F

theorem aux_ne_zero_lem_95 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) : ∀ m, (aux_sym_111 P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [aux_ne_zero_lem_590, hP]

theorem le_of_norm_lem_21 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) (Z : aux_sym_10453 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.aux_sym_3228 K ⊞ Z).ex F h s G ≤ (auxDef_4387 F P Z h s).ex F G * aux_sym_2102 R G := by
  have h1 := ((aux_sym_10314.aux_lem_31727 ((P.aux_sym_3228 K ⊞ Z).auxDef_12847 h s) .o (aux_sym_5829 (P.aux_sym_3228 K) Z h s .o) H.d).trans
    (aux_lem_25801 P Z h s).1).aux_lem_7908 F hG
  have h2 := aux_sym_10314.exp_log_le_of_finset_lem_2 F ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s) (aux_sym_5163 H.L) (aux_sym_5829 (aux_decl_669 H K) Z h s) (aux_lem_14896 _ _ h s) aux_mem_lem_321
    (aux_sym_111 P h) (aux_ne_zero_lem_95 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (exp_log_le_of_norm_lem_5 _ hG hh hR ?_) (aux_sym_10314.aux_le_lem_863 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem le_of_norm_lem_20 {P : aux_sym_10453 H K'} (hP : (P.auxDef_12847 h h).T ≠ 0) (Z : aux_sym_10453 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (auxDef_4387 F P Z h s).ex F G ≤ (P.aux_sym_3228 K ⊞ Z).ex F h s G * aux_sym_2102 R G := by
  have h1 := aux_sym_10314.aux_le_lem_2903 F ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s) .o (aux_sym_5829 (aux_decl_669 H K) Z h s .o) (aux_sym_111 P h) (aux_ne_zero_lem_95 hP) hG
  have h2 := aux_sym_10314.exp_log_le_of_finset_lem_3 F ((P.aux_sym_3228 K ⊞ Z).auxDef_12847 h s) (aux_sym_5163 H.L) (aux_sym_5829 (P.aux_sym_3228 K) Z h s) (aux_lem_14896 _ _ h s) aux_mem_lem_321 H.d hG
  exact h1.trans (((aux_lem_25801 P Z h s).2.aux_lem_7908 F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (exp_log_le_of_norm_lem_5 _ hG hh hR fun l => .inl (hd l)) (aux_sym_10314.aux_le_lem_863 F _ _))))

theorem aux_lem_15967 {P : aux_sym_10453 H K'} {P' : aux_sym_10453 H K''} (aux_sym_6589 : (P.auxDef_12847 h h).aux_sym_9299 F ≤ (P'.auxDef_12847 h h).aux_sym_9299 F) (Z : aux_sym_10453 H K) :
    (auxDef_4387 F P Z h s).aux_sym_7606 (auxDef_4387 F P' Z h s) := by
  refine aux_lem_31326 id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => aux_eq_lem_8777 ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
  rcases a with a | a
  exacts [aux_sym_6589, le_rfl]

theorem of_norm_lem_2 {P : aux_sym_10453 H K'} {P' : aux_sym_10453 H K''} (hP : (P.auxDef_12847 h h).T ≠ 0) (aux_sym_6589 : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (aux_sym_2102 R G ^ 2) (P.aux_sym_3228 K) (P'.aux_sym_3228 K) := by
  intro Z
  have hP' : (P'.auxDef_12847 h h).T ≠ 0 := fun h0 => (aux_sym_10314.aux_lem_17856 F h hP).not_ge (aux_sym_6589.trans_eq (ite_eq_left h0))
  have hv' : (P.auxDef_12847 h h).aux_sym_9299 F ≤ (P'.auxDef_12847 h h).aux_sym_9299 F := by
    rwa [ex, ex, aux_sym_10314.ex, aux_sym_10314.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at aux_sym_6589
  have h1 := le_of_norm_lem_21 F (s := s) hP Z hG hh.le hR hd
  have h2 := ((aux_lem_15967 F (s := s) hv' Z).aux_lem_7908 F hG).trans (le_of_norm_lem_20 F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (aux_lt_lem_1150 R G).le).trans_eq ?_)
  ring

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
