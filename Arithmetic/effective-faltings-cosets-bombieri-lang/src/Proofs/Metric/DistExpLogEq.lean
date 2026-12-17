module

public import Proofs.Finset.FinsetMod19

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

theorem aux_eq_lem_9962 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → AuxNs119) (z : Fin 2 → M) :
    (aux_sym_10314.aux_sym_303 M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem aux_eq_zero_lem_385 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → AuxNs119) (z) : (aux_sym_10314.aux_sym_303 M y).aux_decl_350 z = 0 := by
  simp [aux_sym_10314.aux_decl_350, aux_sym_10314.aux_sym_303]

theorem aux_eq_lem_16271 (a b : aux_sym_10314) (z) : (a.mul b).aux_decl_350 z = a.aux_decl_350 (fun v => z (.inl v)) + b.aux_decl_350 fun v => z (.inr v) := by
  have : (a.mul b).aux_decl_350 z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.aux_sym_6643 + b.aux_sym_6643) :=
    congrArg (· + (a.aux_sym_6643 + b.aux_sym_6643)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [aux_sym_10314.aux_decl_350]
  ring

theorem aux_lem_24209 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : AuxNs119) :
    (aux_sym_10314.aux_sym_303 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (aux_sym_10314.aux_sym_303 M ![p, q]).T ≠ 0 := fun h => by
    have := (aux_eq_lem_9962 _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [aux_sym_10314.ex, ite_eq_right h0, aux_sym_10314.log_card_eq_lem_10, dist_eq_lem_102]

namespace aux_sym_10453
variable {H : AuxNs3734} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def aux_sym_5050 (J : Type) [Fintype J] (X : aux_sym_10453 H K) : aux_sym_10453 H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section aux_sym_5050
variable {J J' : Type} [Fintype J] [Fintype J'] (X : aux_sym_10453 H K)

omit [Fintype K] in
theorem aux_lem_6288 (e : J → J') (he : Function.Injective e) : (aux_sym_5050 J X).AuxNs451 (aux_sym_5050 J' X) := by
  classical
  exact .aux_lem_8390 (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem option_lem : (aux_sym_5050 (Option J) X).AuxNs451 (X ⊞ aux_sym_5050 J X) := by
  classical
  refine .aux_lem_8390 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem option_lem_12 : (X ⊞ aux_sym_5050 J X).AuxNs451 (aux_sym_5050 (Option J) X) := by
  classical
  refine .aux_lem_8390 (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem exp_log_eq_lem [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (aux_sym_5050 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : aux_sym_10314 := (aux_sym_10314.aux_sym_303 J ![0, !₂[0, h]]).mul (X.auxDef_12847 h s)
  let r : (∀ v, ((aux_sym_5050 J X).auxDef_12847 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (aux_sym_7379.auxDef_202 (x .o).2 (x .z).2 (x .t) fun l => x (.aux_sym_8526 l))
  have key : ((aux_sym_5050 J X).auxDef_12847 h s).aux_sym_7606 b ∧ b.aux_sym_7606 ((aux_sym_5050 J X).auxDef_12847 h s) := by
    refine aux_lem_5508 r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.aux_sym_8526 l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.aux_sym_8526 l))]
    · refine Eq.trans ?_ (congrArg (· * _) (aux_eq_lem_9962 _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨aux_sym_7379.auxDef_202 (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.aux_sym_8526 l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
      rw [sum_eq_lem_255, aux_eq_lem_16271]
      exact ((congrArg₂ (· + ·) (aux_eq_zero_lem_385 _ _) (sum_eq_lem_255 X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.aux_lem_7908 F hG) (key.2.aux_lem_7908 F hG)).trans ?_
  rw [aux_sym_10314.aux_eq_lem_6110, aux_lem_24209, dist_eq_lem_47 hh]
end aux_sym_5050

theorem exp_log_le_lem_87 [Nonempty K] (P : aux_sym_10453 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.aux_sym_3228 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : aux_sym_10314 := (P.auxDef_12847 h h).mul (aux_sym_10314.aux_sym_303 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.aux_sym_3228 K).auxDef_12847 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (aux_sym_7379.auxDef_202 (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.aux_sym_8526 l)) ![(x .z).2, x .t]
  have key : ((P.aux_sym_3228 K).auxDef_12847 h s).aux_sym_7606 b := by
    refine aux_lem_31326 r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.aux_sym_8526 l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (aux_eq_lem_9962 _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
      rw [sum_eq_lem_255, aux_eq_lem_16271]
      exact ((congrArg₂ (· + ·) (sum_eq_lem_255 P h h a c.1.1 c.1.2 x) (aux_eq_zero_lem_385 _ _)).trans (add_zero _)).ge
  refine (key.aux_lem_7908 F hG).trans_eq ?_
  rw [aux_sym_10314.aux_eq_lem_6110, aux_lem_24209, dist_eq_lem_74 hs]

open Classical in
@[reducible] def aux_sym_21 (H : AuxNs3734) (K : Type) [Fintype K] : aux_sym_10453 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_log_le_lem_114 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (aux_sym_21 H K).ex F h s G := by
  classical
  have key : (aux_sym_10314.aux_sym_303 K ![0, !₂[0, s]]).aux_sym_7606 ((aux_sym_21 H K).auxDef_12847 h s) := by
    refine aux_lem_31326 (fun x : Fin 2 → K => aux_sym_7379.auxDef_202 (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (aux_eq_lem_9962 _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (aux_eq_zero_lem_385 _ _).trans_le (aux_eq_lem_8297 (aux_sym_21 H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.aux_lem_7908 F hG)
  rw [aux_lem_24209, dist_eq_lem_47 hs]

open Classical in
@[reducible] def aux_sym_283 (H : AuxNs3734) (k₀ : K) (g : ℝ) : aux_sym_10453 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem aux_lem_10087 (k₀ : K) (g : ℝ) (hG : 0 < G) : (aux_sym_283 H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : aux_sym_10314 := (aux_sym_10314.aux_sym_303 (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, aux_sym_10314.up, aux_sym_10314.aux_sym_303]
  have hx : ((aux_sym_283 H k₀ g).auxDef_12847 h s).T (aux_sym_7379.auxDef_202 () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.aux_sym_7606 ((aux_sym_283 H k₀ g).auxDef_12847 h s) ∧ ((aux_sym_283 H k₀ g).auxDef_12847 h s).aux_sym_7606 b := by
    refine aux_lem_5508 (fun _ => aux_sym_7379.auxDef_202 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := aux_sym_7379.aux_lem_25038 x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [aux_eq_lem_8297]
      simp [b, aux_sym_10314.aux_decl_350, aux_sym_10314.up, aux_sym_10314.aux_sym_303]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.aux_lem_7908 F hG) (key.1.aux_lem_7908 F hG)).trans ?_
  rw [aux_sym_10314.ex, ite_eq_right h0, aux_sym_10314.aux_eq_lem_4006, aux_sym_10314.log_card_eq_lem_10]
  simp

theorem aux_le_lem_2195 (P : aux_sym_10453 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (aux_lem_31326 (a := P.auxDef_12847 h s) (b := P.auxDef_12847 h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).aux_lem_7908 F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.aux_sym_8526 l) rfl]

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
