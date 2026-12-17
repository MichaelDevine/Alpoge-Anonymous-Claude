module

public import Proofs.Finset.FinsetMod19

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448
open Flat (aux_sym_9435)

theorem aux_eq_lem_9962 {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → AuxNs119) (z : Fin 2 → M) :
    (aux_sym_10314.aux_sym_303 M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [aux_sym_10314.aux_sym_303, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem aux_eq_zero_lem_385 {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → AuxNs119) (z) :
    (aux_sym_10314.aux_sym_303 M y).aux_decl_350 z = 0 := by
  simp [aux_sym_10314.aux_decl_350, aux_sym_10314.aux_sym_303]

theorem aux_lem_24209 (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : AuxNs119) :
    (aux_sym_10314.aux_sym_303 M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (aux_sym_10314.aux_sym_303 M ![p, q]).T (fun _ => m) = 1 := by simp [aux_sym_10314.aux_sym_303]
  rw [aux_sym_10314.exp_eq_lem_79 F G fun h => by rw [h] at h1; exact zero_ne_one h1, aux_sym_10314.log_card_eq_lem_10, dist_eq_lem_102]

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
  refine AuxNs451.aux_lem_8390 (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem option_lem : (aux_sym_5050 (Option J) X).AuxNs451 (X ⊞ aux_sym_5050 J X) := by
  refine AuxNs451.aux_lem_8390 (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem option_lem_12 : (X ⊞ aux_sym_5050 J X).AuxNs451 (aux_sym_5050 (Option J) X) := by
  refine AuxNs451.aux_lem_8390 (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem exp_log_eq_lem [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (aux_sym_5050 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (aux_sym_10314.aux_sym_303 J ![(0 : AuxNs119), !₂[0, h]]).mul (X.auxDef_12847 h s)
  let r : (∀ v, ((aux_sym_5050 J X).auxDef_12847 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x aux_sym_7379.o).1, (x aux_sym_7379.z).1] i | .inr .o => (x aux_sym_7379.o).2 | .inr .z => (x aux_sym_7379.z).2
    | .inr .t => x aux_sym_7379.t | .inr (.aux_sym_8526 l) => x (aux_sym_7379.aux_sym_8526 l)
  have key := aux_lem_5508 (a := (aux_sym_5050 J X).auxDef_12847 h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [aux_sym_10314.aux_eq_lem_6110, aux_lem_24209, dist_eq_lem_47 hh]
    exact hb ▸ le_antisymm (key.1.aux_lem_7908 F hG) (key.2.aux_lem_7908 F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx aux_sym_7379.o rfl); exact congrArg (·.1) (hx aux_sym_7379.z rfl)]
    exacts [congrArg (·.2) (hx aux_sym_7379.o rfl), congrArg (·.2) (hx aux_sym_7379.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.aux_sym_8526 _))]
  · intro x
    by_cases hx : (x aux_sym_7379.o).1 = (x aux_sym_7379.z).1 <;>
      simp [b, r, aux_sym_10314.mul, aux_sym_10314.aux_sym_303, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .aux_sym_8526 l => x' (.inr (.aux_sym_8526 l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [aux_sym_10314.aux_decl_350, b, aux_sym_10314.mul]; erw [Fintype.sum_sum_type]; simp [aux_sym_10314.aux_sym_303, r, aux_sym_7379.sum_eq]
end aux_sym_5050

theorem exp_log_le_lem_87 [Nonempty K] (P : aux_sym_10453 H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.aux_sym_3228 K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.auxDef_12847 h h).mul (aux_sym_10314.aux_sym_303 K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.aux_sym_3228 K).auxDef_12847 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x aux_sym_7379.o | .inl .z => (x aux_sym_7379.z).1.1 | .inl .t => (x aux_sym_7379.z).1.2
    | .inl (.aux_sym_8526 l) => x (aux_sym_7379.aux_sym_8526 l) | .inr i => ![(x aux_sym_7379.z).2, x aux_sym_7379.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [aux_sym_10314.aux_eq_lem_6110, aux_lem_24209, dist_eq_lem_74 hs]
  refine hb ▸ (aux_lem_31326 (a := (P.aux_sym_3228 K).auxDef_12847 h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).aux_lem_7908 F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx aux_sym_7379.z rfl); exact hx aux_sym_7379.t rfl]
    exacts [hx aux_sym_7379.o rfl, congrArg (·.1.1) (hx aux_sym_7379.z rfl), congrArg (·.1.2) (hx aux_sym_7379.z rfl),
      hx _ rfl]
  · by_cases hx : (x aux_sym_7379.z).2 = x aux_sym_7379.t <;>
      simp [b, r, aux_sym_10314.mul, aux_sym_10314.aux_sym_303, Fin.forall_fin_two, hx, eq_comm]
  · simp only [aux_sym_10314.aux_decl_350, b, aux_sym_10314.mul]; erw [Fintype.sum_sum_type]; simp [aux_sym_10314.aux_sym_303, r, aux_sym_7379.sum_eq]

open Classical in
@[reducible] def aux_sym_21 (H : AuxNs3734) (K : Type) [Fintype K] : aux_sym_10453 H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_log_le_lem_114 [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (aux_sym_21 H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (aux_sym_10314.aux_sym_303 K ![(0 : AuxNs119), !₂[0, s]]).T x =
      (aux_sym_21 H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [aux_eq_lem_9962]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (aux_lem_31326 (a := aux_sym_10314.aux_sym_303 K ![(0 : AuxNs119), !₂[0, s]]) (b := (aux_sym_21 H K).auxDef_12847 h s)
    (fun (x : Fin 2 → K) => aux_sym_7379.auxDef_202 (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).aux_lem_7908 F hG
  · rwa [aux_lem_24209, dist_eq_lem_47 hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [aux_eq_zero_lem_385]; exact (aux_eq_lem_8297 (K := K) (aux_sym_21 H K) h s _ _ _).ge

open Classical in
@[reducible] def aux_sym_283 (H : AuxNs3734) (k₀ : K) (g : ℝ) : aux_sym_10453 H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem aux_lem_10087 (k₀ : K) (g : ℝ) (hG : 0 < G) : (aux_sym_283 H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (aux_sym_10314.aux_sym_303 (V := Empty) Unit Empty.elim).up g
  have h1 : (aux_sym_10314.aux_sym_303 (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [aux_sym_10314.aux_sym_303]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.exp_eq_lem_79 F G fun h => by rw [h] at h1; exact zero_ne_one h1, aux_sym_10314.log_card_eq_lem_10]
    simp
  have key : a.aux_sym_7606 ((aux_sym_283 H k₀ g).auxDef_12847 h s) ∧ ((aux_sym_283 H k₀ g).auxDef_12847 h s).aux_sym_7606 a := by
    refine aux_lem_5508 (fun _ => aux_sym_7379.auxDef_202 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, aux_sym_10314.up, aux_sym_10314.aux_sym_303, aux_sym_7379.auxDef_202])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := aux_sym_7379.aux_lem_25038 x
      have : k = k₀ ∧ y = H.blank := by by_contra aux_sym_8036; exact hx (by simp [aux_sym_7379.auxDef_202, aux_sym_8036])
      rw [this.1, this.2]
    · rw [aux_eq_lem_8297]; simp [a, aux_sym_10314.aux_decl_350, aux_sym_10314.up, aux_sym_10314.aux_sym_303]
  exact ha ▸ le_antisymm (key.2.aux_lem_7908 F hG) (key.1.aux_lem_7908 F hG)

theorem aux_le_lem_2195 (P : aux_sym_10453 H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (aux_lem_31326 (a := P.auxDef_12847 h s) (b := P.auxDef_12847 h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).aux_lem_7908 F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
