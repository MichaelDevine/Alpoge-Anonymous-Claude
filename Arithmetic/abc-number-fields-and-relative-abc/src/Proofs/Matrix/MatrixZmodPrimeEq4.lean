module

public import Proofs.Prime.PrimeNnrealFinsetEq2
public import Proofs.Measure.MeasureFilterDistExists2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2364
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem aux_lem_5479 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_5829 W l Z = l • aux_sym_9505 W Z := rfl

omit [Field K] in
theorem aux_lem_15813 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (aux_sym_1139 : Function.Surjective f) : AuxNs2909 fun ω => f (E ω) :=
  h.comp (aux_lem_30302 (AddMonoidHom.mk' f add) aux_sym_1139)

section AuxNs1888
variable {U V : aux_sym_1797 → ZMod q}

theorem log_eq_lem_4 (h : AuxNs2909 U) : aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [eq_of_nnreal_lem_545 W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem aux_lem_3356 (h : AuxNs2909 (aux_sym_352 U V)) : AuxNs2909 (U + V) :=
  aux_lem_15813 h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem aux_eq_lem_2782 (h : AuxNs2909 (aux_sym_352 U V)) : aux_sym_5829 W l U ⊞₂ aux_sym_5829 W l V = aux_sym_5829 W l (aux_sym_352 U V) := by
  rw [aux_lem_5479, aux_lem_5479, aux_lem_5479, (aux_sym_9780 (aux_sym_3104.1 h).2.2).1, aux_sym_7451]

theorem aux_eq_lem_5547 (ho : Odd q) (h : AuxNs2909 (aux_sym_352 U V)) :
    aux_sym_5829 W l (U - V) ⊞₂ aux_sym_5829 W l (U + V) = aux_sym_5829 W l U ⊞₂ aux_sym_5829 W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have aux_sym_4795 : AuxNs2909 (aux_sym_352 (U - V) (U + V)) := aux_lem_15813 h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [aux_eq_lem_2782 W l aux_sym_4795, aux_eq_lem_2782 W l h, aux_lem_5479, aux_lem_5479]
  exact congrArg _ (aux_eq_lem_12077 (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem of_zmod_lem_84 {U' V' : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 U V)) (h' : AuxNs2909 (aux_sym_352 U' V')) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (aux_sym_5829 W l U') (aux_sym_5829 W l (U' + V')) (aux_sym_5829 W l V')) =
      aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (aux_sym_5829 W l U) (aux_sym_5829 W l (U + V)) (aux_sym_5829 W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : aux_decl_574 g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : aux_decl_574 g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := aux_sym_3104.1 h
  rw [← aux_eq_lem_14205 W g l hU.1, ← aux_eq_lem_14205 W g l hV.1, show aux_decl_574 g U + aux_decl_574 g V = aux_decl_574 g (U + V) from rfl,
    ← aux_eq_lem_14205 W g l (aux_lem_3356 h).1, ← aux_eq_lem_11784, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← _root_.dist_smul g (aux_sym_9805 p _ _ _), aux_sym_9332]
end AuxNs1888

section AuxNs5963
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem aux_eq_lem_8384 (a : ℕ) : aux_sym_9505 W (aux_sym_271 q a) = W.F (aux_sym_1917.F (aux_sym_3124 {aux_sym_225 q a})) :=
  congrArg (fun Y => W.F (aux_sym_1917.F Y)) (aux_lem_19882 hq a)

theorem aux_lem_2410 (a : ℕ) : aux_sym_6440.aux_sym_9799 (aux_sym_5829 W l (aux_sym_271 q a)) (l • finsetDef_215 W {aux_sym_225 q a}) := by
  rw [aux_lem_5479, aux_eq_lem_8384 hq]
  exact (W.of_finset_lem_219 _).smul l

theorem aux_lem_6558 {a b : ℕ} (h : a ≠ b) :
    aux_sym_6440.AuxNs5301 (aux_sym_5829 W l (aux_sym_271 q a)) (l • finsetDef_215 W {aux_sym_225 q a}) (aux_sym_5829 W l (aux_sym_271 q b)) := by
  have hd : Disjoint ({aux_sym_225 q a} : Finset aux_sym_247) {aux_sym_225 q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have aux_sym_10934 := W.of_finset_lem_40 aux_sym_1917.aux_lem_14245 (aux_sym_1917.aux_lem_28911 (Y := aux_sym_3124 {aux_sym_225 q b}) le_rfl) hd
  rw [aux_sym_1917.add_comm', aux_sym_1917.aux_sym_627] at aux_sym_10934
  rw [aux_lem_5479, aux_lem_5479, aux_eq_lem_8384 hq, aux_eq_lem_8384 hq]
  exact (W.of_finset_lem_219 _).of_nnreal_lem_149 ((W.of_finset_lem_219 _).aux_sym_5039 aux_sym_10934 l) l
end AuxNs5963

def aux_sym_198 (X Y Z : aux_sym_1797 → ZMod q) : Fin 4 → Fin 4 → aux_sym_1797 → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem eq_of_zmod_lem_243 (X Y Z : aux_sym_1797 → ZMod q) (i j : Fin 4) : aux_sym_198 X Y Z i j = aux_sym_198 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem log_le_of_zmod_lem_5 (hq : 2 ≤ q) (ho : Odd q) {U V : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 U V)) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (aux_sym_5829 W l U) (aux_sym_5829 W l (U + V)) (aux_sym_5829 W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have aux_sym_4795 : AuxNs2909 fun ω (α : Fin 3) => aux_sym_271 q α ω := aux_lem_25377 hq Fin.valEmbedding
  set X := aux_sym_271 q 0
  set Y := aux_sym_271 q 1
  set Z := aux_sym_271 q 2
  have p₀ : AuxNs2909 (aux_sym_352 (X - Z) (Y - X)) := aux_lem_15813 aux_sym_4795 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : AuxNs2909 (aux_sym_352 (X - Z) (Y + Z)) := aux_lem_15813 aux_sym_4795 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : AuxNs2909 (aux_sym_352 (Y - Z) (X + Z)) := aux_lem_15813 aux_sym_4795 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : AuxNs2909 (aux_sym_352 (Y - X) (X + Z)) := aux_lem_15813 aux_sym_4795 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have h_step_41888 : AuxNs2909 (aux_sym_352 X Z) := aux_lem_15813 aux_sym_4795 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have h_step_29454 : AuxNs2909 (aux_sym_352 Y Z) := aux_lem_15813 aux_sym_4795 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have h_step_7287 : AuxNs2909 (aux_sym_352 Y X) := aux_lem_15813 aux_sym_4795 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := of_zmod_lem_84 W l 2 h p₀
  have t₁ := of_zmod_lem_84 W l 2 h p₁
  have t₂ := of_zmod_lem_84 W l 2 h p₂
  have t₃ := of_zmod_lem_84 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : aux_sym_1797 → ZMod q}, AuxNs2909 (aux_sym_352 A B) → aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => log_eq_lem_4 W l (aux_sym_3104.1 h).1
  have snd : ∀ {A B : aux_sym_1797 → ZMod q}, AuxNs2909 (aux_sym_352 A B) → aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => log_eq_lem_4 W l (aux_sym_3104.1 h).2.1
  have aux_sym_8686 : ∀ {A B : aux_sym_1797 → ZMod q}, AuxNs2909 (aux_sym_352 A B) → aux_sym_10020.aux_sym_6129 (aux_sym_5829 W l A) (aux_sym_5829 W l B) = 0 := fun h => by
    rw [aux_lem_5479, aux_lem_5479, aux_sym_3973, (aux_sym_9780 (aux_sym_3104.1 h).2.2).2, mul_zero]
  have h₀ := aux_lem_23212 2 (aux_lem_2410 (W := W) l hq 0) (aux_lem_2410 l hq 1) (aux_lem_2410 l hq 2)
    (aux_lem_6558 l hq (by decide)) (aux_lem_6558 l hq (by decide)) (aux_lem_6558 l hq (by decide))
    ((aux_sym_10020.aux_sym_876 _ _).trans (aux_sym_8686 h_step_7287)) ((aux_sym_10020.aux_sym_876 _ _).trans (aux_sym_8686 h_step_41888))
    ((aux_sym_10020.aux_sym_876 _ _).trans (aux_sym_8686 h_step_29454))
  have count := aux_le_lem_9006 W.mass (fun i j => aux_sym_5829 W l (aux_sym_198 X Y Z i j)) fun i j => by rw [eq_of_zmod_lem_243]
  simp only [aux_sym_198, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, aux_eq_lem_5547 W l ho h_step_41888, aux_eq_lem_5547 W l ho h_step_29454, aux_eq_lem_5547 W l ho h_step_7287,
    aux_sym_7494 (aux_sym_5829 W l Y) (aux_sym_5829 W l X), h₀, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_8686 h_step_41888, aux_sym_8686 h_step_29454,
    aux_sym_10020.aux_sym_876, aux_sym_8686 h_step_7287, fst h_step_41888, fst h_step_29454, snd h_step_41888, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    log_eq_lem_4 W l (aux_lem_3356 h_step_7287)] at count
  linarith

end aux_sym_4249.AuxNs1028.AuxNs2364
