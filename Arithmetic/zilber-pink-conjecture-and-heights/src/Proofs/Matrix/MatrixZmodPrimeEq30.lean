module

public import Proofs.Prime.PrimeNnrealFinsetEq5
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
export _root_.aux_sym_4249.AuxNs1028 (aux_le_lem_9006)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs2364
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020 aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] (W : AuxStruct53 K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem aux_lem_5479 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_5829 W l Z = l • aux_sym_9505 W Z := rfl
omit [Field K] in
theorem aux_lem_15813 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (aux_sym_1139 : Function.Surjective f) : AuxNs2909 fun ω => f (E ω) :=
  h.comp (aux_lem_30302 (AddMonoidHom.mk' f add) aux_sym_1139)
section AuxNs1888
variable {U V : aux_sym_1797 → ZMod q}

theorem log_eq_lem_4 (h : AuxNs2909 U) : aux_sym_10020.aux_sym_2804 (aux_sym_5829 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [eq_of_nnreal_lem_545 W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem aux_lem_3356 (h : AuxNs2909 (aux_sym_352 U V)) : AuxNs2909 (U + V) :=
  aux_lem_15813 h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem aux_eq_lem_2782 (h : AuxNs2909 (aux_sym_352 U V)) : aux_sym_5829 W l U ⊞₂ aux_sym_5829 W l V = aux_sym_5829 W l (aux_sym_352 U V) := by
  rw [aux_lem_5479, aux_lem_5479, aux_lem_5479, (aux_sym_9780 (aux_sym_3104.1 h).2.2).1, aux_sym_7451]
theorem aux_eq_lem_5547 (ho : Odd q) (h : AuxNs2909 (aux_sym_352 U V)) :
    aux_sym_5829 W l (U - V) ⊞₂ aux_sym_5829 W l (U + V) = aux_sym_5829 W l U ⊞₂ aux_sym_5829 W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : AuxNs2909 (aux_sym_352 (U - V) (U + V)) := aux_lem_15813 h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [aux_eq_lem_2782 W l h, aux_eq_lem_2782 W l h', aux_sym_5829, aux_sym_5829]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := aux_sym_352 U V x) (b := aux_sym_352 U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem of_zmod_lem_84 {U' V' : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 U V)) (h' : AuxNs2909 (aux_sym_352 U' V')) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (aux_sym_5829 W l U') (aux_sym_5829 W l (U' + V')) (aux_sym_5829 W l V')) =
      aux_sym_10020.aux_sym_2804 (aux_sym_9805 p (aux_sym_5829 W l U) (aux_sym_5829 W l (U + V)) (aux_sym_5829 W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    aux_sym_1069.aux_lem_2523 h.1 h'.1 (aux_sym_1069.aux_lem_22646 h h')
  rw [show aux_decl_574 g U + aux_decl_574 g V = aux_decl_574 g (U + V) from rfl, ← aux_eq_lem_14205 W g l (aux_lem_3356 h).1,
    ← aux_eq_lem_14205 W g l (aux_sym_1069.aux_sym_9113 h).1,
    ← aux_eq_lem_14205 W g l (aux_sym_1069.aux_sym_10511 h).1, ← aux_eq_lem_11784, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804]
  exact (congrArg (dist _) (aux_sym_9332 g).symm).trans (dist_smul g _ 0)
end AuxNs1888

section AuxNs5963
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem aux_eq_lem_8384 (a : ℕ) : aux_sym_9505 W (aux_sym_271 q a) = W.F (aux_sym_1917.F (aux_sym_3124 {aux_sym_225 q a})) := by
  rw [aux_sym_9505, aux_sym_1069.iff_of_finset_lem_31.1 (aux_lem_19882 hq a)]
theorem aux_lem_2410 (a : ℕ) : aux_sym_6440.aux_sym_9799 (aux_sym_5829 W l (aux_sym_271 q a)) (l • finsetDef_215 W {aux_sym_225 q a}) := by
  rw [aux_lem_5479, aux_eq_lem_8384 hq]
  exact (W.of_finset_lem_219 _).smul l
private theorem aux_eq_zero_lem_1933 {a b : ℕ} (h : a ≠ b) :
    aux_sym_10020.aux_sym_6129 (aux_sym_5829 W l (aux_sym_271 q a)) (aux_sym_5829 W l (aux_sym_271 q b)) = 0 := by
  rw [aux_lem_5479, aux_lem_5479, aux_eq_lem_8384 hq, aux_eq_lem_8384 hq, aux_sym_3973, W.eq_zero_of_finset_lem_58 (aux_sym_1917.aux_lem_28911 le_rfl)
    (aux_sym_1917.aux_lem_28911 le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem aux_lem_6558 {a b : ℕ} (h : a ≠ b) :
    aux_sym_6440.AuxNs5301 (aux_sym_5829 W l (aux_sym_271 q a)) (l • finsetDef_215 W {aux_sym_225 q a}) (aux_sym_5829 W l (aux_sym_271 q b)) := by
  rw [(aux_lem_2410 l hq a).aux_sym_6701, aux_eq_zero_lem_1933 l hq h.symm, aux_lem_5479, aux_eq_lem_8384 hq, aux_sym_3973, finsetDef_215,
    W.eq_zero_of_finset_lem_58 (aux_sym_1917.aux_lem_28911 le_rfl) (aux_sym_1917.aux_lem_19386 le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end AuxNs5963

def aux_sym_198 (X Y Z : aux_sym_1797 → ZMod q) : Fin 4 → Fin 4 → aux_sym_1797 → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem eq_of_zmod_lem_243 (X Y Z : aux_sym_1797 → ZMod q) (i j : Fin 4) : aux_sym_198 X Y Z i j = aux_sym_198 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem log_le_of_zmod_lem_5 (hq : 2 ≤ q) (ho : Odd q) {U V : aux_sym_1797 → ZMod q} (h : AuxNs2909 (aux_sym_352 U V)) :
    aux_sym_10020.aux_sym_2804 (aux_sym_9805 2 (aux_sym_5829 W l U) (aux_sym_5829 W l (U + V)) (aux_sym_5829 W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : AuxNs2909 fun ω (α : Fin 3) => ![aux_sym_271 q 0, aux_sym_271 q 1, aux_sym_271 q 2] α ω := by
    convert aux_lem_25377 hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := aux_lem_23212 2 (aux_lem_2410 (W := W) l hq 0) (aux_lem_2410 l hq 1) (aux_lem_2410 l hq 2)
    (aux_lem_6558 l hq (by decide : 1 ≠ 0)) (aux_lem_6558 l hq (by decide : 2 ≠ 0))
    (aux_lem_6558 l hq (by decide : 2 ≠ 1)) (aux_eq_zero_lem_1933 l hq (by decide : 0 ≠ 1))
    (aux_eq_zero_lem_1933 l hq (by decide : 2 ≠ 0)) (aux_eq_zero_lem_1933 l hq (by decide : 2 ≠ 1))
  have h_step_53578 := aux_eq_zero_lem_1933 (W := W) l hq (by decide : 0 ≠ 1)
  have h_step_536 := aux_eq_zero_lem_1933 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := aux_eq_zero_lem_1933 (W := W) l hq (by decide : 1 ≠ 2)
  generalize aux_sym_271 q 0 = X at *
  generalize aux_sym_271 q 1 = Y at *
  generalize aux_sym_271 q 2 = Z at *
  have P₀ : AuxNs2909 (aux_sym_352 (X - Z) (Y - X)) := aux_lem_15813 hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : AuxNs2909 (aux_sym_352 (X - Z) (Y + Z)) := aux_lem_15813 hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : AuxNs2909 (aux_sym_352 (Y - Z) (X + Z)) := aux_lem_15813 hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : AuxNs2909 (aux_sym_352 (Y - X) (X + Z)) := aux_lem_15813 hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : AuxNs2909 (aux_sym_352 X Z) := aux_lem_15813 hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : AuxNs2909 (aux_sym_352 Y Z) := aux_lem_15813 hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : AuxNs2909 (aux_sym_352 Y X) := aux_lem_15813 hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := of_zmod_lem_84 W l 2 h P₀
  have e₁ := of_zmod_lem_84 W l 2 h P₁
  have e₂ := of_zmod_lem_84 W l 2 h P₂
  have e₃ := of_zmod_lem_84 W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := aux_le_lem_9006 W.mass (fun i j => aux_sym_5829 W l (aux_sym_198 X Y Z i j))
    fun i j => congrArg (aux_sym_5829 W l) (eq_of_zmod_lem_243 X Y Z i j)
  simp only [aux_sym_198, Matrix.cons_val] at c
  rw [aux_eq_lem_5547 W l ho A, aux_eq_lem_5547 W l ho B, aux_eq_lem_5547 W l ho C,
    aux_sym_7494 (aux_sym_5829 W l Y) (aux_sym_5829 W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : aux_sym_1797 → ZMod q} (hE : AuxNs2909 E) => log_eq_lem_4 W l hE
  linarith [aux_eq_lem_15214 (aux_sym_5829 W l X) (aux_sym_5829 W l Z), aux_eq_lem_15214 (aux_sym_5829 W l Y) (aux_sym_5829 W l Z),
    aux_eq_lem_15214 (aux_sym_5829 W l X) (aux_sym_5829 W l Y), n (aux_sym_1069.aux_sym_9113 A),
    n (aux_sym_1069.aux_sym_10511 A), n (aux_sym_1069.aux_sym_9113 B),
    n (aux_sym_1069.aux_sym_9113 P₀), n (aux_sym_1069.aux_sym_10511 P₀),
    n (aux_sym_1069.aux_sym_10511 P₁), n (aux_sym_1069.aux_sym_9113 P₂),
    n (aux_sym_1069.aux_sym_10511 P₂), n (aux_lem_3356 C)]
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028.AuxNs2364
