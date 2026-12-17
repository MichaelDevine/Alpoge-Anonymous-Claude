module

public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasureZmodPrime157
import Proofs.Finset.NnrealFinset20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5838
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs6234
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def AuxNs2008 (x y : aux_sym_6687 W n) : Prop :=
  ∀ L L', AuxNs2909 (aux_sym_352 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem aux_lem_31063 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) :
    AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) :=
  hE.aux_lem_5600 fun e => (s : ZMod (p ^ n)) * e

variable {x y z : aux_sym_6687 W n}
theorem AuxNs2008.smul (h : AuxNs2008 x y) (c : ℝ≥0) : AuxNs2008 (aux_sym_6687.mul c x) (aux_sym_6687.mul c y) :=
  fun L L' hL => by simp only [aux_sym_6687.mul]; rw [← aux_sym_7451, h L L' hL, aux_sym_7451]

theorem AuxNs2008.eq_of_zmod_lem_257 (h : AuxNs2008 x y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂ = x (aux_decl_292 E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (aux_decl_292 E₁ E₂ (u + p)) ⊞₂ y E₂ = x (aux_decl_292 E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : aux_decl_292 E₁ E₂ (u + p) = fun ω => aux_decl_292 E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [aux_decl_292]; push_cast; ring
    rw [e]; exact h _ _ (aux_lem_31063 hE u)
  have key (t : ℤ) : x (aux_decl_292 E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev aux_sym_118 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem AuxNs2008.eq_of_zmod_lem_144 (h : AuxNs2008 x y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (s : ℤ) : aux_sym_5829 x y E₁ E₂ (aux_sym_118 p s) = x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂ := by
  have e : aux_sym_4010 (p := p) E₁ E₂ (aux_sym_118 p s) = aux_decl_292 E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [aux_sym_4010, aux_decl_292]
  simp only [aux_sym_5829, e, aux_sym_8286, aux_sym_118]
  exact h.eq_of_zmod_lem_257 hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem AuxNs2008.trans [W.IsDense] (h : AuxNs2008 x y) (hx : Eqv x) (hy : AuxStruct273 y) (hz : Eqv z)
    (h' : Le y z) : AuxNs2008 x z := by
  intro L L' hL
  obtain ⟨D, uD, aux_sym_10537⟩ := aux_lem_9289 (ZMod (p ^ n)) hL.1
  have U : AuxNs2909 (aux_sym_352 D (aux_sym_352 L L')) := aux_sym_3104.2 ⟨uD, hL, aux_sym_10537⟩
  let aux_sym_4569 (b : ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let aux_sym_3574 (a c : ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have aux_sym_9805 (a b c) : AuxNs2909 (aux_sym_352 (aux_sym_4569 b) (aux_sym_352 (aux_sym_3574 a c) L')) :=
    U.comp (aux_lem_18682
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (aux_sym_4569 b) ⊞₂ (x (aux_sym_3574 a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (aux_sym_4569 b) ⊞₂ x (aux_sym_3574 a c)) ⊞₂ z L' ∧
      y (aux_sym_4569 b) ⊞₂ (z L' ⊞₂ x (aux_sym_3574 a c)) = (y (aux_sym_4569 b) ⊞₂ z L') ⊞₂ x (aux_sym_3574 a c) := by
    obtain ⟨u, v, i⟩ := aux_sym_3104.1 (aux_sym_9805 a b c)
    have fx := (hx.aux_sym_35 v.aux_decl_90).mono (Z' := aux_sym_352 (aux_sym_3574 a c) L') fun _ _ e => congrArg Prod.fst e
    have aux_sym_403 := (hz.aux_sym_35 v.snd).mono (Z' := aux_sym_352 (aux_sym_3574 a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(dist_eq_lem_62 i (hy.aux_sym_3123 _ u) (hy.eqv.aux_sym_35 u) fx aux_sym_403).2,
      (dist_eq_lem_62 i (hy.aux_sym_3123 _ u) (hy.eqv.aux_sym_35 u) aux_sym_403 fx).2⟩
  have h_step_36183 (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := aux_sym_3104.1 (aux_sym_9805 a b c)
    have e : aux_sym_3574 (a + p) (c + p * b) = fun ω => aux_sym_3574 a c ω + p * aux_sym_4569 b ω := by
      funext ω; simp only [aux_sym_3574, aux_sym_4569]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, aux_sym_7494 (y _), aux_sym_7494 (y _), e,
      h (aux_sym_3574 a c) (aux_sym_4569 b) (aux_sym_3104.2 ⟨v.aux_decl_90, u, i'⟩)]
  have h_step_10515 (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := aux_sym_3104.1 (aux_sym_9805 a b c)
    have e : aux_sym_4569 (b + 1) = fun ω => aux_sym_4569 b ω + L' ω := by funext ω; simp only [aux_sym_4569]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [aux_sym_7494 (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (aux_sym_4569 b) L' (aux_sym_3104.2 ⟨u, hL.snd, i'⟩)]
  have m1 := h_step_36183 0 0 p
  have aux_sym_1112 := h_step_10515 p 0 p
  have aux_sym_9946 := h_step_36183 0 1 0
  have aux_sym_3185 := h_step_10515 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 aux_sym_1112 aux_sym_9946 aux_sym_3185
  obtain ⟨u, v, i⟩ := aux_sym_3104.1 (aux_sym_9805 0 0 p)
  have aux_sym_1305 := (hx.aux_sym_35 (aux_sym_9805 0 0 0).snd.aux_decl_90).mono
      fun ω ω' (e : aux_sym_352 (aux_sym_3574 0 p) L' ω = aux_sym_352 (aux_sym_3574 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [aux_sym_3574] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have aux_sym_6313 := (hx.aux_sym_35 v.aux_decl_90).mono (Z' := aux_sym_352 (aux_sym_3574 0 p) L') fun _ _ e => congrArg Prod.fst e
  have aux_sym_403 := (hz.aux_sym_35 v.snd).mono (Z' := aux_sym_352 (aux_sym_3574 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (dist_eq_lem_62 i (hy.aux_sym_3123 _ u) (hy.eqv.aux_sym_35 u) ((aux_lem_5172 _).1.box _ aux_sym_6313 _ aux_sym_403)
    ((aux_lem_5172 _).1.box _ aux_sym_1305 _ aux_sym_403)).1
  simp only [T] at m1 aux_sym_1112 aux_sym_9946 aux_sym_3185
  rw [← m1, ← aux_sym_1112, aux_sym_9946, aux_sym_3185, dist_self] at d
  have e1 : aux_sym_3574 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [aux_sym_3574]
  have e0 : aux_sym_3574 0 0 = L := by funext ω; simp [aux_sym_3574]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def aux_decl_114 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => aux_sym_118 p (c i)

theorem aux_injective_lem_112 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => aux_sym_118 p (c i) :=
  OnePoint.coe_injective.comp hc

theorem card_eq_lem_126 (hc : Function.Injective fun i => (c i : ZMod p)) : (aux_decl_114 p c).card = k := by
  classical
  rw [aux_decl_114, Finset.card_image_of_injective _ (aux_injective_lem_112 hc), Finset.card_univ,
    Fintype.card_fin]

theorem aux_eq_lem_10342 (s : ℤ) : aux_sym_138 (K := aux_sym_7932 p) p (aux_sym_118 p s) = ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (aux_sym_7932 p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem eq_of_zmod_lem_11 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (aux_sym_118 p (c i)) = z i) (s : ℤ) : aux_sym_5944 p c z s = aux_sym_312 p (aux_decl_114 p c) w (aux_sym_118 p s) := by
  classical
  have hN : (aux_decl_114 p c).map (aux_sym_138 p) =
      Finset.univ.image fun i => ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    rw [aux_decl_114, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => aux_eq_lem_10342 (c i)
  rw [aux_sym_5944, aux_sym_312, hN, aux_eq_lem_10342]
  refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  have ex : ∃ j, ((c j : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := ⟨i, rfl⟩
  have aux_sym_1626 : aux_sym_118 p (c ex.choose) = aux_sym_118 p (c i) :=
    (aux_sym_138 p).injective (by rw [aux_eq_lem_10342, aux_eq_lem_10342, ex.choose_spec])
  have back : Function.invFun (aux_sym_138 p) ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = aux_sym_118 p (c i) := by
    rw [← aux_eq_lem_10342]; exact Function.leftInverse_invFun (aux_sym_138 p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w aux_sym_1626).trans (h i))

theorem zmod_injective_lem_8 (hp : 7 ≤ p) : Function.Injective fun v => (((aux_sym_1186 v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, aux_sym_1186 v < p := fun v => by fin_cases v <;> simp [aux_sym_1186] <;> omega
  have inj : Function.Injective aux_sym_1186 := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem aux_eq_lem_3067 : aux_decl_114 p (fun v => (aux_sym_1186 v : ℤ)) = aux_sym_1150 p := by
  ext v; simp [aux_decl_114, aux_sym_1150, aux_sym_118, aux_sym_1186, Fin.exists_fin_succ, eq_comm]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_5838
