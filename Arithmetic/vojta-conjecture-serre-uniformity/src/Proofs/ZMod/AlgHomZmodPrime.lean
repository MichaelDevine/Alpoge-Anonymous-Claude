module

public import Proofs.Measure.MeasureZmodPrime7
public import Proofs.Measure.MeasureZmodPrime14
import Proofs.Finset.SubgroupNnrealFinset

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_5838
open aux_sym_10020 AuxNs6234
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

def AuxNs2008 (x y : aux_sym_6687 W n) : Prop :=
  ∀ L L', AuxNs2909 (aux_sym_352 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem aux_lem_31063 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, aux_sym_2424, ind⟩ := aux_sym_3104.1 hE
  obtain ⟨v, aux_sym_6283⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact aux_sym_3104.2 ⟨v, aux_sym_2424, aux_sym_6283⟩

variable {x y z : aux_sym_6687 W n}
theorem AuxNs2008.smul (h : AuxNs2008 x y) (c : ℝ≥0) : AuxNs2008 (aux_sym_6687.mul c x) (aux_sym_6687.mul c y) := fun L L' hL => by
  rw [← aux_sym_7451, ← aux_sym_7451, h L L' hL]

theorem AuxNs2008.eq_of_zmod_lem_257 (h : AuxNs2008 x y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂ = x (aux_decl_292 E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (aux_decl_292 E₁ E₂ (t + p)) ⊞₂ y E₂ = x (aux_decl_292 E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (aux_lem_31063 hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [aux_decl_292]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev aux_sym_118 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem AuxNs2008.eq_of_zmod_lem_144 (h : AuxNs2008 x y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) :
    aux_sym_5829 x y E₁ E₂ (aux_sym_118 p s) = x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂ := by
  have line : aux_sym_4010 E₁ E₂ (aux_sym_118 p s) = aux_decl_292 E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [aux_decl_292, aux_sym_4010, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.eq_of_zmod_lem_257 hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem AuxNs2008.trans [W.IsDense] (h : AuxNs2008 x y) (hx : Eqv x) (hy : AuxStruct273 y) (hz : Eqv z) (h' : Le y z) :
    AuxNs2008 x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 hL
  have aux_sym_403 := fun A : aux_sym_1797 → ZMod (p ^ n) => (hz.aux_sym_35 u').mono (aux_sym_2975 A L')
  have h_step_44268 : ∀ {A D}, aux_sym_311 A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.aux_sym_3123 D t.fld_2846
    have aux_sym_10730 := hy.eqv.aux_sym_35 t.fld_2846
    rw [(dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 ((hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 A L')) (aux_sym_403 A)).2,
      (dist_eq_lem_62 t'.aux_lem_21756 n aux_sym_10730 ((hx.aux_sym_35 t'.fld_1142).mono (aux_sym_10186 _ L')) (aux_sym_403 _)).2, aux_sym_7494 (y D),
      aux_sym_7494 (y D), h A D t.aux_sym_4795]
  have move₂ : ∀ {A D}, aux_sym_311 A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 A L')
    rw [aux_sym_7494 (x A), (dist_eq_lem_62 t.aux_lem_21756 (hy.aux_sym_3123 D t.fld_2846) (hy.eqv.aux_sym_35 t.fld_2846) (aux_sym_403 A) fx).2,
      (dist_eq_lem_62 t'.aux_lem_21756 (hy.aux_sym_3123 _ t'.fld_2846) (hy.eqv.aux_sym_35 t'.fld_2846) (aux_sym_403 A) fx).2,
      h' D L' (aux_sym_3104.2 ⟨t.fld_2846, u', t.aux_sym_2109⟩)]
  obtain ⟨D, t⟩ := aux_lem_15347 u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← h_step_44268 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, h_step_44268 (t.right fun c => c), move₂ t]
  have f₁ : aux_sym_34 (aux_sym_352 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.aux_sym_35 t₁.fld_1142).mono (aux_lem_24822 (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (aux_sym_352 L L'))
  rw [← dist_eq_zero, ← (dist_eq_lem_62 t.aux_lem_21756 (hy.aux_sym_3123 D t.fld_2846) (hy.eqv.aux_sym_35 t.fld_2846)
    ((aux_lem_5172 _).1.box _ f₁ _ (aux_sym_403 L)) ((aux_lem_5172 _).1.box _ ((hx.aux_sym_35 u).mono (aux_sym_10186 L L')) _ (aux_sym_403 L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def aux_decl_114 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => aux_sym_118 p (c i)

theorem aux_injective_lem_112 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => aux_sym_118 p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_eq_lem_126 (hc : Function.Injective fun i => (c i : ZMod p)) : (aux_decl_114 p c).card = k := by
  classical
  rw [aux_decl_114, Finset.card_image_of_injective _ (aux_injective_lem_112 hc), Finset.card_univ, Fintype.card_fin]

theorem aux_eq_lem_10342 (s : ℤ) : aux_sym_138 (K := aux_sym_7932 p) p (aux_sym_118 p s) = ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (aux_sym_7932 p)) s)

theorem eq_of_zmod_lem_11 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (aux_sym_118 p (c i)) = z i) (s : ℤ) : aux_sym_5944 p c z s = aux_sym_312 p (aux_decl_114 p c) w (aux_sym_118 p s) := by
  classical
  have image : (aux_decl_114 p c).map (aux_sym_138 (K := aux_sym_7932 p) p) =
      Finset.univ.image fun i => ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    ext v
    simp [aux_decl_114, aux_eq_lem_10342]
  rw [aux_sym_5944, aux_sym_312, aux_eq_lem_10342]
  refine (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_).trans (congrArg (aux_sym_10283 p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = v := by simpa using aux_sym_6589
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← aux_eq_lem_10342, Function.leftInverse_invFun (aux_sym_138 p).injective]

theorem zmod_injective_lem_8 (hp : 7 ≤ p) : Function.Injective fun v => (((aux_sym_1186 v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, aux_sym_1186 v < p := fun v => by fin_cases v <;> simp [aux_sym_1186] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [aux_sym_1186]

theorem aux_eq_lem_3067 : aux_decl_114 p (fun v => (aux_sym_1186 v : ℤ)) = aux_sym_1150 p := by
  ext v
  simp [aux_decl_114, aux_sym_1150, aux_sym_1186, Fin.exists_fin_succ, aux_sym_118]

end aux_sym_4249.aux_sym_1256.aux_sym_5838
