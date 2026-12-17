module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.ZMod.Zmod2

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

section Digits
variable {D : Type} [Fintype D]

def zmodDef_18 (aux_sym_3147 : ℕ) {q : ℕ} (x : aux_sym_8728 D q) : aux_sym_8728 D aux_sym_3147 := fun j => (((x j).val : ℕ) : ZMod aux_sym_3147)

def auxDef_9061 (aux_sym_3147 v' : ℕ) {q : ℕ} (x : aux_sym_8728 D q) : D → ZMod v' := fun j => (((x j).val / aux_sym_3147 : ℕ) : ZMod v')

def zmodDef_208 (m0 M : ℕ) {q : ℕ} (x : aux_sym_8728 D q) : aux_sym_8728 D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def auxDef_7646 (m0 M v : ℕ) {q : ℕ} (x : aux_sym_8728 D q) : (D → ZMod v) × aux_sym_8728 D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def zmodDef_25 (m0 M v₁ aux_sym_3147 : ℕ) {q : ℕ} (x : aux_sym_8728 D q) : (D → ZMod v₁) × aux_sym_8728 D m0 :=
  (fun j => ((((zmodDef_18 aux_sym_3147 x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def sumDef_229 (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × aux_sym_8728 D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def zmodSumDef_4 (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × aux_sym_8728 D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace AuxNs4913

theorem aux_bijective_lem_44 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (aux_sym_3147 v' : ℕ) [NeZero q] [NeZero aux_sym_3147] [NeZero v']
    (hq : q = aux_sym_3147 * v') : Function.Bijective (fun x : aux_sym_8728 D q => (zmodDef_18 aux_sym_3147 x, auxDef_9061 aux_sym_3147 v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have h_step_290 : 0 < aux_sym_3147 := Nat.pos_of_ne_zero (NeZero.ne aux_sym_3147)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod aux_sym_3147) = (((y j).val : ℕ) : ZMod aux_sym_3147) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / aux_sym_3147 : ℕ) : ZMod v') = (((y j).val / aux_sym_3147 : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := eq_of_zmod_lem_340 h1
    have e2 := eq_of_zmod_lem_340 h2
    have hl : ∀ z : ZMod q, z.val < aux_sym_3147 * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (aux_lt_lem_12 h_step_290 (hl (x j))),
      Nat.mod_eq_of_lt (aux_lt_lem_12 h_step_290 (hl (y j)))] at e2
    exact aux_eq_lem_2128 e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem aux_bijective_lem_55 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : aux_sym_8728 D q => (zmodDef_208 m0 M x, auxDef_7646 m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => aux_lt_lem_12 hm0 (Nat.mod_lt a h_step_54887)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => aux_lt_lem_12 h_step_54887 (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := eq_of_zmod_lem_340 h1
    have e2 := eq_of_zmod_lem_340 h2
    have aux_sym_7858 := eq_of_zmod_lem_340 h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine aux_eq_lem_2128 (k := m0 * M) (aux_eq_lem_2128 (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact aux_sym_7858
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem aux_bijective_lem_31 (D : Type) [Fintype D] [DecidableEq D] {q aux_sym_3147 : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero aux_sym_3147]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') :
    Function.Bijective (fun x : aux_sym_8728 D q => (zmodDef_208 m0 M x, zmodDef_25 m0 M v₁ aux_sym_3147 x, auxDef_9061 aux_sym_3147 v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_step_290 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_54887 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => aux_lt_lem_12 hm0 (Nat.mod_lt a h_step_54887)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => aux_lt_lem_12 h_step_54887 (Nat.mod_lt a h_step_290)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    aux_lt_lem_12 h_step_290 (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := eq_of_zmod_lem_340 h1
    have e2 := eq_of_zmod_lem_340 h2
    have aux_sym_7858 := eq_of_zmod_lem_340 h3
    have aux_sym_755 := eq_of_zmod_lem_340 h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at aux_sym_755
    have aux_sym_1538 : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have aux_sym_5488 : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have aux_sym_6595 : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine aux_eq_lem_2128 (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ aux_sym_1538, Nat.mod_mod_of_dvd _ aux_sym_1538]
      exact aux_sym_7858
    have aux_sym_8197 : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine aux_eq_lem_2128 (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ aux_sym_5488, Nat.mod_mod_of_dvd _ aux_sym_5488]
      exact aux_sym_6595
    exact aux_eq_lem_2128 aux_sym_8197 aux_sym_755
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end AuxNs4913

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' aux_sym_3147 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero aux_sym_3147] [NeZero q]

theorem aux_lem_11805 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') :
    Setoid.ker (auxDef_7646 m0 M (v₁ * v') : aux_sym_8728 D q → _) =
      Setoid.ker (fun x : aux_sym_8728 D q => (zmodDef_25 m0 M v₁ aux_sym_3147 x, auxDef_9061 aux_sym_3147 v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_step_290 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_54887 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      AuxNs4913.aux_lt_lem_12 h_step_54887 (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact AuxNs4913.aux_lt_lem_12 h_step_290 hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => AuxNs4913.aux_eq_lem_2128 h.1 h.2⟩
  have aux_sym_2124 : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (aux_sym_2124 (x j)) (aux_sym_2124 (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (aux_sym_2124 (x j)) (aux_sym_2124 (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (aux_sym_2124 (x j)) (aux_sym_2124 (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem aux_lem_26697 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_18 aux_sym_3147 (X ω)) (fun ω => auxDef_9061 aux_sym_3147 v' (X ω))) := by
  exact AuxNs4913.aux_lem_15097 hX (AuxNs4913.aux_bijective_lem_44 D aux_sym_3147 v' hq)

theorem aux_lem_32402 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_208 m0 M (X ω)) (fun ω => auxDef_7646 m0 M (v₁ * v') (X ω))) := by
  exact AuxNs4913.aux_lem_15097 hX (AuxNs4913.aux_bijective_lem_55 D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem aux_lem_22991 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) :
    AuxNs2909 (aux_sym_352 (fun ω => zmodDef_208 m0 M (X ω)) (fun ω => zmodDef_25 m0 M v₁ aux_sym_3147 (X ω))) := by
  have h3 := AuxNs4913.aux_lem_15097 hX (AuxNs4913.aux_bijective_lem_31 D m0 M v₁ v' hA hq)
  exact aux_sym_1069.aux_sym_9113 (AuxNs4913.aux_lem_15097 h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem aux_lem_13196 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) :
    AuxNs2909 (fun ω => (zmodDef_208 m0 M (X ω), zmodDef_25 m0 M v₁ aux_sym_3147 (X ω), auxDef_9061 aux_sym_3147 v' (X ω))) := by
  exact AuxNs4913.aux_lem_15097 hX (AuxNs4913.aux_bijective_lem_31 D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem aux_eq_lem_7213 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) :
    aux_sym_1850 b x = (m0 : O) * aux_sym_1850 b (zmodDef_208 m0 M x) + sumDef_229 b m0 M (auxDef_7646 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold aux_sym_1850 sumDef_229
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (zmodDef_208 m0 M x j).val +
      (((auxDef_7646 m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((auxDef_7646 m0 M (v₁ * v') x).2 j).val) := by
    simp only [zmodDef_208, auxDef_7646, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 hm0 (Nat.mod_lt _ h_step_54887)),
      Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 h_step_54887 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact AuxNs4913.aux_eq_lem_1736 m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem aux_eq_lem_7973 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) :
    aux_sym_1850 b (zmodDef_18 aux_sym_3147 x) = (m0 : O) * aux_sym_1850 b (zmodDef_208 m0 M x) + zmodSumDef_4 b m0 M v₁ (auxDef_7646 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold aux_sym_1850 zmodSumDef_4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (zmodDef_18 (m0 * M * v₁) x j).val = m0 * (zmodDef_208 m0 M x j).val +
      (((auxDef_7646 m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((auxDef_7646 m0 M (v₁ * v') x).2 j).val) := by
    simp only [zmodDef_18, zmodDef_208, auxDef_7646, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 hm0 (Nat.mod_lt _ h_step_54887)),
      Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 h_step_54887 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact AuxNs4913.aux_eq_lem_1354 m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem aux_eq_lem_10480 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) (x : aux_sym_8728 D q) :
    aux_sym_1850 b (zmodDef_18 aux_sym_3147 x) = (m0 : O) * aux_sym_1850 b (zmodDef_208 m0 M x) + sumDef_229 b m0 M (zmodDef_25 m0 M v₁ aux_sym_3147 x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_54887 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_step_290 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_54887 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold aux_sym_1850 sumDef_229
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (zmodDef_18 (m0 * M * v₁) x j).val = m0 * (zmodDef_208 m0 M x j).val +
      (((zmodDef_25 m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((zmodDef_25 m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [zmodDef_18, zmodDef_208, zmodDef_25, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 hm0 (Nat.mod_lt _ h_step_54887)),
      Nat.mod_eq_of_lt (AuxNs4913.aux_lt_lem_12 h_step_54887 (Nat.mod_lt _ h_step_290))]
    have h := AuxNs4913.aux_eq_lem_1736 m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section auxDef_7069
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' aux_sym_3147 : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (aux_sym_3147 k)]
  [NeZero q]

theorem zmod_lem_20 (hA : ∀ k, aux_sym_3147 k = m0 * M k * v₁) (hq : ∀ k, q = aux_sym_3147 k * v' k) {X : ι → aux_sym_1797 → aux_sym_8728 D q}
    (hX : AuxNs2909 (fun ω k => X k ω)) :
    AuxNs2909 (fun ω (k : ι) => ((zmodDef_18 (aux_sym_3147 k) (X k ω), auxDef_9061 (aux_sym_3147 k) (v' k) (X k ω)) :
      aux_sym_8728 D (aux_sym_3147 k) × (D → ZMod (v' k)))) := by
  exact AuxNs4913.aux_lem_15097 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (AuxNs4913.aux_bijective_lem_44 D (aux_sym_3147 k) (v' k) (hq k))).bijective

theorem zmod_lem_162 (hA : ∀ k, aux_sym_3147 k = m0 * M k * v₁) (hq : ∀ k, q = aux_sym_3147 k * v' k) {X : ι → aux_sym_1797 → aux_sym_8728 D q}
    (hX : AuxNs2909 (fun ω k => X k ω)) :
    AuxNs2909 (fun ω (k : ι) => ((zmodDef_208 m0 (M k) (X k ω), auxDef_7646 m0 (M k) (v₁ * v' k) (X k ω)) :
      aux_sym_8728 D (M k) × ((D → ZMod (v₁ * v' k)) × aux_sym_8728 D m0))) := by
  exact AuxNs4913.aux_lem_15097 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (AuxNs4913.aux_bijective_lem_55 D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end auxDef_7069

end aux_sym_9833.Field
