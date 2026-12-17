module
public import Proofs.Metric.ZmodDistLog16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

def zmodDef_109 {aux_sym_9753 : ℕ} (aux_sym_3147 : ℕ) (L : aux_sym_1797 → ZMod aux_sym_9753) : aux_sym_1797 → ZMod aux_sym_3147 := fun ω => ((L ω).val : ZMod aux_sym_3147)

def zmodDef_135 {aux_sym_9753 : ℕ} (aux_sym_3147 v : ℕ) [NeZero v] (L : aux_sym_1797 → ZMod aux_sym_9753) : aux_sym_1797 → Fin v :=
  fun ω => ⟨((L ω).val / aux_sym_3147) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem aux_eq_lem_2128 {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (aux_sym_3147 : ℕ) {x y : ZMod aux_sym_9753} (h1 : x.val % aux_sym_3147 = y.val % aux_sym_3147)
    (h2 : x.val / aux_sym_3147 = y.val / aux_sym_3147) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val aux_sym_3147, ← Nat.mod_add_div y.val aux_sym_3147, h1, h2])

theorem aux_lt_lem_948 {a aux_sym_3147 v : ℕ} (h_step_290 : 0 < aux_sym_3147) (ha : a < aux_sym_3147 * v) : a / aux_sym_3147 < v :=
  (Nat.div_lt_iff_lt_mul h_step_290).2 (by rwa [mul_comm] at ha)

def zmodCardDef_5 {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (aux_sym_3147 v : ℕ) [NeZero aux_sym_3147] [NeZero v] (h : aux_sym_3147 * v = aux_sym_9753) :
    ZMod aux_sym_9753 ≃ ZMod aux_sym_3147 × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod aux_sym_3147), ⟨(x.val / aux_sym_3147) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have h_step_290 : 0 < aux_sym_3147 := Nat.pos_of_ne_zero (NeZero.ne aux_sym_3147)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h_step_48525 := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h_step_48525
      rw [Nat.mod_eq_of_lt (aux_lt_lem_948 h_step_290 (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (aux_lt_lem_948 h_step_290 (h ▸ ZMod.val_lt y))] at h2
      exact aux_eq_lem_2128 aux_sym_3147 h_step_48525 h2, by simp [ZMod.card, h]⟩)

theorem of_zmod_lem_212 {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (aux_sym_3147 v : κ → ℕ)
    [∀ k, NeZero (aux_sym_3147 k)] [∀ k, NeZero (v k)] (h : ∀ k, aux_sym_3147 k * v k = aux_sym_9753) (L : κ → aux_sym_1797 → ZMod aux_sym_9753)
    (hL : AuxNs2909 fun ω k => L k ω) :
    AuxNs2909 fun ω k => (zmodDef_109 (aux_sym_3147 k) (L k) ω, zmodDef_135 (aux_sym_3147 k) (v k) (L k) ω) := by
  exact aux_sym_1069.aux_lem_17925 hL (Equiv.piCongrRight fun k => zmodCardDef_5 (aux_sym_3147 k) (v k) (h k))

theorem zmod_lem_121 {K : Type} [Field K] (W : AuxStruct53 K) (P : ℕ) {aux_sym_9753 aux_sym_3147 Ω v : ℕ} [NeZero aux_sym_3147] [NeZero v]
    (hA : aux_sym_3147 * v = aux_sym_9753) (h_step_54887 : Ω ∣ aux_sym_3147) (h_step_16064 : 0 < Ω) (L : aux_sym_1797 → ZMod aux_sym_9753) :
    aux_sym_9505 W (fun ω => (((zmodDef_109 aux_sym_3147 L ω).val : ZMod P), (zmodDef_109 aux_sym_3147 L ω).val / Ω, zmodDef_135 aux_sym_3147 v L ω)) =
      aux_sym_9505 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := h_step_54887
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => aux_lt_lem_948 hpos (ZMod.val_lt _)
  have aux_sym_2075 : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ h_step_16064]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply aux_eq_lem_12077
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmodDef_109, zmodDef_135, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, zmodDef_109, zmodDef_135, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [aux_sym_2075 (L ω).val, aux_sym_2075 (L ω').val, hc, hr]⟩

theorem zmod_eq_lem_194 {K : Type} [Field K] (W : AuxStruct53 K) (P : ℕ) {aux_sym_9753 Ω v' : ℕ} [NeZero aux_sym_9753]
    (hB : aux_sym_9753 = Ω * v') (L : aux_sym_1797 → ZMod aux_sym_9753) :
    aux_sym_9505 W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = aux_sym_9505 W (zmodDef_160 P Ω v' L) := by
  subst hB
  have h_step_16064 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have aux_sym_10642 : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => aux_lt_lem_948 h_step_16064 (ZMod.val_lt _)
  apply aux_eq_lem_12077
  · intro ω ω' h
    simp only [zmodDef_160, aux_sym_352, aux_sym_4713, aux_sym_1850, zmodDef_211, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [zmodDef_160, aux_sym_352, aux_sym_4713, aux_sym_1850, zmodDef_211, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end aux_sym_9833
