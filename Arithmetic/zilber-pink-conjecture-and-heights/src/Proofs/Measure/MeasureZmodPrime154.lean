module
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1899
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def zmodDef_44 (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem eq_of_zmod_lem_205 (t : ZMod p) (r : ZMod (p ^ n)) : aux_sym_1611 p 0 (zmodDef_44 n t r) = t := by
  unfold zmodDef_44
  rw [(aux_sym_2557 n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold aux_sym_1611
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem eq_of_zmod_lem_201 (t : ZMod p) (r : ZMod (p ^ n)) : aux_sym_5456 p n (zmodDef_44 n t r) = r := by
  unfold zmodDef_44
  rw [(aux_sym_2557 n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold aux_sym_5456
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem zmod_eq_lem_46 (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (aux_sym_27 p n y) :=
  (aux_sym_4322 n y).symm

theorem zmod_ne_zero_lem_12 (β : (ZMod (p ^ (n + 1)))ˣ) : aux_sym_1611 p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (aux_sym_8872 _).1 β.isUnit

theorem aux_eq_lem_14399 (y : ZMod (p ^ (n + 1))) : y.val = (aux_sym_27 p n y).val + p ^ n * (aux_sym_1611 p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold aux_sym_27 aux_sym_1611
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem eq_of_zmod_lem_71 {y y' : ZMod (p ^ (n + 1))} (h : aux_sym_27 p n y = aux_sym_27 p n y') (h' : aux_sym_1611 p n y = aux_sym_1611 p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [aux_eq_lem_14399 y, aux_eq_lem_14399 y', h, h']

variable {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))}

theorem aux_lem_25797 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 E₁ fun ω => zmodDef_44 n (aux_sym_1611 p n (E₂ ω)) (aux_sym_27 p n (E₂ ω))) := by
  refine AuxNs2909.aux_lem_15845 hE fun ω ω' => ?_
  simp only [aux_sym_352, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, eq_of_zmod_lem_71 ?_ ?_⟩
    · simpa [eq_of_zmod_lem_201] using congrArg (aux_sym_5456 p n) h2
    · simpa [eq_of_zmod_lem_205] using congrArg (aux_sym_1611 p 0) h2

theorem aux_lem_14856 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ (aux_sym_27 p n ∘ E₂)) (aux_sym_1611 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, aux_sym_27 p n x.2), aux_sym_1611 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (eq_of_zmod_lem_71 h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact aux_sym_1069.aux_lem_17925 hE (Equiv.ofBijective _ hb)

theorem zmod_lem_120 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * zmodDef_44 n (aux_sym_1611 p n (E₂ ω)) (aux_sym_27 p n (E₂ ω))) (aux_sym_1611 p n ∘ E₂)) (aux_sym_27 p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * zmodDef_44 n (aux_sym_1611 p n x.2) (aux_sym_27 p n x.2),
        aux_sym_1611 p n x.2), aux_sym_27 p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := eq_of_zmod_lem_71 h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact aux_sym_1069.aux_lem_17925 hE (Equiv.ofBijective _ hb)

theorem zmod_lem_123 (β κ : ZMod (p ^ (n + 1))) :
    auxDef_10189 (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (aux_sym_352 E₁ (aux_sym_27 p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (aux_sym_27 p n y) := fun y => by
    rw [← zmod_eq_lem_46]
    ring
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end aux_sym_9833.AuxNs1899
