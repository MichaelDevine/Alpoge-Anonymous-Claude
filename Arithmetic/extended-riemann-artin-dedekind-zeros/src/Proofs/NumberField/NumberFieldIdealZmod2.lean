module
public import Proofs.NumberField.NumberFieldLinearMapIdeal

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace aux_sym_9833.Field
namespace AuxNs2298

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def auxDef_12246 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : aux_sym_8728 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b x), auxDef_12181 Ω x)

def auxDef_5286 (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def auxDef_14110 (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def aux_sym_161 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  auxDef_14110 b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (auxDef_14110 b Ω r.2))

def idealDef_109 {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def idealDef_97 {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def idealDef_113 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : aux_sym_8728 D q) : 𝓞 L :=
  auxDef_5286 π (aux_sym_1850 b x - aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω x))

namespace NumberFieldIdealNs5

theorem aux_eq_lem_9039 {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : auxDef_5286 π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold auxDef_5286
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem aux_eq_lem_3075 (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem aux_eq_lem_8409 {aux_sym_10647 : ℕ} [NeZero aux_sym_10647] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (aux_sym_6589 : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < aux_sym_10647) : aux_sym_1850 b (zmodDef_268 b aux_sym_10647 v) = v := by
  apply b.ext_elem
  intro j
  rw [aux_eq_lem_9834]
  show (((b.repr v j : ℤ) : ZMod aux_sym_10647).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (aux_sym_6589 j).1 (aux_sym_6589 j).2

theorem le_of_ideal_lem_36 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (h_step_19015 : ∀ r, finsetDef_86 b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (aux_sym_161 b 𝔫 rep Ω r) j ∧
      b.repr (aux_sym_161 b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (aux_sym_161 b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (auxDef_14110 b Ω r.2))) j := by
    unfold aux_sym_161
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold auxDef_14110
    rw [aux_eq_lem_3075]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (auxDef_14110 b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (auxDef_14110 b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (h_step_19015 _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (auxDef_14110 b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end NumberFieldIdealNs5

theorem eq_of_ideal_lem_12 (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (h_step_42977 : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (h_step_19015 : ∀ r, finsetDef_86 b (rep r) ≤ t) {Ω : ℕ} (h_step_54887 : 1 ≤ Ω) {q aux_sym_10647 : ℕ} [NeZero q] [NeZero aux_sym_10647]
    (x : aux_sym_8728 D q) (y : aux_sym_8728 D aux_sym_10647) (hw : aux_sym_1850 b (x - zmodDef_268 b q (π * aux_sym_1850 b y)) = auxDef_7606 b π x y) :
    idealDef_97 (auxDef_12246 b 𝔫 Ω (x - zmodDef_268 b q (π * aux_sym_1850 b y))) = auxDef_15 b π 𝔫 Ω x y ∧
      idealDef_109 (auxDef_15 b π 𝔫 Ω x y) = auxDef_12246 b 𝔫 Ω (x - zmodDef_268 b q (π * aux_sym_1850 b y)) ∧
      y + zmodDef_268 b aux_sym_10647 (idealDef_113 b 𝔫 rep Ω π (x - zmodDef_268 b q (π * aux_sym_1850 b y))) =
        zmodDef_268 b aux_sym_10647 (auxDef_5286 π (aux_sym_1850 b x - aux_sym_161 b 𝔫 rep Ω (idealDef_109 (auxDef_15 b π 𝔫 Ω x y)))) ∧
      (idealDef_112 b π 𝔫 Ω aux_sym_10647 t x (auxDef_15 b π 𝔫 Ω x y) →
        zmodDef_268 b q (aux_sym_161 b 𝔫 rep Ω (idealDef_109 (auxDef_15 b π 𝔫 Ω x y)) +
          π * aux_sym_1850 b (zmodDef_268 b aux_sym_10647 (auxDef_5286 π (aux_sym_1850 b x - aux_sym_161 b 𝔫 rep Ω (idealDef_109 (auxDef_15 b π 𝔫 Ω x y)))))) = x) := by
  set X := x - zmodDef_268 b q (π * aux_sym_1850 b y)
  have h_step_48588 : aux_sym_1850 b X = auxDef_7606 b π x y := hw
  have h_step_30038 : ∀ j, b.repr (auxDef_7606 b π x y) j = ((X j).val : ℤ) := fun j => by rw [← h_step_48588, aux_eq_lem_9834]
  have h1 : idealDef_97 (auxDef_12246 b 𝔫 Ω X) = auxDef_15 b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (auxDef_7606 b π x y) j / Ω
      rw [h_step_30038 j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (aux_sym_1850 b X) = Ideal.Quotient.mk 𝔫 (auxDef_7606 b π x y)
      rw [h_step_48588]
  have h2 : idealDef_109 (auxDef_15 b π 𝔫 Ω x y) = auxDef_12246 b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have h_step_36781 : Ideal.Quotient.mk 𝔫 (aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (aux_sym_1850 b X) := by
    simp only [aux_sym_161, auxDef_12246, map_add, hrep]
    abel
  have hdvd : aux_sym_1850 b X - aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X) ∈ Ideal.span {π} :=
    h_step_42977 (Ideal.Quotient.eq.mp h_step_36781.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : idealDef_113 b 𝔫 rep Ω π X = w := by
    show auxDef_5286 π (aux_sym_1850 b X - aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X)) = w
    rw [hw', NumberFieldIdealNs5.aux_eq_lem_9039 hπ]
  have hx : aux_sym_1850 b x - aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X) = π * (w + aux_sym_1850 b y) := by
    rw [mul_add, ← hw', h_step_48588]
    simp only [auxDef_7606]
    ring
  have hx' : aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X) + π * (w + aux_sym_1850 b y) = aux_sym_1850 b x := by
    rw [← hx]
    ring
  have hD : auxDef_5286 π (aux_sym_1850 b x - aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X)) = w + aux_sym_1850 b y := by
    rw [hx, NumberFieldIdealNs5.aux_eq_lem_9039 hπ]
  have hcell : ∀ j, (Ω : ℤ) * (auxDef_15 b π 𝔫 Ω x y).1 j - t ≤ b.repr (aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X)) j ∧
      b.repr (aux_sym_161 b 𝔫 rep Ω (auxDef_12246 b 𝔫 Ω X)) j < (Ω : ℤ) * (auxDef_15 b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (auxDef_15 b π 𝔫 Ω x y).1 j = (((auxDef_12246 b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (auxDef_7606 b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [h_step_30038 j]
      norm_cast
    have hn := NumberFieldIdealNs5.le_of_ideal_lem_36 b 𝔫 h_step_19015 Ω (auxDef_12246 b 𝔫 Ω X) j
    have h_step_27742 : (1 : ℤ) ≤ Ω := by exact_mod_cast h_step_54887
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, aux_eq_lem_9790, aux_eq_lem_2846, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, NumberFieldIdealNs5.aux_eq_lem_8409 b _ hmem, hx', aux_eq_lem_2846]

end AuxNs2298
end aux_sym_9833.Field
