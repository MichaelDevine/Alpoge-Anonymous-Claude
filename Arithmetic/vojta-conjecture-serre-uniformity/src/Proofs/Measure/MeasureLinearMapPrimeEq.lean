module

public import Proofs.Measure.MeasureMvpolyMatrixEq12

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}
  {w : AuxNs218 M j c} {s : B → ℕ} {C : AuxNs39 w s} {r : ℝ} {Z : AuxNs1544 C.𝕄 r} {a : AuxStruct337 Z.N j}

namespace AuxNs388
variable (ha : AuxNs388 C Z a)
include ha

theorem aux_lem_381 {d : B → ℕ} {y : Z.N.toAuxStruct26.W} (hy : (fun _ : Unit => y) ∈ (a.G.aux_sym_60 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.aux_sym_60 {h | auxDef_3705 I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [aux_lem_378, a.G.aux_eq_lem_14439] at hy
  rw [← fixed, ha.aux_sym_5325, aux_eq_lem_14753]
  exact aux_mem_lem_2191 _ _ _

theorem aux_sym_6609 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.aux_sym_60 {d} ≤ Z.lift (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.aux_le_lem_365 ?_ (ha.aux_lem_381 hy I)
  rintro h rfl - β
  exact ⟨(aux_le_lem_2963 I h β).1, (aux_le_lem_2963 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem aux_sym_4507 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.aux_sym_60 H) ≤
    a.G.aux_sym_60 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine aux_mem_lem_2723 a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | auxDef_3705 I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(aux_le_lem_2963 I h β).1, (aux_le_lem_2963 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.aux_sym_5325, aux_eq_lem_14753, ← (aux_lem_378 w.G).1 ((Z.mem_lift _ y).1 hy I), aux_eq_lem_11277, empty, aux_sym_6965, map_zero]
  rfl

theorem move (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (d : B → ℕ) : (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T ε) ≤
    Z.lift ((w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).linearMapDef_4 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.aux_le_lem_365 ?_ (ha.aux_lem_381 hy I)
    rintro h rfl - β
    exact (aux_le_lem_2963 I h β).1
  have values : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p),
      (fun _ : Unit => aux_sym_4186 ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((aux_sym_2167 a.T ε).1 (y ())) I)) ∈
        (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [aux_eq_lem_15902, ha.val]
    refine aux_mem_lem_532 w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (aux_mem_lem_1467 low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.aux_sym_7843 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, aux_mem_lem_2207 w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end AuxNs388

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
