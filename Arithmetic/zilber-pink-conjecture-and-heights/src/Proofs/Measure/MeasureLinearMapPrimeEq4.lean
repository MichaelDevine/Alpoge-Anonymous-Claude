module

public import Proofs.Measure.MeasureMvpolyMatrixEq18

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}
  {w : AuxNs218 M j c} {s : B → ℕ} {C : AuxNs39 w s} {r : ℝ} {Z : AuxNs1544 C.𝕄 r} {a : AuxStruct337 Z.N j}

namespace AuxNs388
variable (ha : AuxNs388 C Z a)
include ha

theorem aux_lem_381 {d : B → ℕ} {y : Z.N.toAuxStruct26.W} (hy : (fun _ : Unit => y) ∈ (a.G.aux_sym_60 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.aux_sym_60 {h | auxDef_3705 I h = d}).1 := by
  rw [← (aux_lem_378 a.G).1 hy, AuxNs3239.aux_eq_lem_14439, ha.aux_sym_5325, aux_eq_lem_14753]
  exact aux_mem_lem_2191 w.G _ _

theorem aux_sym_6609 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.aux_sym_60 {d} ≤ Z.lift (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.aux_le_lem_365 (fun h (hh : auxDef_3705 I h = d) _ => ?_) (ha.aux_lem_381 (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(aux_le_lem_2963 I h β).1, (aux_le_lem_2963 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem aux_sym_4507 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.aux_sym_60 H) ≤
    a.G.aux_sym_60 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine aux_mem_lem_2723 a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.aux_sym_5325, map_zero]
  funext I
  have hI := (aux_lem_378 w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | auxDef_3705 I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : auxDef_3705 I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(aux_le_lem_2963 I h β).1,
      (aux_le_lem_2963 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [aux_eq_lem_14753, ← hI, aux_eq_lem_11277, e, aux_sym_6965]
  rfl

theorem move (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (d : B → ℕ) : (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T ε) ≤
    Z.lift ((w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).linearMapDef_4 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, aux_mem_lem_2207 w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((aux_sym_2167 a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [aux_eq_lem_15902, ha.val]
  refine aux_mem_lem_532 w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (aux_mem_lem_1467 (fun I => w.G.aux_le_lem_365 (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : auxDef_3705 I h = d) _ β => hh ▸ (aux_le_lem_2963 I h β).1)
      (ha.aux_lem_381 (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.aux_sym_7843 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end AuxNs388

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
