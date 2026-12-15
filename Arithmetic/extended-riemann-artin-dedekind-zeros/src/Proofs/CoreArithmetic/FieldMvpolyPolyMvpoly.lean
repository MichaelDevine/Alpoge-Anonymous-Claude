module
public import Proofs.CombinatoricsGraph.FieldIdeal164

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace AnalyticZeroFree.Field
namespace CoreArithmeticNs1298

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def mvpolyPolyMvpolyDef_384 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b x), injDef_126 Ω x)

def IsCoreArithmeticExistsPred214 (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def idealDef_304 (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def IsMatrixCoeffMatrixEqZeroPred (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  idealDef_304 b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (idealDef_304 b Ω r.2))

def idealIdealDef_68 {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def idealIdealDef_56 {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def idealDef_292 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : convexMeasureDef_696 D q) : 𝓞 L :=
  IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b x - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω x))

namespace CoreArithmeticNs2552

theorem core_arithmetic_exists_lem_756 {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : IsCoreArithmeticExistsPred214 π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold IsCoreArithmeticExistsPred214
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem core_arithmetic_le_lem_1268 (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem core_arithmetic_eq_lem_13102 {CoreArithmeticNs3878 : ℕ} [NeZero CoreArithmeticNs3878] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (core_arithmetic_eq_lem_15176 : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < CoreArithmeticNs3878) : core_arithmetic_iff_lem_206 b (zmodDef_370 b CoreArithmeticNs3878 v) = v := by
  apply b.ext_elem
  intro j
  rw [artin_galois_eq_lem_6138]
  show (((b.repr v j : ℤ) : ZMod CoreArithmeticNs3878).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (core_arithmetic_eq_lem_15176 j).1 (core_arithmetic_eq_lem_15176 j).2

theorem core_arithmetic_le_of_ideal_lem_4 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (h_step_hyp_21500 : ∀ r, coreArithmeticDef_548 b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω r) j ∧
      b.repr (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (idealDef_304 b Ω r.2))) j := by
    unfold IsMatrixCoeffMatrixEqZeroPred
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold idealDef_304
    rw [core_arithmetic_le_lem_1268]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (idealDef_304 b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (idealDef_304 b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (h_step_hyp_21500 _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (idealDef_304 b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end CoreArithmeticNs2552

theorem core_arithmetic_eq_of_ideal_lem_2 (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (h_ideal_le_hyp_16 : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (h_step_hyp_21500 : ∀ r, coreArithmeticDef_548 b (rep r) ≤ t) {Ω : ℕ} (h_step_hyp_61992 : 1 ≤ Ω) {q CoreArithmeticNs3878 : ℕ} [NeZero q] [NeZero CoreArithmeticNs3878]
    (x : convexMeasureDef_696 D q) (y : convexMeasureDef_696 D CoreArithmeticNs3878) (hw : core_arithmetic_iff_lem_206 b (x - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b y)) = idealDef_164 b π x y) :
    idealIdealDef_56 (mvpolyPolyMvpolyDef_384 b 𝔫 Ω (x - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b y))) = IsLogNeZeroPred b π 𝔫 Ω x y ∧
      idealIdealDef_68 (IsLogNeZeroPred b π 𝔫 Ω x y) = mvpolyPolyMvpolyDef_384 b 𝔫 Ω (x - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b y)) ∧
      y + zmodDef_370 b CoreArithmeticNs3878 (idealDef_292 b 𝔫 rep Ω π (x - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b y))) =
        zmodDef_370 b CoreArithmeticNs3878 (IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b x - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealIdealDef_68 (IsLogNeZeroPred b π 𝔫 Ω x y)))) ∧
      (IsIdealPropPred28 b π 𝔫 Ω CoreArithmeticNs3878 t x (IsLogNeZeroPred b π 𝔫 Ω x y) →
        zmodDef_370 b q (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealIdealDef_68 (IsLogNeZeroPred b π 𝔫 Ω x y)) +
          π * core_arithmetic_iff_lem_206 b (zmodDef_370 b CoreArithmeticNs3878 (IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b x - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (idealIdealDef_68 (IsLogNeZeroPred b π 𝔫 Ω x y)))))) = x) := by
  set X := x - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b y)
  have h_eq_hyp_8498 : core_arithmetic_iff_lem_206 b X = idealDef_164 b π x y := hw
  have h_step_hyp_34082 : ∀ j, b.repr (idealDef_164 b π x y) j = ((X j).val : ℤ) := fun j => by rw [← h_eq_hyp_8498, artin_galois_eq_lem_6138]
  have h1 : idealIdealDef_56 (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X) = IsLogNeZeroPred b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (idealDef_164 b π x y) j / Ω
      rw [h_step_hyp_34082 j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b X) = Ideal.Quotient.mk 𝔫 (idealDef_164 b π x y)
      rw [h_eq_hyp_8498]
  have h2 : idealIdealDef_68 (IsLogNeZeroPred b π 𝔫 Ω x y) = mvpolyPolyMvpolyDef_384 b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have h_step_hyp_41694 : Ideal.Quotient.mk 𝔫 (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b X) := by
    simp only [IsMatrixCoeffMatrixEqZeroPred, mvpolyPolyMvpolyDef_384, map_add, hrep]
    abel
  have hdvd : core_arithmetic_iff_lem_206 b X - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X) ∈ Ideal.span {π} :=
    h_ideal_le_hyp_16 (Ideal.Quotient.eq.mp h_step_hyp_41694.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : idealDef_292 b 𝔫 rep Ω π X = w := by
    show IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b X - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X)) = w
    rw [hw', CoreArithmeticNs2552.core_arithmetic_exists_lem_756 hπ]
  have hx : core_arithmetic_iff_lem_206 b x - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X) = π * (w + core_arithmetic_iff_lem_206 b y) := by
    rw [mul_add, ← hw', h_eq_hyp_8498]
    simp only [idealDef_164]
    ring
  have hx' : IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X) + π * (w + core_arithmetic_iff_lem_206 b y) = core_arithmetic_iff_lem_206 b x := by
    rw [← hx]
    ring
  have hD : IsCoreArithmeticExistsPred214 π (core_arithmetic_iff_lem_206 b x - IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X)) = w + core_arithmetic_iff_lem_206 b y := by
    rw [hx, CoreArithmeticNs2552.core_arithmetic_exists_lem_756 hπ]
  have hcell : ∀ j, (Ω : ℤ) * (IsLogNeZeroPred b π 𝔫 Ω x y).1 j - t ≤ b.repr (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X)) j ∧
      b.repr (IsMatrixCoeffMatrixEqZeroPred b 𝔫 rep Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X)) j < (Ω : ℤ) * (IsLogNeZeroPred b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (IsLogNeZeroPred b π 𝔫 Ω x y).1 j = (((mvpolyPolyMvpolyDef_384 b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (idealDef_164 b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [h_step_hyp_34082 j]
      norm_cast
    have hn := CoreArithmeticNs2552.core_arithmetic_le_of_ideal_lem_4 b 𝔫 h_step_hyp_21500 Ω (mvpolyPolyMvpolyDef_384 b 𝔫 Ω X) j
    have h_step_hyp_31450 : (1 : ℤ) ≤ Ω := by exact_mod_cast h_step_hyp_61992
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, CoreArithmeticNs2552.core_arithmetic_eq_lem_13102 b _ hmem, hx', zmod_eq_lem_198]

end CoreArithmeticNs1298
end AnalyticZeroFree.Field
