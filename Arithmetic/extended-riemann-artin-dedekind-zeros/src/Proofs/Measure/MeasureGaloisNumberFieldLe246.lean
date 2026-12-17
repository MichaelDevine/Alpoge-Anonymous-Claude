module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldDist12
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasureIntegrableNumberFieldEq
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Polynomial.PolyMatrixIdealNeZero
public import Proofs.Measure.MeasureZmodDistLe65
public import Proofs.Measure.MeasurableMeasureIntegrableLe44
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.MeasureGaloisNs78
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_le_lem_1219 {u u' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (y : h.W.M.F) : aux_sym_6129 (S.aux_sym_27 u) (S.aux_sym_27 y) ≤ -aux_sym_6129 u' y := by
  have hu0 := AuxNs305.AuxNs6591.aux_sym_8397 hu
  have h_step_19278 := AuxNs305.AuxNs6591.aux_sym_8397 hu'
  have hmM : aux_sym_127 (h.W.M.Sub Unit) = 1 := S.aux_sym_195.aux_sym_1852
  have h_step_53201 : aux_sym_127 (S.R.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact S.res.fld_2877
  have h_step_40287 : (S.res.auxDef_6224 u).aux_sym_181 = 0 := (aux_sym_5890.aux_eq_lem_3563 S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red U)) (S.res.auxDef_6224 u) ≤ -aux_sym_6129 (aux_sym_6440.aux_sym_294 U) u' := by
    intro U
    have e := aux_eq_lem_8942 S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' h_step_19063 (S.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) (S.aux_sym_195.dist_nnreal_eq_zero_lem (aux_sym_6440.aux_sym_294 U) (aux_sym_6440.aux_sym_294 U)).2.1
    have aux_sym_6691 := (S.aux_sym_195.dist_eq_zero_lem_4 (h.W.F x') (aux_sym_6440.aux_sym_294 U)).1
    have c1 := aux_sym_6440.aux_eq_lem_6867 h_step_53201 (S.res.auxDef_6224 (h.W.F x)) (aux_sym_6440.aux_sym_294 (S.res.red U))
    have c2 := aux_sym_6440.aux_eq_lem_6867 hmM (h.W.F x') (aux_sym_6440.aux_sym_294 U)
    rw [h_step_40287, zero_mul, sub_zero] at c1
    rw [h_step_19278, zero_mul, sub_zero] at c2
    rw [aux_sym_876 (aux_sym_6440.aux_sym_294 (S.res.red U)), aux_sym_876 (aux_sym_6440.aux_sym_294 U)]
    change S.aux_sym_195.b (h.W.F x) (S.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) + S.aux_sym_195.b (h.W.F x') (S.aux_sym_195.aux_sym_344 (aux_sym_6440.aux_sym_294 U)) ≤ 0 at hl
    linarith
  have ftop : aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red ⊤)) (S.res.auxDef_6224 u) = 0 := by
    rw [S.res.aux_sym_8649, aux_sym_6440.aux_eq_lem_4633, h_step_40287]
  have aux_sym_2467 : -aux_sym_6129 (aux_sym_6440.aux_sym_294 (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [aux_sym_6440.aux_eq_lem_4633, h_step_19278, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → aux_sym_6129 (S.res.auxDef_6224 u) (S.res.auxDef_6224 z) ≤ -aux_sym_6129 u' z := by
    intro z hz
    have e1 : aux_sym_6440.integralDef_6 (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 T) (S.res.auxDef_6224 u)) (S.res.auxDef_6224 z) =
        aux_sym_6440.integralDef_6 (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red T)) (S.res.auxDef_6224 u)) z := by
      unfold aux_sym_6440.integralDef_6
      simp only [aux_sym_5890.aux_sym_4084, S.res.aux_sym_8649]
    have e2 : aux_sym_6440.integralDef_6 (fun T => -aux_sym_6129 (aux_sym_6440.aux_sym_294 T) u') z = -aux_sym_6440.integralDef_6 (fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 T) u') z := by
      unfold aux_sym_6440.integralDef_6
      have hr : ∀ a : ℝ, -aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) u' - -aux_sym_6129 (aux_sym_6440.aux_sym_294 ⊤) u' =
          -(aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) u' - aux_sym_6129 (aux_sym_6440.aux_sym_294 ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := AuxNs6445.aux_le_lem_4515 (f := fun T => aux_sym_6129 (aux_sym_6440.aux_sym_294 (S.res.red T)) (S.res.auxDef_6224 u))
      (g := fun T => -aux_sym_6129 (aux_sym_6440.aux_sym_294 T) u')
      (by simp only [aux_sym_5890.aux_eq_lem_8812, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
      (by simp only [aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, aux_sym_2467, sub_zero]; exact pt (z.step a))
    rw [aux_sym_876 (S.res.auxDef_6224 u), aux_sym_6440.aux_eq_lem_15238, e1, aux_sym_876 u', aux_sym_6440.aux_eq_lem_15238, ← e2]
    exact hm
  show aux_sym_6129 (S.res.auxDef_6224 u) (S.res.auxDef_6224 y) ≤ -aux_sym_6129 u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := aux_sym_2804 u + aux_sym_2804 u' + 1 with hK
  have hK0 : 0 < K := by have := aux_sym_6881 u; have := aux_sym_6881 u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp aux_sym_6440.aux_lem_17952 y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have aux_sym_6653 : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := aux_sym_9833.dist_le_lem_5 (S.res.auxDef_6224 y) (S.res.auxDef_6224 y₀) (S.res.auxDef_6224 u)
  have hdr : dist (S.res.auxDef_6224 y) (S.res.auxDef_6224 y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact aux_sym_5890.dist_le_lem_162 S.res y y₀
  rw [(aux_sym_5890.aux_eq_lem_3563 S.res u).2] at h1
  have h2 := aux_sym_9833.dist_le_lem_5 y y₀ u'
  rw [dist_comm y y₀] at h2
  have h_step_13830 := aux_sym_6881 u
  have h3 : dist (S.res.auxDef_6224 y) (S.res.auxDef_6224 y₀) * aux_sym_2804 u ≤ dist y₀ y * aux_sym_2804 u := mul_le_mul_of_nonneg_right hdr h_step_13830
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [aux_sym_876 (S.res.auxDef_6224 u) (S.res.auxDef_6224 y), aux_sym_876 (S.res.auxDef_6224 u) (S.res.auxDef_6224 y₀)] at *
  rw [aux_sym_876 u' y, aux_sym_876 u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * aux_sym_2804 u + dist y₀ y * aux_sym_2804 u' + dist y₀ y := by rw [hK]; ring
  have h_step_48525 : aux_sym_6129 (S.res.auxDef_6224 y) (S.res.auxDef_6224 u) - aux_sym_6129 (S.res.auxDef_6224 y₀) (S.res.auxDef_6224 u) ≤
      dist (S.res.auxDef_6224 y) (S.res.auxDef_6224 y₀) * aux_sym_2804 u := h1
  have h2' : aux_sym_6129 y u' - aux_sym_6129 y₀ u' ≤ dist y₀ y * aux_sym_2804 u' := h2
  have h_step_51736 : aux_sym_6129 (S.res.auxDef_6224 y₀) (S.res.auxDef_6224 u) ≤ -aux_sym_6129 y₀ u' := h0
  have s1 : aux_sym_6129 (S.res.auxDef_6224 y) (S.res.auxDef_6224 u) ≤ aux_sym_6129 (S.res.auxDef_6224 y₀) (S.res.auxDef_6224 u) + dist y₀ y * aux_sym_2804 u := by
    linarith [h_step_48525, h3]
  have s2 : -aux_sym_6129 y₀ u' ≤ -aux_sym_6129 y u' + dist y₀ y * aux_sym_2804 u' := by linarith [h2']
  have aux_sym_7098 : dist y₀ y * aux_sym_2804 u + dist y₀ y * aux_sym_2804 u' ≤ ε := by linarith [h4, h5, aux_sym_6653]
  show aux_sym_6129 (S.res.auxDef_6224 y) (S.res.auxDef_6224 u) ≤ -aux_sym_6129 y u' + ε
  linarith [s1, s2, aux_sym_7098, h_step_51736]

theorem aux_lem_13213 {u u' : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u') :
    aux_sym_6440.aux_sym_9799 (S.aux_sym_27 u) (S.aux_sym_27 u') := by
  have aux_sym_6589 : aux_sym_6129 (S.res.auxDef_6224 u) (S.res.auxDef_6224 u') ≤ -aux_sym_6129 u' u' := aux_le_lem_1219 S hu hu' h_step_19063 u'
  have hk := (h_step_19063.aux_sym_6701 u').1 h_step_19063.aux_lem_6816
  unfold aux_sym_5890.auxDef_6224 at aux_sym_6589
  have key := (aux_sym_6440.aux_le_lem_396 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 u u').1
  have e : aux_sym_6129 (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 u)
      (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 u') = aux_sym_6129 u u' := by
    rw [aux_sym_876 u' u] at hk
    linarith
  show aux_sym_6440.aux_sym_9799 (S.res.auxDef_6224 u) (S.res.auxDef_6224 u')
  unfold aux_sym_5890.auxDef_6224
  exact h_step_19063.aux_decl_211 _ _ _ (aux_sym_6440.dist_eq_lem_48 _ _ _ e)

theorem aux_eq_lem_16120 {u u' y : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (hk : aux_sym_6440.AuxNs5301 u u' y) :
    aux_sym_6440.AuxNs5301 (S.aux_sym_27 u) (S.aux_sym_27 u') (S.aux_sym_27 y) ∧ aux_sym_6129 (S.aux_sym_27 y) (S.aux_sym_27 u) = aux_sym_6129 y u ∧
      S.aux_sym_27 (y ⊞₂ u) = S.aux_sym_27 y ⊞₂ S.aux_sym_27 u := by
  have hr : aux_sym_6440.aux_sym_9799 (S.res.auxDef_6224 u) (S.res.auxDef_6224 u') := aux_lem_13213 S hu hu' h_step_19063
  show aux_sym_6440.AuxNs5301 (S.res.auxDef_6224 u) (S.res.auxDef_6224 u') (S.res.auxDef_6224 y) ∧ aux_sym_6129 (S.res.auxDef_6224 y) (S.res.auxDef_6224 u) = aux_sym_6129 y u ∧
    S.res.auxDef_6224 (y ⊞₂ u) = S.res.auxDef_6224 y ⊞₂ S.res.auxDef_6224 u
  unfold aux_sym_5890.auxDef_6224 at hr ⊢
  have key : ∀ a b : h.W.M.F, aux_sym_6129 a b ≤ aux_sym_6129 (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 a)
      (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 b) :=
    fun a b => (aux_sym_6440.aux_le_lem_396 _ (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 a b).1
  have aux_sym_6142 := (h_step_19063.aux_sym_6701 y).1 hk
  have hle := hr.aux_le_lem_6218 (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 y)
  have h1 := key y u
  have h2 := key y u'
  have hip : aux_sym_6129 (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 y)
      (aux_sym_6440.aux_decl_211 (S.res.red (κ := Unit)) (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 u) = aux_sym_6129 y u := by linarith
  refine ⟨(hr.aux_sym_6701 _).2 (by linarith), hip, ?_⟩
  exact aux_sym_6440.aux_eq_lem_12610 _ (fun U => S.res.aux_sym_9838 U) S.res.aux_sym_8649 y u hip

end aux_sym_10207.AuxNs2966.MeasureGaloisNs78
