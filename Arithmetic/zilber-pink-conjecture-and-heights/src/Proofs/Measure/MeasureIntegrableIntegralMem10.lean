module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasurableMeasureIntegrableLe70
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegralFilter9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace MeasureIntegrableNs52

theorem integral_finset_mem_lem {M : Type*} [aux_sym_7861 M] {x z : aux_sym_6440 M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.AuxNs381 R) (h_step_52143 : z.AuxNs381 R) :
    ∫ a, AuxStruct315.aux_decl_247 (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), AuxStruct315.aux_decl_247 (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => AuxStruct315.aux_decl_247 (x.step a) (z.step a) with hf
  have hint : Integrable f := AuxNs2919.integrable_lem_56 x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have aux_sym_1515 : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, h_step_52143.low a h1, AuxStruct315.aux_sym_5233]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, h_step_52143.high a h2, AuxStruct315.aux_sym_5233]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have aux_sym_514 : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => aux_sym_1515 j

end MeasureIntegrableNs52

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem dist_finset_le_lem_14 {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (q : aux_sym_360 L)
    (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k) (hE : E.AuxNs3959 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.auxDef_6224 q (E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L)))) (E'.aux_sym_228.aux_sym_347 (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.aux_sym_5734 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
        AuxStruct315.aux_decl_247 ((h.res q).red ((E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))).step (E.aux_sym_5734 - j)))
          ((E'.aux_sym_228.aux_sym_347 (q.1.ι p.1, q.1.ι p.2)).step (E.aux_sym_5734 - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L)) with hy
  set z := E'.aux_sym_228.aux_sym_347 (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by
    simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, hE.2.2]
  have hyI : aux_sym_10033.AuxNs2652 y E.aux_sym_5734 := aux_sym_10033.AuxStruct29.aux_lem_3719 E.toAuxStruct29 hp0
  have hzI : aux_sym_10033.AuxNs2652 z E.aux_sym_5734 := by
    rw [← h_step_10213]
    exact aux_sym_10033.AuxStruct29.aux_lem_3719 E' hq
  have hxs : ∀ a, (h.auxDef_6224 q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [AuxStruct6.auxDef_6224, Field.aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (AuxStruct315.aux_eq_lem_553 ?_).symm
    rw [AuxStruct315.aux_eq_lem_3923 bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).aux_sym_9838 (⊥ : h.W.M.Sub Unit)
    rw [← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_4150] at e
    rw [e]
    simp only [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398]
  have h_step_4077 := hyI.aux_sym_7862
  have h_step_52143 := hzI.aux_sym_7862
  have hxW : (h.auxDef_6224 q y).AuxNs381 E.aux_sym_5734 :=
    ⟨fun a ha => by rw [hxs, h_step_4077.low a ha, (h.res q).aux_sym_8649],
      fun a ha => by rw [hxs, h_step_4077.high a ha, hbot]⟩
  have hx' : ∀ a, (h.auxDef_6224 q y).step a = (h.auxDef_6224 q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := aux_sym_6440.integral_dist_le_lem_3 hxW h_step_52143
  rw [← AuxNs2919.integral_eq_lem_26, MeasureIntegrableNs52.integral_finset_mem_lem hx' hzI.1 hxW h_step_52143] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734),
      AuxStruct315.aux_decl_247 ((h.res q).red (y.step (E.aux_sym_5734 - j))) (z.step (E.aux_sym_5734 - j)) :=
    Finset.sum_nonneg fun j _ => AuxStruct315.aux_le_lem_7355 _ _
  have h_step_12408 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end aux_sym_9833.Field.AuxNs4978
