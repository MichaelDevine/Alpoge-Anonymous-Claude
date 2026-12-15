import Proofs.MatrixLinear.MilnorWoodMatrixLinearNs626

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs268
open Arithmetic2.MilnorWood
open Arithmetic2.Hyperbolic (Space2)

abbrev ConvexMeasureNs564 (d : ℕ) : Type := {p : Fin d × Fin d // p.1 ≠ p.2}

abbrev ArtinGaloisNs14 (d m : ℕ) : Type := {w : Space2 d × (ConvexMeasureNs564 d → ℂ) // ∀ p, w.2 p ^ m = w.1 p.1.1 - w.1 p.1.2}

theorem card_eq_lem_456 {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : a ≠ 0) : Nat.card {z : ℂ // z ^ m = a} = m := by
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  have h_ne_zero_hyp_834 : z₀ ≠ 0 := by rintro rfl; exact ha (by rw [← hz₀, zero_pow hm.ne'])
  have e : {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset m (1 : ℂ)} ≃ {z : ℂ // z ^ m = a} :=
    { toFun := fun ζ => ⟨ζ.1 * z₀, by rw [mul_pow, (Polynomial.mem_nthRootsFinset hm 1).1 ζ.2, one_mul, hz₀]⟩
      invFun := fun z => ⟨z.1 / z₀, (Polynomial.mem_nthRootsFinset hm 1).2 (by rw [div_pow, z.2, hz₀, div_self ha])⟩
      left_inv := fun ζ => Subtype.ext (mul_div_cancel_right₀ _ h_ne_zero_hyp_834)
      right_inv := fun z => Subtype.ext (div_mul_cancel₀ _ h_ne_zero_hyp_834) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset]

theorem card_ncard_eq_of_inj_lem (d m : ℕ) (hm : 0 < m) (y : Space2 d) (hy : Function.Injective y) :
    ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {y}).encard = (m ^ Fintype.card (ConvexMeasureNs564 d) : ℕ) := by
  have coeff_ne_zero_of_val_lem : ∀ p : ConvexMeasureNs564 d, y p.1.1 - y p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hy.ne p.2)
  let e : ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {y}) ≃ ∀ p : ConvexMeasureNs564 d, {z : ℂ // z ^ m = y p.1.1 - y p.1.2} :=
    { toFun := fun w p => ⟨w.1.1.2 p, by
        have h := w.1.2 p
        rwa [show w.1.1.1 = y from w.2] at h⟩
      invFun := fun ρ => ⟨⟨(y, fun p => (ρ p).1), fun p => (ρ p).2⟩, rfl⟩
      left_inv := fun w => by
        obtain ⟨⟨⟨c, ρ⟩, h⟩, hc⟩ := w
        have hc' : c = y := hc
        subst hc'
        rfl
      right_inv := fun ρ => rfl }
  have hcard : Nat.card ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {y}) = m ^ Fintype.card (ConvexMeasureNs564 d) := by
    rw [Nat.card_congr e, Nat.card_pi]
    simp [card_eq_lem_456 hm (coeff_ne_zero_of_val_lem _)]
  have hfin : ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {y}).Finite := by
    have : Finite ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {y}) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hm _).ne')
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, hcard]

theorem inj_abs_eq_lem_28 (d m : ℕ) (hm : 0 < m) :
    IsCoveringMapOn (fun w : ArtinGaloisNs14 d m => w.1.1) {y | Function.Injective y} := by
  intro c₀ hc₀
  have h_nonempty_hyp_30 : ∀ p : ConvexMeasureNs564 d, c₀ p.1.1 - c₀ p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hc₀.ne p.2)
  have hfin : ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀}).Finite :=
    Set.finite_of_encard_eq_coe (card_ncard_eq_of_inj_lem d m hm c₀ hc₀)
  have : Finite ((fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀}) := hfin.to_subtype
  let r : ConvexMeasureNs564 d → Space2 d → ℂ := fun p c => (c p.1.1 - c p.1.2) / (c₀ p.1.1 - c₀ p.1.2)
  let U : Set (Space2 d) := {c | ∀ p, ‖r p c - 1‖ < 1}
  have hr : ∀ p, Continuous (r p) := fun p =>
    ((continuous_apply p.1.1).sub (continuous_apply p.1.2)).div_const _
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt ((hr p).sub continuous_const).norm continuous_const
  have h_mem_hyp_3472 : c₀ ∈ U := fun p => by simp [r, div_self (h_nonempty_hyp_30 p)]
  have h_mem_hyp_1360 : ∀ c ∈ U, ∀ p, r p c ∈ Complex.slitPlane := fun c hc p => by
    have h1 := (Complex.abs_re_le_norm (r p c - 1)).trans_lt (hc p)
    rw [Complex.sub_re, Complex.one_re] at h1
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [(abs_lt.1 h1).1]))
  have h_eq_hyp_4180 : ∀ c ∈ U, ∀ p, r p c ≠ 0 := fun c hc p => Complex.slitPlane_ne_zero (h_mem_hyp_1360 c hc p)
  have hsub : ∀ c ∈ U, ∀ p : ConvexMeasureNs564 d, c p.1.1 - c p.1.2 ≠ 0 := fun c hc p h =>
    h_eq_hyp_4180 c hc p (by simp only [r, h, zero_div])
  let b : ConvexMeasureNs564 d → Space2 d → ℂ := fun p c => Complex.exp (Complex.log (r p c) / m)
  have h_mem_hyp_950 : ∀ c ∈ U, ∀ p, b p c ^ m = r p c := fun c hc p => by
    simp only [b]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hm.ne'), Complex.exp_log (h_eq_hyp_4180 c hc p)]
  have h_step_hyp_9938 : ∀ p c, b p c ≠ 0 := fun p c => Complex.exp_ne_zero _
  have h_cont_hyp_158 : ∀ p, ContinuousOn (b p) U := fun p => by
    have h : ContinuousOn (fun c => Complex.log (r p c)) U := fun c hc =>
      ((hr p).continuousAt.clog (h_mem_hyp_1360 c hc p)).continuousWithinAt
    exact (h.div_const _).cexp
  have hq : Continuous (fun w : ArtinGaloisNs14 d m => w.1.1) := continuous_fst.comp continuous_subtype_val
  have core_arithmetic_eq_lem_15176 : Continuous (fun w : (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' U => w.1.1.1) := hq.comp continuous_subtype_val
  have hρ : ∀ p, Continuous (fun w : (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' U => w.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hbv : ∀ p, Continuous (fun w : (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' U => b p w.1.1.1) := fun p =>
    (h_cont_hyp_158 p).comp_continuous core_arithmetic_eq_lem_15176 fun w => w.2
  have hx1 : Continuous (fun x : U × (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀} => x.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hx2 : ∀ p, Continuous (fun x : U × (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀} => x.2.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hbx : ∀ p, Continuous (fun x : U × (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀} => b p x.1.1) := fun p =>
    (h_cont_hyp_158 p).comp_continuous hx1 fun x => x.1.2
  let toF : (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' U → U × (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀} := fun w =>
    (⟨w.1.1.1, w.2⟩, ⟨⟨(c₀, fun p => w.1.1.2 p / b p w.1.1.1), fun p => by
      rw [div_pow, w.1.2 p, h_mem_hyp_950 _ w.2 p]
      exact div_div_cancel₀ (hsub _ w.2 p)⟩, rfl⟩)
  let sum_eq_zero_lem_244 : U × (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' {c₀} → (fun w : ArtinGaloisNs14 d m => w.1.1) ⁻¹' U := fun x =>
    ⟨⟨(x.1.1, fun p => x.2.1.1.2 p * b p x.1.1), fun p => by
      rw [mul_pow, x.2.1.2 p, h_mem_hyp_950 _ x.1.2 p, show x.2.1.1.1 = c₀ from x.2.2, mul_comm]
      exact div_mul_cancel₀ _ (h_nonempty_hyp_30 p)⟩, x.1.2⟩
  refine ⟨inferInstance, U, h_mem_hyp_3472, hU, hU.preimage hq,
    { toFun := toF, invFun := sum_eq_zero_lem_244, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_,
      continuous_invFun := ?_ }, fun w => rfl⟩
  · intro w
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => div_mul_cancel₀ _ (h_step_hyp_9938 p _))))
  · intro x
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (show x.2.1.1.1 = c₀ from x.2.2).symm
    · exact funext fun p => mul_div_cancel_right₀ _ (h_step_hyp_9938 p _)
  · exact (core_arithmetic_eq_lem_15176.subtype_mk _).prodMk (((continuous_const.prodMk
      (continuous_pi fun p => (hρ p).div (hbv p) fun w => h_step_hyp_9938 p _)).subtype_mk _).subtype_mk _)
  · exact (((hx1.prodMk (continuous_pi fun p => (hx2 p).mul (hbx p))).subtype_mk _).subtype_mk _)

def coreArithmeticDef_250 (d m : ℕ) (hm : 0 < m) : MatrixLinearNs654 d where
  E := ArtinGaloisNs14 d m
  q w := w.1.1
  deg := m ^ Fintype.card (ConvexMeasureNs564 d)
  deg_pos := pow_pos hm _
  covering := inj_abs_eq_lem_28 d m hm
  card := card_ncard_eq_of_inj_lem d m hm

end Arithmetic2.MilnorWood.CoreArithmeticNs56.ConvexMeasureNs1032.CoreArithmeticNs640.CoreArithmeticNs268
