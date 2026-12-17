module
public import Proofs.Matrix.MatrixDetFinrankEq16
public import Proofs.Matrix.MatrixSubmoduleZmodEqZero

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AuxNs3512.aux_sym_10280
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def AuxNs199 : Subgroup (matrixZmodDef_42 p ≃ₗ[ZMod p] matrixZmodDef_42 p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (AuxNs199 p) :=
  haveI : Finite (matrixZmodDef_42 p ≃ₗ[ZMod p] matrixZmodDef_42 p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def aux_decl_375 (κ : AuxNs199 p) (U : Sub p) : Sub p := U.map (κ.1 : matrixZmodDef_42 p →ₗ[ZMod p] matrixZmodDef_42 p)

theorem det_eq_lem_50 (κ : AuxNs199 p) (X : matrixZmodDef_42 p) : (κ.1 X).det = X.det := κ.2 X

theorem aux_eq_lem_11088 (κ : AuxNs199 p) (X Y : matrixZmodDef_42 p) : matrixTraceZmodDef_2 (κ.1 X) (κ.1 Y) = matrixTraceZmodDef_2 X Y := by
  rw [aux_lem_28390, aux_lem_28390, ← map_add, det_eq_lem_50, det_eq_lem_50, det_eq_lem_50]

theorem aux_lem_3240 (κ : AuxNs199 p) (U : Sub p) (X : matrixZmodDef_42 p) : κ.1 X ∈ aux_decl_375 κ U ↔ X ∈ U := by
  simp [aux_decl_375]

theorem aux_iff_lem_87 (κ : AuxNs199 p) (U : Sub p) (X : matrixZmodDef_42 p) : AuxNs2332 (aux_decl_375 κ U) (κ.1 X) ↔ AuxNs2332 U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← aux_eq_lem_11088 κ]
    exact h _ ((aux_lem_3240 κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [aux_eq_lem_11088]
    exact h _ ((aux_lem_3240 κ U Z).1 hY)

theorem finrank_zmod_eq_lem_5 (κ : AuxNs199 p) (U : Sub p) : finrank (ZMod p) (aux_decl_375 κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem aux_eq_lem_10447 (κ σ : AuxNs199 p) (U : Sub p) : aux_decl_375 (κ * σ) U = aux_decl_375 κ (aux_decl_375 σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [aux_lem_3240]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [aux_lem_3240, aux_lem_3240]

theorem sum_eq_lem_937 {R : Type*} [AddCommMonoid R] (σ : AuxNs199 p) (f : Sub p → matrixZmodDef_42 p → R) (U : Sub p) (X : matrixZmodDef_42 p) :
    ∑ κ : AuxNs199 p, f (aux_decl_375 κ (aux_decl_375 σ U)) (κ.1 (σ.1 X)) = ∑ κ : AuxNs199 p, f (aux_decl_375 κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : AuxNs199 p => f (aux_decl_375 κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← aux_eq_lem_10447]
  rfl

theorem aux_lem_11617 (f : matrixZmodDef_42 p →ₗ[ZMod p] matrixZmodDef_42 p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : AuxNs199 p, (∀ X, σ.1 X = f X) ∧ ∀ U, aux_decl_375 σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem eq_of_det_lem_64 {g h : matrixZmodDef_42 p} (hgh : g.det * h.det = 1) :
    ∃ σ : AuxNs199 p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, aux_decl_375 σ U = aux_sym_192 g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine aux_lem_11617 (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem matrix_eq_lem_149 : ∃ σ : AuxNs199 p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : matrixZmodDef_42 p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := aux_lem_11617 (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem iff_of_complex_lem_87 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem of_complex_lem_561 {F : matrixZmodDef_42 p → ℍ → ℂ} {A M : ℕ} {c : ℤ → matrixZmodDef_42 p → ℂ} (h : AuxNs596 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : AuxNs596 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, aux_sym_8976, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (iff_of_complex_lem_87 (a := fun m => c m X) hq M aux_sym_8976).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (iff_of_complex_lem_87 (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem aux_lem_6477 {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, AuxNs6511 F ∧ AuxNs2393 F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if AuxNs2332 U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → matrixZmodDef_42 p → ℍ → ℂ) (z : Sub p → ℤ → matrixZmodDef_42 p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → AuxNs596 (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = matrixZmodComplexDef_13 (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if AuxNs2332 U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : matrixZmodDef_42 p → ℍ → ℂ) (z : ℤ → matrixZmodDef_42 p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → AuxNs596 F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = matrixZmodComplexDef_13 (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if AuxNs2332 U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', h_step_48520⟩, hP⟩ := h U hU
    obtain rfl := hc.aux_sym_213 hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨of_complex_lem_561 hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := h_step_48520 n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := h_step_48520 m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem card_sum_of_det_lem {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (aux_sym_4203 y m / 2 ≤ a m ∧ a m ≤ 2 * aux_sym_4203 y m) ∧
      aux_sym_9191 p i y m / 2 ≤ b m ∧ b m ≤ 2 * aux_sym_9191 p i y m)
    {F : Sub p → matrixZmodDef_42 p → ℍ → ℂ} {z : Sub p → ℤ → matrixZmodDef_42 p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → AuxNs596 (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = matrixZmodComplexDef_13 (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if AuxNs2332 U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    MatrixDetZmodStruct i y (2 * p * d * Fintype.card (AuxNs199 p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : AuxNs199 p, z (aux_decl_375 κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : AuxNs199 p, F (aux_decl_375 κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : AuxNs199 p => h (aux_decl_375 κ U) ((finrank_zmod_eq_lem_5 κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h_step_18726 : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have aux_sym_1515 : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : AuxNs199 p, z (aux_decl_375 κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (AuxNs199 p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if AuxNs2332 U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [det_eq_lem_50])]
    simp only [aux_lem_3240, aux_iff_lem_87, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_step_54353 => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : AuxNs199 p, F (aux_decl_375 κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * F (aux_decl_375 κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, matrixZmodComplexDef_13, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, aux_eq_lem_11088]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => h_step_18726 _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => h_step_18726 _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [det_eq_lem_50])), mul_zero]
  · have := aux_sym_1515 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [aux_sym_1515 m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (AuxNs199 p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then aux_sym_4203 y m else 0) + if AuxNs2332 U X then aux_sym_9191 p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := eq_of_det_lem_64 hgh
    rw [← h1, ← h2, sum_eq_lem_937 σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := matrix_eq_lem_149 (p := p)
    obtain rfl : U' = aux_decl_375 σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [aux_lem_3240, h1, hU']
    rw [← h1, sum_eq_lem_937 σ fun V Y => z V m Y]

end
end AuxNs3512.aux_sym_10280
