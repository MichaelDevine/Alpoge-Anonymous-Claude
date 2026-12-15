import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def matrixLinearDef_54 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem matrix_linear_eq_lem_210 (ρ : R →+* R') (y : R⸨X⸩) : matrixLinearDef_54 ρ y = y.map ρ := rfl

theorem matrix_linear_eq_lem_216 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem deriv_coeff_lt_lem_10 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem deriv_eq_lem_346 (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem matrix_linear_eq_lem_104 {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem supp_coeff_abs_ne_zero_lem (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem schemes_curves_eq_lem_686 (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).derivDef_2 i (y.map ρ) = ρ (C.derivDef_2 i y) := by
  simp only [CoreArithmeticNs2430.derivDef_2, map_sub, HahnSeries.map_coeff, CoreArithmeticNs2430.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (supp_coeff_abs_ne_zero_lem y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem matrix_det_eq_of_mvpoly_poly_lem_14 (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) : (C.map ρ).matrix_linear_eq_lem_128 = ρ C.matrix_linear_eq_lem_128 := by
  rw [CoreArithmeticNs2430.matrix_linear_eq_lem_128, CoreArithmeticNs2430.matrix_linear_eq_lem_128, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.derivDef_2 C.top _)
  rw [← schemes_curves_eq_lem_686]
  rw [← matrix_linear_eq_lem_210, map_mul, map_mul, matrix_linear_eq_lem_210, matrix_linear_eq_lem_210, matrix_linear_eq_lem_210,
    deriv_coeff_lt_lem_10, deriv_eq_lem_346, ρ.map_one]
  rfl

theorem ideal_mem_of_mvpoly_poly_lem_50 (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← matrix_linear_eq_lem_210, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← matrix_linear_eq_lem_210, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [matrix_linear_eq_lem_216]; exact Submodule.smul_mem _ _ hx

theorem artin_galois_prop_lem_444 (ρ : R →+* R') {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) : (C.map ρ).CoreArithmeticModelNs where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← matrix_linear_eq_lem_210, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← matrix_linear_eq_lem_210, map_zero]
  mvpoly_poly_submodule_exists_lem_28 j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := ideal_mem_of_mvpoly_poly_lem_50 ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← matrix_linear_eq_lem_210, ← matrix_linear_eq_lem_210, ← map_mul]
    exact h

theorem coeff_eq_zero_lem_128 (ρ : R →+* R') {C : CoreArithmeticNs2430 R g} (h : C.PolynomialRingsNs74) : (C.map ρ).PolynomialRingsNs74 := by
  refine ⟨?_, fun k hk h_lt_hyp_224 => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, deriv_coeff_lt_lem_10, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk h_lt_hyp_224)).trans (map_zero ρ)

theorem matrix_linear_mem_lem_2406 (ρ : R →+* R') {C : CoreArithmeticNs2430 R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [matrix_linear_le_lem_1900, deriv_coeff_lt_lem_10, ← matrix_linear_le_lem_1900]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← matrix_linear_eq_lem_210, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← matrix_linear_eq_lem_210, map_mul]; exact mul_mem hx hz

theorem core_arithmetic_exists_lem_2 (ρ : R →+* R') {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) (h_step_hyp_48670 : IsCoeffEqZeroPred6 (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).MatrixLinearNs62 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨h_step_hyp_48670, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, CoreArithmeticNs2430.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply matrix_linear_mem_lem_2406
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [CoreArithmeticNs2430.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, h_step_hyp_59288⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, matrix_linear_mem_lem_2406 ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) h_step_hyp_59288

open Classical in
def matrixLinearDef_40 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem matrix_linear_eq_of_coeff_lem_14 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (matrixLinearDef_40 ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem matrix_linear_eq_of_inj_coeff_lem_2 {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (h_exists_hyp_268 : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : CoreArithmeticNs2430 R₀ g, C₀.CoreArithmeticModelNs ∧ C₀.map ρ = C ∧ (C.PolynomialRingsNs74 → C₀.PolynomialRingsNs74) ∧ (C.PolynomialRingsNs34 → C₀.PolynomialRingsNs34) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [CoreArithmeticNs2430.c] using hc j (n + j)
  let C₀ : CoreArithmeticNs2430 R₀ g := ⟨C.card_le_of_prime_lem_16, fun j => matrixLinearDef_40 ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => matrix_linear_eq_of_coeff_lem_14 ρ (hrange j)
  have hinj := matrix_linear_eq_lem_104 hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have mvpoly_poly_coeff_eq_lem_106 : C₀.map ρ = C := by
    show CoreArithmeticNs2430.mk C.card_le_of_prime_lem_16 (fun j => (matrixLinearDef_40 ρ (C.f j)).map ρ) = C
    simp only [matrix_linear_eq_of_coeff_lem_14 ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, mvpoly_poly_coeff_eq_lem_106, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← matrix_linear_eq_lem_210, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← matrix_linear_eq_lem_210, map_zero]
  · apply hρ
    rw [hcoeff, hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← matrix_linear_eq_lem_210, map_mul, matrix_linear_eq_lem_210, matrix_linear_eq_lem_210, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (supp_coeff_abs_ne_zero_lem P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have h_step_hyp_62700 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← matrix_linear_eq_lem_210, ← matrix_linear_eq_lem_210, map_finsum (matrixLinearDef_54 ρ) hfin]
      simp only [matrix_linear_eq_lem_210, matrix_linear_eq_lem_216, hf]
      rw [hP, (h_exists_hyp_268 _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [h_step_hyp_62700, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk h_lt_hyp_224 => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, deriv_coeff_lt_lem_10, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk h_lt_hyp_224
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end Arithmetic2.MilnorWood.Genus.BaseChange
