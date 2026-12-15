import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open scoped LaurentSeries TensorProduct

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs128
open Genus Genus.BaseChange

variable {F : Type} [Field F]

theorem matrix_linear_eq_of_coeff_lem_12 {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem matrix_linear_ne_zero_lem_670 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : CoreArithmeticEchelonNs2 k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (matrix_linear_eq_of_coeff_lem_12 h1 h.2).1⟩

theorem matrix_linear_prop_lem_2204 (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : CoreArithmeticEchelonNs2 k y) :
    CoreArithmeticEchelonNs2 k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem matrix_linear_eq_of_supp_lem_28 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk coeff_ne_zero_of_val_lem
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have coeff_ne_zero_of_val_lem : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := matrix_linear_eq_of_coeff_lem_12 (htop ▸ coeff_ne_zero_of_val_lem) polynomial_rings_le_of_mvpoly_poly_lem_152
  exact ⟨h1, h2.trans htop⟩

theorem matrix_linear_prop_lem_1564 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra coeff_ne_zero_of_val_lem
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 coeff_ne_zero_of_val_lem
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (matrix_linear_eq_of_supp_lem_28 b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem matrix_linear_eq_lem_4662 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem matrix_linear_eq_lem_42 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← matrix_linear_eq_lem_4662, mul_one]

theorem polynomial_rings_eq_lem_646 {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [matrix_linear_eq_lem_4662, Algebra.algebraMap_self, RingHom.id_apply]

theorem matrix_linear_mem_lem_396 {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [matrix_linear_eq_lem_4662, Algebra.algebraMap_self, RingHom.id_apply] at this

def IsMatrixLinearExistsPred26 (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def matrixLinearDef_878 (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : IsMatrixLinearExistsPred26 A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem matrix_linear_mem_lem_652 (A : Subalgebra F F⸨X⸩) (k : ℕ) : matrixLinearDef_878 A k ∈ A := by
  unfold matrixLinearDef_878
  split_ifs with h
  · exact matrix_linear_mem_lem_396 _ h.choose_spec.1
  · exact zero_mem _

theorem matrix_linear_prop_lem_2290 {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : IsMatrixLinearExistsPred26 A k) :
    CoreArithmeticEchelonNs2 k (matrixLinearDef_878 A k) := by
  obtain ⟨-, coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_30152]
  have h_ne_zero_hyp_500 : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 coeff_ne_zero_of_val_lem
  simp only [matrixLinearDef_878, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_hyp_500]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_hyp_30152]; exact hn), smul_zero]

theorem submodule_abs_mem_lem_52 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (matrixLinearDef_878 A '' {k | IsMatrixLinearExistsPred26 A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (matrixLinearDef_878 A '' {k | IsMatrixLinearExistsPred26 A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have h_step_hyp_30152 : x.order = -N := by omega
  have hP : IsMatrixLinearExistsPred26 A N := ⟨x, hx, hx0, h_step_hyp_30152⟩
  obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := matrix_linear_prop_lem_2290 hP
  have hy : x - x.leadingCoeff • matrixLinearDef_878 A N ∈ A :=
    sub_mem hx (matrix_linear_mem_lem_396 _ (matrix_linear_mem_lem_652 A N))
  have hmem : x.leadingCoeff • matrixLinearDef_878 A N ∈ Submodule.span F (matrixLinearDef_878 A '' {k | IsMatrixLinearExistsPred26 A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices core_arithmetic_eq_lem_9086 : x - x.leadingCoeff • matrixLinearDef_878 A N ∈
      Submodule.span F (matrixLinearDef_878 A '' {k | IsMatrixLinearExistsPred26 A k}) by
    simpa using add_mem core_arithmetic_eq_lem_9086 hmem
  set y := x - x.leadingCoeff • matrixLinearDef_878 A N with h_step_hyp_12596
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have h_step_hyp_40776 : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [h_step_hyp_12596, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (h_step_hyp_30152 ▸ h), matrix_linear_eq_zero_lem_508 n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, h_step_hyp_30152, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (h_step_hyp_40776 _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem matrix_linear_mem_lem_2444 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ extend_2 A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem submodule_mem_lem_338 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ extend_2 A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← matrix_linear_eq_lem_210, ← matrix_linear_eq_lem_210, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [polynomial_rings_eq_lem_646, mul_assoc, ← polynomial_rings_eq_lem_646]
      exact Submodule.smul_mem _ c hy
  have h_step_hyp_53464 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [polynomial_rings_eq_lem_646, mul_left_comm, ← polynomial_rings_eq_lem_646]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [matrix_linear_eq_lem_42, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← matrix_linear_eq_lem_210, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact h_step_hyp_53464 y hy x hx

theorem submodule_abs_mem_lem_48 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ extend_2 A E) :
    f ∈ Submodule.span E ((fun k => (matrixLinearDef_878 A k).map (algebraMap F E)) '' {k | IsMatrixLinearExistsPred26 A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (submodule_mem_lem_338 E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := ideal_mem_of_mvpoly_poly_lem_50 (algebraMap F E) (submodule_abs_mem_lem_52 hA ha)
  rwa [Set.image_image] at this

theorem matrix_linear_exists_lem_1418 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ extend_2 A E) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (submodule_abs_mem_lem_48 E hA hf)
  have coeff_ne_zero_of_val_lem : l ≠ 0 := by rintro rfl; exact core_arithmetic_eq_zero_lem_46 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 coeff_ne_zero_of_val_lem
  have hb : ∀ k ∈ l.support, (matrixLinearDef_878 A k).map (algebraMap F E) ≠ 0 ∧
      ((matrixLinearDef_878 A k).map (algebraMap F E)).order = -k := fun k hk =>
    matrix_linear_ne_zero_lem_670 (matrix_linear_prop_lem_2204 E (matrix_linear_prop_lem_2290 (hl hk)))
  have h := (matrix_linear_eq_of_supp_lem_28 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := matrix_linear_ne_zero_lem_670 (matrix_linear_prop_lem_2290 (hl (l.support.max'_mem hs)))
  exact ⟨_, matrix_linear_mem_lem_652 A _, hm.1, hm.2.trans h.symm⟩

theorem submodule_exists_lem_8 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ CoreArithmeticEchelonNs2 k (e k)) ∧
      ∀ f ∈ extend_2 A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | IsMatrixLinearExistsPred26 A k}, matrixLinearDef_878 A, fun k hk => ⟨matrix_linear_mem_lem_652 A k, matrix_linear_prop_lem_2290 hk⟩,
    fun _ hf => submodule_abs_mem_lem_48 E hA hf⟩

def wittSubspaceDef (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { matrixLinearDef_54 (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [matrix_linear_eq_lem_42, matrix_linear_eq_lem_42, matrix_linear_eq_lem_216, Algebra.algebraMap_self,
        RingHom.id_apply, ← matrix_linear_eq_lem_210, map_one] }

theorem matrix_linear_prop_lem_958 (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [matrix_linear_eq_lem_42 (L := L) c, matrix_linear_eq_lem_42 (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def polynomialRingsDef_446 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := matrix_linear_prop_lem_958 (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((wittSubspaceDef E).comp A.val) fun _ _ => Commute.all _ _

theorem polynomial_rings_eq_lem_5696 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    polynomialRingsDef_446 A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := matrix_linear_prop_lem_958 (F := F) E E
  rw [polynomialRingsDef_446, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [matrix_linear_eq_lem_4662, Algebra.algebraMap_self, RingHom.id_apply]

theorem matrix_linear_eq_lem_8266 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (polynomialRingsDef_446 A E).range = extend_2 A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change polynomialRingsDef_446 A E x ∈ extend_2 A E
    induction x with
    | tmul c a =>
      rw [polynomial_rings_eq_lem_5696, polynomial_rings_eq_lem_646]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (matrix_linear_mem_lem_2444 E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change polynomialRingsDef_446 A E _ = _; rw [polynomial_rings_eq_lem_5696, one_smul]⟩

theorem matrix_linear_eq_lem_8586 {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, matrix_linear_eq_lem_4662, Algebra.algebraMap_self, RingHom.id_apply]

def linIndepDef_4 (A : Subalgebra F F⸨X⸩) : {k // IsMatrixLinearExistsPred26 A k} → A :=
  fun k => ⟨matrixLinearDef_878 A k, matrix_linear_mem_lem_652 A k⟩

theorem lin_indep_abs_eq_lem (A : Subalgebra F F⸨X⸩) : LinearIndependent F (linIndepDef_4 A) := by
  have hli : LinearIndepOn F (matrixLinearDef_878 A) {k | IsMatrixLinearExistsPred26 A k} :=
    matrix_linear_prop_lem_1564 _ _ fun k hk => matrix_linear_ne_zero_lem_670 (matrix_linear_prop_lem_2290 hk)
  intro l l' h
  apply hli
  have zmodDef_48 : ∀ m : {k // IsMatrixLinearExistsPred26 A k} →₀ F, ((Finsupp.linearCombination F (linIndepDef_4 A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // IsMatrixLinearExistsPred26 A k} => matrixLinearDef_878 A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_linear_eq_lem_8586]
    rfl
  exact (zmodDef_48 l).symm.trans ((congrArg Subtype.val h).trans (zmodDef_48 l'))

theorem submodule_le_lem_236 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (linIndepDef_4 A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (matrixLinearDef_878 A '' {k | IsMatrixLinearExistsPred26 A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (linIndepDef_4 A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨matrix_linear_mem_lem_652 A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := hz
      exact ⟨add_mem hy1 matrix_linear_eq_lem_13028, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨matrix_linear_mem_lem_396 c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (matrix_linear_eq_lem_8586 c ⟨y, hy1⟩).symm
  exact (key x (submodule_abs_mem_lem_52 hA hx)).2

theorem inj_prop_of_lin_indep_lem {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (polynomialRingsDef_446 A E) := by
  set mvpoly_poly_card_le_lem_30 := Module.Basis.mk (lin_indep_abs_eq_lem A) (submodule_le_lem_236 hA)
  set coreArithmeticDef_2398 := Algebra.TensorProduct.basis E mvpoly_poly_card_le_lem_30
  set w : {k // IsMatrixLinearExistsPred26 A k} → E⸨X⸩ := fun k => (matrixLinearDef_878 A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    matrix_linear_prop_lem_1564 (fun k => (matrixLinearDef_878 A k).map (algebraMap F E)) {k | IsMatrixLinearExistsPred26 A k}
      fun k hk => matrix_linear_ne_zero_lem_670 (matrix_linear_prop_lem_2204 E (matrix_linear_prop_lem_2290 hk))
  have hφ : ∀ x, polynomialRingsDef_446 A E x = Finsupp.linearCombination E w (coreArithmeticDef_2398.repr x) := by
    intro x
    conv_lhs => rw [← coreArithmeticDef_2398.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      polynomial_rings_eq_lem_5696]
    rfl
  intro x y h
  apply coreArithmeticDef_2398.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem matrix_linear_eq_lem_9196 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : extend_2 A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), matrix_linear_mem_lem_2444 E a.2⟩ = ι a := by
  have := matrix_linear_prop_lem_958 (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (polynomialRingsDef_446 A E) (inj_prop_of_lin_indep_lem hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (matrix_linear_eq_lem_8266 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (matrix_linear_eq_lem_8266 A E).symm ⟨a.1.map (algebraMap F E), matrix_linear_mem_lem_2444 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = polynomialRingsDef_446 A E (1 ⊗ₜ a)
    rw [polynomial_rings_eq_lem_5696, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (matrix_linear_eq_lem_8266 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs128
