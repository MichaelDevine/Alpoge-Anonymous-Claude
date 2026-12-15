import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs1992

open CoreArithmeticNs2430

def MatrixLinearLinearAlgebraNs {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section ArtinGaloisNs2818

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem MatrixLinearLinearAlgebraNs.mono (h : MatrixLinearLinearAlgebraNs p x) (hpq : p ≤ q) : MatrixLinearLinearAlgebraNs q x :=
  fun n hn => h n (by omega)

theorem MatrixLinearLinearAlgebraNs.add (hx : MatrixLinearLinearAlgebraNs p x) (hy : MatrixLinearLinearAlgebraNs p y) : MatrixLinearLinearAlgebraNs p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem MatrixLinearLinearAlgebraNs.core_arithmetic_prop_lem_12 (hx : MatrixLinearLinearAlgebraNs p x) (hy : MatrixLinearLinearAlgebraNs p y) : MatrixLinearLinearAlgebraNs p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem MatrixLinearLinearAlgebraNs.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, MatrixLinearLinearAlgebraNs p (f i)) :
    MatrixLinearLinearAlgebraNs p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem MatrixLinearLinearAlgebraNs.mul (hx : MatrixLinearLinearAlgebraNs p x) (hy : MatrixLinearLinearAlgebraNs q y) : MatrixLinearLinearAlgebraNs (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : mvpolyPolyAbsDef_78.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem coeff_exists_lem_28 (x : A⸨X⸩) : ∃ p, MatrixLinearLinearAlgebraNs p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem MatrixLinearLinearAlgebraNs.map {B : Type} [CommRing B] (ρ : A →+* B) (h : MatrixLinearLinearAlgebraNs p x) : MatrixLinearLinearAlgebraNs p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem matrix_linear_prop_lem_1756 [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : CoreArithmeticEchelonNs2 m E)
    (h : MatrixLinearLinearAlgebraNs (m + q) (E * y)) : MatrixLinearLinearAlgebraNs q y := by
  intro n hn
  by_contra coeff_ne_zero_of_val_lem
  have hy0 : y ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, HahnSeries.coeff_zero])
  have h_step_hyp_4904 : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have h_step_hyp_50962 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr h_step_hyp_4904) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_step_hyp_50962, hE.1]
  have h_eq_hyp_5630 : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [h_step_hyp_50962]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end ArtinGaloisNs2818

section CoreArithmeticNs2430

variable {A : Type} [CommRing A] {g : ℕ} {C : CoreArithmeticNs2430 A g}

theorem matrix_linear_exists_lem_298 (hC : C.CoreArithmeticModelNs) (k : ℕ) : MatrixLinearLinearAlgebraNs (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [MatrixLinearNs2618.coeff_eq_lem_162 hC (MatrixLinearNs2618.coeff_eq_lem_112 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem coeff_sum_mem_lem_82 (hC : C.CoreArithmeticModelNs) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : MatrixLinearLinearAlgebraNs p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(MatrixLinearNs2618.ideal_prime_iff_of_fin_place_lem_2 hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem matrix_linear_eq_zero_of_coeff_lem_2 (hC : C.CoreArithmeticModelNs) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : MatrixLinearLinearAlgebraNs p x)
    (h0 : ∀ l ≤ p, l ∉ C.card_le_of_prime_lem_16 → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [coeff_sum_mem_lem_82 hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem matrix_linear_exists_lem_664 (hC : C.CoreArithmeticModelNs) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : CoreArithmeticEchelonNs2 m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, MatrixLinearLinearAlgebraNs (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := coeff_exists_lem_28 h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have h_step_hyp_48128 : CoreArithmeticEchelonNs2 (p + 1) (E * C.f j) := by
      have := MatrixLinearNs2618.core_arithmetic_prop_lem_2280 hm (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (core_arithmetic_mem_lem_1086 C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have h_step_hyp_59630 : MatrixLinearLinearAlgebraNs p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, h_step_hyp_48128.2 n hlt, mul_zero, sub_zero]
      · rw [heq, h_step_hyp_48128.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem h_step_hyp_59630
    refine ⟨q + c • C.f j, C.ring.add_mem hq (core_arithmetic_mem_lem_1086 C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646]; ring
    rw [this]; exact hq'

end CoreArithmeticNs2430


section LinearAlgebra

theorem matrix_det_ne_zero_of_submodule_lem {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at h_mem_hyp_2074
    let b := Module.Basis.mk hli h_mem_hyp_2074.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have h_lin_indep_hyp_58 : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h_lin_indep_hyp_58)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def coreArithmeticDef_2934 (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def combinatorics_graph_eq_of_finrank_lem (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem matrix_linear_eq_lem_5770 {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (coreArithmeticDef_2934 D f l₀ a b s).map ρ = coreArithmeticDef_2934 (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.matrixLinearDef_54 ρ) _ _

def matrixLinearDef_224 (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := combinatorics_graph_eq_of_finrank_lem S P
  map_add' x y := by funext i; simp [combinatorics_graph_eq_of_finrank_lem]
  map_smul' c x := by funext i; simp [combinatorics_graph_eq_of_finrank_lem]

end Products

theorem ideal_submodule_iff_lem_8 {K : Type} [Field K] {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : CoreArithmeticEchelonNs2 m (D l₀))
    (hd : ∀ l, MatrixLinearLinearAlgebraNs d (D l)) :
    Submodule.span K (Set.range fun s =>
      combinatorics_graph_eq_of_finrank_lem C.card_le_of_prime_lem_16 (m + (d + (m + 2 * g))) (coreArithmeticDef_2934 D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set AlgClosureLoc6 := m + 2 * g with h_le_hyp_9416
  set PolynomialRingsNs1298 := d + AlgClosureLoc6 with h_mvpoly_poly_eq_hyp_2
  set P := m + PolynomialRingsNs1298 with hP
  have h_mem_hyp_3670 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h_mem_hyp_486 : ∀ s, coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (h_mem_hyp_3670 _)
    · exact C.ring.mul_mem (hD l) (h_mem_hyp_3670 _)
  have h_step_hyp_32492 : ∀ s, MatrixLinearLinearAlgebraNs P (coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show MatrixLinearLinearAlgebraNs m (D l₀) from hm.2).mul (matrix_linear_exists_lem_298 hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ PolynomialRingsNs1298 := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (matrix_linear_exists_lem_298 hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ AlgClosureLoc6 := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : matrixLinearDef_224 K C.card_le_of_prime_lem_16 P 1 ∈ Submodule.span K
        (Set.range fun s => combinatorics_graph_eq_of_finrank_lem C.card_le_of_prime_lem_16 P (coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 s = 0 := by
      refine matrix_linear_eq_zero_of_coeff_lem_2 hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => core_arithmetic_mem_lem_1086 C.ring _ (h_mem_hyp_486 s))
      · refine MatrixLinearLinearAlgebraNs.core_arithmetic_prop_lem_12 (fun n hn => ?_) (MatrixLinearLinearAlgebraNs.core_arithmetic_prop_lem_8 _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, h_step_hyp_32492 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, matrixLinearDef_224, LinearMap.coe_mk, AddHom.coe_mk, combinatorics_graph_eq_of_finrank_lem,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have matrix_linear_le_lem_796 : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, h_mem_hyp_486 s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, polynomial_rings_eq_lem_646]
    rw [Ideal.eq_top_iff_one, matrix_linear_le_lem_796]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 (Sum.inl j), h_mem_hyp_486 _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, h_mem_hyp_3670 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 (Sum.inr (l, k)), h_mem_hyp_486 _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, h_mem_hyp_3670 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have h_mem_hyp_2074 : ∀ x ∈ C.ring, MatrixLinearLinearAlgebraNs P x →
        x ∈ Submodule.span K (Set.range (coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => matrix_linear_exists_lem_664 hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with h_step_hyp_55996
      have h_step_hyp_61310 : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', h_step_hyp_55996, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have h_mem_hyp_2030 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := coeff_sum_mem_lem_82 hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 (Sum.inr (l, k)) := by
          simp only [coreArithmeticDef_2934, Sum.elim_inr]
          rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have h_step_hyp_61166 : MatrixLinearLinearAlgebraNs (d + AlgClosureLoc6) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        MatrixLinearLinearAlgebraNs.core_arithmetic_prop_lem_8 _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have h_step_hyp_63258 : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have h_step_hyp_55130 : MatrixLinearLinearAlgebraNs PolynomialRingsNs1298 Q := by
        refine matrix_linear_prop_lem_1756 hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [h_step_hyp_61310]; ring
        rw [this]
        exact hxp.core_arithmetic_prop_lem_12 (h_step_hyp_61166.mono (by omega))
      rw [h_step_hyp_61310]
      refine Submodule.add_mem _ ?_ h_mem_hyp_2030
      rw [coeff_sum_mem_lem_82 hC h_step_hyp_63258 h_step_hyp_55130, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 (Sum.inl j) := by
        simp only [coreArithmeticDef_2934, Sum.elim_inl]
        rw [polynomial_rings_eq_lem_646, polynomial_rings_eq_lem_646]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (matrixLinearDef_224 K C.card_le_of_prime_lem_16 P)
      (h_mem_hyp_2074 (C.f i) (h_mem_hyp_3670 _) ((matrix_linear_exists_lem_298 hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have matrix_linear_eq_lem_10524 : matrixLinearDef_224 K C.card_le_of_prime_lem_16 P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, matrixLinearDef_224, LinearMap.coe_mk, AddHom.coe_mk, combinatorics_graph_eq_of_finrank_lem]
      rw [MatrixLinearNs2618.coeff_eq_lem_162 hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← matrix_linear_eq_lem_10524]
    exact hfi

theorem ideal_iff_lem_80 {R : Type} [CommRing R] {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : CoreArithmeticEchelonNs2 m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.matrix_linear_mem_lem_2406 ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => coeff_exists_lem_28 (D l)
  set d := ∑ l, p l
  have hd : ∀ l, MatrixLinearLinearAlgebraNs d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set AlgClosureLoc6 := m + 2 * g
  set PolynomialRingsNs1298 := d + AlgClosureLoc6
  set P := m + PolynomialRingsNs1298
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.card_le_of_prime_lem_16} → Fin (PolynomialRingsNs1298 + 1) ⊕ (ι × Fin (AlgClosureLoc6 + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.card_le_of_prime_lem_16} {i : Fin (P + 1) // (i : ℕ) ∉ C.card_le_of_prime_lem_16} R :=
    fun e => Matrix.of fun i j => combinatorics_graph_eq_of_finrank_lem C.card_le_of_prime_lem_16 P (coreArithmeticDef_2934 D C.f l₀ PolynomialRingsNs1298 AlgClosureLoc6 (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have h_log_supp_eq_hyp_4 : CoreArithmeticEchelonNs2 m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← ideal_submodule_iff_lem_8 (BaseChange.artin_galois_prop_lem_444 ρ hC) (fun l => (D l).map ρ) _ l₀ h_log_supp_eq_hyp_4
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => combinatorics_graph_eq_of_finrank_lem C.card_le_of_prime_lem_16 P
    (coreArithmeticDef_2934 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ PolynomialRingsNs1298 AlgClosureLoc6 s)) = ⊤
  rw [matrix_det_ne_zero_of_submodule_lem]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => combinatorics_graph_eq_of_finrank_lem C.card_le_of_prime_lem_16 P
      (coreArithmeticDef_2934 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ PolynomialRingsNs1298 AlgClosureLoc6 (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, combinatorics_graph_eq_of_finrank_lem]
    rw [← HahnSeries.map_coeff, matrix_linear_eq_lem_5770]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs1992
