module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module IntermediateField Finset Polynomial

namespace MatrixLinearNs2916

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem inj_prop_lem_130 : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem matrix_linear_eq_of_lin_indep_lem_44 (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr inj_prop_lem_130)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem matrix_linear_eq_of_lin_indep_lem_30 (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (matrix_linear_eq_of_lin_indep_lem_44 (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def artinGaloisDef_50 : Y.E := Y.y 𝓑.t

theorem witt_subspace_eq_zero_of_sum_lem (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (artinGaloisDef_50 Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have core_arithmetic_eq_lem_15176 : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((matrix_linear_eq_of_lin_indep_lem_30 N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • artinGaloisDef_50 Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, artinGaloisDef_50]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def MatrixLinearNs450 (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (artinGaloisDef_50 Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem MatrixLinearNs450.add {f g : Y.E} (hf : MatrixLinearNs450 Y f) (hg : MatrixLinearNs450 Y g) :
    MatrixLinearNs450 Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem MatrixLinearNs450.matrix_linear_prop_lem_572 {f : Y.E} (hf : MatrixLinearNs450 Y f) (h : P.L[X]) :
    MatrixLinearNs450 Y (aeval (artinGaloisDef_50 Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem MatrixLinearNs450.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, MatrixLinearNs450 Y (f i)) :
    MatrixLinearNs450 Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => MatrixLinearNs450.add) ⟨0, by simp⟩ hf

theorem matrix_linear_eq_lem_9596 : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.prop_fld_1652]
  simp

theorem matrix_linear_eq_lem_9182 (h : P.L[X]) : MatrixLinearNs450 Y (aeval (artinGaloisDef_50 Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (artinGaloisDef_50 Y)), ite_mul, matrix_linear_eq_lem_9596]⟩

theorem matrix_linear_eq_lem_7598 (l : Fin (𝓑.m + 1)) : MatrixLinearNs450 Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem sum_eq_lem_540 (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (artinGaloisDef_50 Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem sum_eq_lem_142 (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (artinGaloisDef_50 Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [sum_eq_lem_540]

theorem MatrixLinearNs450.mul {f g : Y.E} (hf : MatrixLinearNs450 Y f) (hg : MatrixLinearNs450 Y g) :
    MatrixLinearNs450 Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine MatrixLinearNs450.core_arithmetic_prop_lem_8 _ fun l _ => MatrixLinearNs450.core_arithmetic_prop_lem_8 _ fun l' _ => ?_
  have : aeval (artinGaloisDef_50 Y) (a l) * Y.y (𝓑.ω l) * (aeval (artinGaloisDef_50 Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (artinGaloisDef_50 Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, sum_eq_lem_142]
  exact (MatrixLinearNs450.core_arithmetic_prop_lem_8 _ fun a _ => (matrix_linear_eq_lem_7598 a).matrix_linear_prop_lem_572 _).matrix_linear_prop_lem_572 _

theorem poly_abs_eq_lem_10 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (artinGaloisDef_50 Y) h) = aeval (artinGaloisDef_50 Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (artinGaloisDef_50 Y) = 0 := Y.prop_fld_666 j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.prop_fld_2092, mul_comm]

theorem MatrixLinearNs450.matrix_eq_lem_36 {f : Y.E} (hf : MatrixLinearNs450 Y f) (j : 𝓑.WittSubspaceNs16 ⊕ ι) : MatrixLinearNs450 Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine MatrixLinearNs450.core_arithmetic_prop_lem_8 _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := poly_abs_eq_lem_10 (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.prop_fld_666, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (matrix_linear_eq_lem_7598 l).matrix_linear_prop_lem_572 _

variable (Y) in
def lin_indep_eq_lem (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ MatrixLinearNs450 Y (aeval (artinGaloisDef_50 Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.matrix_linear_prop_lem_572 h').add (hg.matrix_linear_prop_lem_572 h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using matrix_linear_eq_lem_9182 (Y := Y) (C c)⟩

theorem MatrixLinearNs450.core_arithmetic_prop_lem_12 {f g : Y.E} (hf : MatrixLinearNs450 Y f) (hg : MatrixLinearNs450 Y g) :
    MatrixLinearNs450 Y (f - g) := by
  have := hf.add (hg.matrix_linear_prop_lem_572 (-1))
  simpa [sub_eq_add_neg] using this

theorem matrix_linear_mem_lem_2294 {e : ℕ} {f : Y.E} (hf : MatrixLinearNs450 Y f) : f ∈ lin_indep_eq_lem Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem matrix_linear_mem_lem_900 {e : ℕ} (j : 𝓑.WittSubspaceNs16 ⊕ ι) {f : Y.E} (hf : f ∈ lin_indep_eq_lem Y e) : Y.pd j f ∈ lin_indep_eq_lem Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := poly_abs_eq_lem_10 (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.matrix_eq_lem_36 j).matrix_linear_prop_lem_572 h).core_arithmetic_prop_lem_12 (hb.matrix_linear_prop_lem_572 h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def matrixLinearDef_794 (e : ℕ) : lin_indep_eq_lem Y e := ⟨artinGaloisDef_50 Y, matrix_linear_mem_lem_2294 (by simpa using matrix_linear_eq_lem_9182 (Y := Y) X)⟩

variable (Y) in
def matrixLinearDef_376 (e : ℕ) (l : Fin (𝓑.m + 1)) : lin_indep_eq_lem Y e := ⟨Y.y (𝓑.ω l), matrix_linear_mem_lem_2294 (matrix_linear_eq_lem_7598 l)⟩

theorem mvpoly_poly_exists_lem_72 {e : ℕ} (q : P.L[X]) : ((aeval (matrixLinearDef_794 Y e) q : lin_indep_eq_lem Y e) : Y.E) = aeval (artinGaloisDef_50 Y) q :=
  (aeval_algHom_apply (lin_indep_eq_lem Y e).val (matrixLinearDef_794 Y e) q).symm.trans rfl

variable (Y) in
def mvpolyPolyIdealDef_128 (e : ℕ) : Ideal (lin_indep_eq_lem Y e) := Ideal.span {matrixLinearDef_794 Y e - (e : lin_indep_eq_lem Y e)}

variable (Y) in
abbrev MatrixLinearStruct92 (e : ℕ) : Type := lin_indep_eq_lem Y e ⧸ mvpolyPolyIdealDef_128 Y e

variable (Y) in
def reduce (e : ℕ) : lin_indep_eq_lem Y e →ₐ[P.L] MatrixLinearStruct92 Y e := Ideal.Quotient.mkₐ P.L (mvpolyPolyIdealDef_128 Y e)

theorem matrix_linear_eq_zero_lem_682 (e : ℕ) : reduce Y e (matrixLinearDef_794 Y e) = (e : MatrixLinearStruct92 Y e) := by
  have h : reduce Y e (matrixLinearDef_794 Y e - (e : lin_indep_eq_lem Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem matrix_linear_eq_lem_3018 (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (matrixLinearDef_794 Y e) q) = algebraMap P.L (MatrixLinearStruct92 Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, matrix_linear_eq_zero_lem_682, ← map_natCast (algebraMap P.L (MatrixLinearStruct92 Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def sumDef_92 (e : ℕ) (l : Fin (𝓑.m + 1)) : MatrixLinearStruct92 Y e := reduce Y e (matrixLinearDef_376 Y e l)

theorem sum_eq_lem_1404 (e : ℕ) (x : lin_indep_eq_lem Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (artinGaloisDef_50 Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • sumDef_92 Y e l := by
  have : x = ∑ l, aeval (matrixLinearDef_794 Y e) (a l) * matrixLinearDef_376 Y e l := by
    apply Subtype.ext
    simp [hx, mvpoly_poly_exists_lem_72, matrixLinearDef_376]
  rw [this, map_sum]
  simp [matrix_linear_eq_lem_3018, sumDef_92, Algebra.smul_def]

theorem submodule_le_lem_242 (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (sumDef_92 Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := sum_eq_lem_1404 e (aeval (matrixLinearDef_794 Y e) h * x) a (by simpa [mvpoly_poly_exists_lem_72] using ha)
  rw [map_mul, matrix_linear_eq_lem_3018, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem lin_indep_sum_mem_lem (e : ℕ) : LinearIndependent P.L (sumDef_92 Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • matrixLinearDef_376 Y e l) ∈ mvpolyPolyIdealDef_128 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, sumDef_92] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (artinGaloisDef_50 Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [matrixLinearDef_794, matrixLinearDef_376] using congrArg Subtype.val ho
  have hz := witt_subspace_eq_zero_of_sum_lem Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (artinGaloisDef_50 Y) h * ((o : Y.E) * (artinGaloisDef_50 Y - e)) -
          (artinGaloisDef_50 Y - e) * (aeval (artinGaloisDef_50 Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def matrixDef_80 (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (MatrixLinearStruct92 Y e) :=
  Basis.mk (lin_indep_sum_mem_lem e) (submodule_le_lem_242 e)

variable (Y) in
def matrixDef_360 (e : ℕ) : lin_indep_eq_lem Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (matrixDef_80 Y e)).comp (reduce Y e)

theorem sum_eq_lem_2256 (e : ℕ) (l : Fin (𝓑.m + 1)) : matrixDef_80 Y e l = sumDef_92 Y e l :=
  Basis.mk_apply _ _ _

theorem sum_eq_lem_406 (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (matrixDef_80 Y e).repr (∑ i, c i • sumDef_92 Y e i) a = c a := by
  simp_rw [← sum_eq_lem_2256]
  rw [Basis.repr_sum_self]

theorem matrix_linear_eq_lem_11664 (e : ℕ) (f : lin_indep_eq_lem Y e) (a b : Fin (𝓑.m + 1)) :
    matrixDef_360 Y e f a b = (matrixDef_80 Y e).repr (reduce Y e (f * matrixLinearDef_376 Y e b)) a := by
  simp [matrixDef_360, Algebra.leftMulMatrix_eq_repr_mul, sum_eq_lem_2256, sumDef_92]

theorem matrix_linear_eq_lem_1772 (j : 𝓑.WittSubspaceNs16 ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.prop_fld_666, Y.prop_fld_2092]
  simp [Algebra.smul_def, mul_comm]

theorem sum_eq_lem_2434 (e : ℕ) (j : 𝓑.WittSubspaceNs16 ⊕ ι) (x : lin_indep_eq_lem Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • sumDef_92 Y e i) :
    reduce Y e ⟨Y.pd j x, matrix_linear_mem_lem_900 j x.2⟩ = ∑ i, P.pd j (c i) • sumDef_92 Y e i := by
  have h0 : x - ∑ i, c i • matrixLinearDef_376 Y e i ∈ mvpolyPolyIdealDef_128 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, sumDef_92]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (artinGaloisDef_50 Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [matrixLinearDef_794, matrixLinearDef_376] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (artinGaloisDef_50 Y - e) = 0 := by simp [artinGaloisDef_50, Y.prop_fld_666]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [matrix_linear_eq_lem_1772] at hd
  have h1 : (⟨Y.pd j x, matrix_linear_mem_lem_900 j x.2⟩ : lin_indep_eq_lem Y e) - ∑ i, P.pd j (c i) • matrixLinearDef_376 Y e i =
      ⟨Y.pd j o, matrix_linear_mem_lem_900 j o.2⟩ * (matrixLinearDef_794 Y e - e) := by
    apply Subtype.ext
    simp [matrixLinearDef_794, matrixLinearDef_376]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, matrix_linear_mem_lem_900 j x.2⟩ : lin_indep_eq_lem Y e) -
      ∑ i, P.pd j (c i) • matrixLinearDef_376 Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [sumDef_92] using h2

theorem matrix_linear_eq_lem_4480 (e : ℕ) (j : 𝓑.WittSubspaceNs16 ⊕ ι) (f : lin_indep_eq_lem Y e) :
    matrixDef_360 Y e ⟨Y.pd j f, matrix_linear_mem_lem_900 j f.2⟩ = (matrixDef_360 Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, matrix_linear_eq_lem_11664, matrix_linear_eq_lem_11664]
  set c := fun i => (matrixDef_80 Y e).repr (reduce Y e (f * matrixLinearDef_376 Y e b)) i with h_step_hyp_53444
  have hc : reduce Y e (f * matrixLinearDef_376 Y e b) = ∑ i, c i • sumDef_92 Y e i := by
    conv_lhs => rw [← (matrixDef_80 Y e).sum_repr (reduce Y e (f * matrixLinearDef_376 Y e b))]
    simp [c, sum_eq_lem_2256]
  have hd := sum_eq_lem_2434 e j (f * matrixLinearDef_376 Y e b) c hc
  have : (⟨Y.pd j ((f * matrixLinearDef_376 Y e b : lin_indep_eq_lem Y e) : Y.E), matrix_linear_mem_lem_900 j (f * matrixLinearDef_376 Y e b).2⟩ :
      lin_indep_eq_lem Y e) = ⟨Y.pd j f, matrix_linear_mem_lem_900 j f.2⟩ * matrixLinearDef_376 Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, matrixLinearDef_376, Y.prop_fld_666, mul_comm])
  rw [this] at hd
  rw [hd, sum_eq_lem_406]

theorem matrix_linear_ne_zero_lem_854 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem matrix_linear_ne_zero_lem_534 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.polynomial_rings_exists_lem_18 p = aeval (artinGaloisDef_50 Y) (X - C (P.x p 𝓑.t)) := by
  simp [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, artinGaloisDef_50]

theorem matrix_linear_ne_zero_lem_230 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.polynomial_rings_exists_lem_18 p ≠ 0 := by
  intro h
  rw [matrix_linear_ne_zero_lem_534] at h
  have := witt_subspace_eq_zero_of_sum_lem Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (artinGaloisDef_50 Y)), ite_mul, matrix_linear_eq_lem_9596] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem sum_eq_lem_1506 (p : 𝓑.WittSubspaceNs16 ⊕ ι) :
    Y.polynomial_rings_exists_lem_18 p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [ArtinGaloisDefsNs.kernel, mul_div_cancel₀ _ (matrix_linear_ne_zero_lem_230 p)]

theorem matrix_linear_mem_lem_2340 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.kernel p ∈ lin_indep_eq_lem Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using matrix_linear_ne_zero_lem_854 (P := P) e p, ?_⟩
  rw [← matrix_linear_ne_zero_lem_534, sum_eq_lem_1506]
  refine MatrixLinearNs450.core_arithmetic_prop_lem_8 _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (artinGaloisDef_50 Y)]
  exact (matrix_linear_eq_lem_7598 l).matrix_linear_prop_lem_572 _

variable (Y) in
def sumDef_174 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : lin_indep_eq_lem Y e := ⟨Y.kernel p, matrix_linear_mem_lem_2340 e p⟩

theorem sum_eq_lem_230 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : reduce Y e (sumDef_174 Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • matrixLinearDef_376 Y e l) := by
  have h : aeval (matrixLinearDef_794 Y e) (X - C (P.x p 𝓑.t)) * sumDef_174 Y e p = ∑ l, P.x p (𝓑.dual l) • matrixLinearDef_376 Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, mvpoly_poly_exists_lem_72, sumDef_174, matrixLinearDef_376]
    rw [← matrix_linear_ne_zero_lem_534, sum_eq_lem_1506]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, matrix_linear_eq_lem_3018, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (matrix_linear_ne_zero_lem_854 e p), one_smul]

theorem matrix_linear_eq_lem_6426 (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    matrixDef_360 Y e (matrixLinearDef_376 Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [matrix_linear_eq_lem_11664, sum_eq_lem_1404 e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [matrixLinearDef_376, sum_eq_lem_142]), sum_eq_lem_406,
    eval_map_algebraMap]

theorem sum_eq_lem_1590 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) : matrixDef_360 Y e (sumDef_174 Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • matrixDef_360 Y e (matrixLinearDef_376 Y e l) := by
  have : matrixDef_360 Y e (sumDef_174 Y e p) =
      matrixDef_360 Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • matrixLinearDef_376 Y e l) := by
    simp only [matrixDef_360, AlgHom.comp_apply, sum_eq_lem_230]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem matrix_linear_mem_lem_422 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.core_arithmetic_prop_lem_12 {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem matrix_linear_mem_lem_1556 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : K) : P.x p f ∈ P.core_arithmetic_prop_lem_12 {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem matrix_linear_mem_lem_1794 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    matrixDef_360 Y e (sumDef_174 Y e p) a b ∈ P.core_arithmetic_prop_lem_12 {p} := by
  rw [sum_eq_lem_1590, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (matrix_linear_mem_lem_1556 p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, matrix_linear_eq_lem_6426]
  exact mul_mem (matrix_linear_mem_lem_1556 p _) (matrix_linear_mem_lem_422 e p _)

theorem artin_galois_eq_lem_2492 (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem sum_eq_lem_2174 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, artin_galois_eq_lem_2492]
  rw [this, Basis.repr_sum_self]

theorem matrix_linear_eq_zero_lem_394 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.prop_fld_1652, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.prod_mem_lem_156 l h

theorem sum_prod_eq_lem_44 (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply inj_prop_lem_130 (𝓑 := 𝓑)
  rw [← sum_eq_lem_2174, matrix_linear_eq_zero_lem_394]
  split_ifs <;> simp

variable [CharZero k]

theorem matrix_linear_eq_lem_11544 : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.artin_galois_eq_lem_924, matrix_linear_eq_zero_lem_394]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem matrix_linear_eq_lem_2224 (e : ℕ) (p : 𝓑.WittSubspaceNs16 ⊕ ι) :
    (matrixDef_360 Y e (sumDef_174 Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (matrixDef_360 Y e (matrixLinearDef_376 Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, matrix_linear_eq_lem_6426]
    rw [← map_sum, sum_prod_eq_lem_44]
    split_ifs <;> simp
  rw [sum_eq_lem_1590, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, matrix_linear_eq_lem_11544, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end MatrixLinearNs2916

theorem matrix_linear_eq_lem_5748 : MatrixLinearNs2916 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := MatrixLinearNs2916.lin_indep_eq_lem Y e
    mat := MatrixLinearNs2916.matrixDef_360 Y e
    schemes_curves_eq_lem_248 := fun j _ hf => MatrixLinearNs2916.matrix_linear_mem_lem_900 j hf
    prop_fld_1608 := fun j f => MatrixLinearNs2916.matrix_linear_eq_lem_4480 e j f
    prop_fld_1478 := fun p => MatrixLinearNs2916.matrix_linear_mem_lem_2340 e p
    prop_fld_436 := fun p a b => MatrixLinearNs2916.matrix_linear_mem_lem_1794 e p a b
    prop_fld_1542 := fun p => MatrixLinearNs2916.matrix_linear_eq_lem_2224 e p }⟩

end Corollaries.Curves
