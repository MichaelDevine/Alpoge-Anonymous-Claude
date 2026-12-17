import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Prime.PrimeFinsetFinsuppLt

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_10383)
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 (aux_lem_11979 aux_eq_lem_3350 finsupp_eq_lem_75)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem aux_eq_lem_10575 (ω : ι → ℝ) (t s : aux_sym_384 dep → ℕ) :
    sumDef_110 p ω (t + s) = sumDef_110 p ω t + sumDef_110 p ω s := by
  simp only [sumDef_110, auxDef_8919, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem aux_eq_lem_11161 (ω : ι → ℝ) (s : aux_sym_87 dep) :
    sumDef_110 p ω s = aux_sym_10383 p ω s := by
  rw [aux_sym_10383, aux_lem_11979]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [auxDef_8919]
  ring

variable (p) in
private def sumDef_140 (a : aux_sym_87 dep) (t u : aux_sym_384 dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, sumDef_110 p ω u = sumDef_110 p ω t + aux_sym_10383 p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem aux_lem_29366 {a b : aux_sym_87 dep} {t e u : aux_sym_384 dep → ℕ} (hb : sumDef_140 p b t e)
    (ha : sumDef_140 p a e u) : sumDef_140 p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, aux_eq_lem_3350]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem aux_lem_8031 (t : aux_sym_384 dep → ℕ) (s : aux_sym_87 dep) : sumDef_140 p s t (t + s) := by
  refine ⟨fun ω => by rw [aux_eq_lem_10575, aux_eq_lem_11161], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem finsupp_eq_lem_92 {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : aux_sym_384 dep} {s : aux_sym_87 dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ aux_sym_10383 p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : aux_sym_10383 p ω s = aux_sym_10383 p ω (Finsupp.single β 1) := by
  have key : aux_sym_10383 p ω s = ω β.1.1 * aux_sym_10383 p 1 s := by
    rw [aux_sym_10383, aux_sym_10383, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, finsupp_eq_lem_75]
  ring

namespace AuxStruct160
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : AuxStruct160 p dep)

private def AuxNs3684 (R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop) (f : Z.N.toAuxStruct26.subalgebraDef_25) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem sum_eq_lem_884 : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem sum_eq_lem_493 (f : Z.N.toAuxStruct26.subalgebraDef_25) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.sum_eq_lem_884, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem aux_lem_10363 (f g : Z.N.toAuxStruct26.subalgebraDef_25) (t u : aux_sym_384 dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.sum_eq_lem_884, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem aux_lem_18729 (R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop) : Z.AuxNs3684 R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem aux_lem_21551 {R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop} {f g : Z.N.toAuxStruct26.subalgebraDef_25}
    (hf : Z.AuxNs3684 R f) (hg : Z.AuxNs3684 R g) : Z.AuxNs3684 R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases aux_sym_706 : Z.G.π u * f * Z.G.π t = 0
  · rw [aux_sym_706, zero_add] at h
    exact hg t u h
  · exact hf t u aux_sym_706

private theorem sum_mem_of_finset_lem_79 {R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toAuxStruct26.subalgebraDef_25) (h : ∀ k ∈ s, Z.AuxNs3684 R (f k)) : Z.AuxNs3684 R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.AuxNs3684 R) (fun _ _ => Z.aux_lem_21551) (Z.aux_lem_18729 R) h

private theorem aux_lem_31139 {R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop} {f : Z.N.toAuxStruct26.subalgebraDef_25}
    (c : aux_sym_7328 p) (hf : Z.AuxNs3684 R f) : Z.AuxNs3684 R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem aux_lem_17816 {R R' R'' : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop}
    {f g : Z.N.toAuxStruct26.subalgebraDef_25} (hf : Z.AuxNs3684 R f) (hg : Z.AuxNs3684 R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.AuxNs3684 R'' (f * g) := fun t u aux_sym_8036 => by
  rw [Z.aux_lem_10363] at aux_sym_8036
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem aux_lem_23392 {R : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop}
    {f : Z.N.toAuxStruct26.subalgebraDef_25} (s : aux_sym_384 dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.AuxNs3684 R f := fun t u aux_sym_8036 => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.aux_sym_8686 u _ hu, zero_mul] at aux_sym_8036
    exact (aux_sym_8036 rfl).elim

private theorem aux_lem_24514 {R R' : (aux_sym_384 dep → ℕ) → (aux_sym_384 dep → ℕ) → Prop} {f : Z.N.toAuxStruct26.subalgebraDef_25}
    (hf : Z.AuxNs3684 R f) (h : ∀ t u, R t u → R' t u) : Z.AuxNs3684 R' f :=
  fun t u aux_sym_8036 => h t u (hf t u aux_sym_8036)

section h_step_11543
variable [Fintype ι]

private theorem aux_lem_6731 : Z.AuxNs3684 (sumDef_140 p 0) 1 :=
  Z.aux_lem_23392 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using aux_lem_8031 (p := p) t 0

private theorem mvpoly_finsupp_lem_9 (β : aux_sym_384 dep) :
    Z.AuxNs3684 (sumDef_140 p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.aux_lem_21551 (Z.aux_lem_23392 (Pi.single β 1) (Z.aux_sym_8187 β) fun t => ?_)
    (Z.sum_mem_of_finset_lem_79 _ _ fun s hs => Z.aux_lem_23392 s (Z.fld_1291 β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact aux_lem_8031 t _
  · have hl := Z.aux_sym_8281 β s hs
    have aux_sym_8036 : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [aux_sym_10383, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 aux_sym_8036
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(aux_lem_8031 (p := p) t s).1, finsupp_eq_lem_92 hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem mvpoly_finsupp_lem_10 (β : aux_sym_384 dep) (k : ℕ) :
    Z.AuxNs3684 (sumDef_140 p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.aux_lem_6731
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.aux_lem_17816 ih (Z.mvpoly_finsupp_lem_9 β) fun _ _ _ hb ha => aux_lem_29366 hb ha

private theorem mvpoly_lem_196 (a : aux_sym_87 dep) :
    Z.AuxNs3684 (sumDef_140 p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.aux_lem_6731
  | add a b ha hb =>
    rw [← mul_one (1 : aux_sym_7328 p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.aux_lem_17816 ha hb fun _ _ _ hb' ha' => aux_lem_29366 hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.mvpoly_finsupp_lem_10 β k

end h_step_11543

private theorem of_mvpoly_lem_363 [Finite ι] (ψ : AuxStruct4 (aux_sym_7328 p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have h_step_38366 : Z.AuxNs3684 (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.sum_mem_of_finset_lem_79 _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.aux_lem_31139 _ (Z.aux_lem_24514 (Z.mvpoly_lem_196 a) fun t u h => by have := h.2; omega)
  have aux_sym_5406 : ∀ m : ℕ, Z.AuxNs3684 (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.aux_lem_23392 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.aux_lem_17816 ih h_step_38366 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.sum_eq_lem_493 (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra aux_sym_8036
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := aux_sym_5406 (top + 1) t u aux_sym_8036
  omega

end AuxStruct160

theorem aux_lem_8053 : mvpolyDef_200 := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.mvpoly_lem_196 a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.of_mvpoly_lem_363 (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end aux_sym_5167.AuxNs6095
