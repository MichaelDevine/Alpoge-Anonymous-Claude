module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart24
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {x : σ.AbsVariant6 → k}

private theorem matrix_linear_le_lem_1574 {A : CoreArithmeticNs1746 k K} {s : Fin 3 → K} (h0 : s 0 ∈ matrixDef_200 A) (h1 : s 1 ∈ matrixDef_200 A)
    (hs0 : s 0 ≠ 0) (hx : artinGaloisDef_278 s ≠ 0) : (val_iff_lem_160 k (artinGaloisDef_278 s))⁻ ≤ val_iff_lem_160 k (s 0) + A := by
  have hmul : artinGaloisDef_278 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (artin_galois_iff_lem_798 hs0).1 h0 P
  have b := (artin_galois_iff_lem_798 hs1).1 h1 P
  have c := P.artin_galois_ne_zero_lem_4 hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    supp_eq_lem_4, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem matrix_linear_prop_lem_1182 {A : CoreArithmeticNs1746 k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : artinGaloisDef_278 s ≠ 0)
    (he : (val_iff_lem_160 k (artinGaloisDef_278 s))⁻ = val_iff_lem_160 k (s 0) + A) (P : CoreArithmeticNs226 k K) : ArtinGaloisNs998 A (s 0) P ∨ ArtinGaloisNs998 A (s 1) P := by
  have hmul : artinGaloisDef_278 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.artin_galois_ne_zero_lem_4 hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    supp_eq_lem_4, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold ArtinGaloisNs998
  rw [P.sum_eq_zero_lem_206 hs0, P.sum_eq_zero_lem_206 hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace WittSubspaceNs8

private theorem Core.matrix_linear_mem_lem_402 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x))
    (c : σ.Γ) (j : Fin 3) :
    σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c j ∈ matrixDef_200 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) := by
  have hm := h.artin_galois_mem_lem_1086 hc (σ.s c j)
  simp only [artinGaloisDef_68, σ.prop_fld_1860] at hm
  exact hm

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem Core.matrix_linear_eq_lem_7990 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) :
    σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base 1) 0 ^ 19 =
      σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.inf 0) *
          σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 ^ 9 +
        σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.inf 1) *
          σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 ^ 8 := by
  obtain ⟨matrix_linear_eq_lem_8968, -, hy⟩ := hc.deriv_ne_zero_lem_48
  have hinf := h.inf
  simp only [IsDerivAbsDvdPred] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, matrix_linear_eq_lem_8968.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [artinGaloisDef_798, artinGaloisDef_68, artinGaloisDef_1272, derivDef_126, σ.prop_fld_1358, pow_mul']
  have hz := pow_ne_zero σ.coreArithmeticDef_362 hy
  generalize aevalAeval ξ υ (derivative (mvpolyPolyDef_636 x σ.polynomial_rings_eq_lem_6236)) ^ σ.coreArithmeticDef_362 = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.matrix_linear_le_lem_952 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x))
    (P : CoreArithmeticNs226 k K) :
    0 ≤ P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P ∧
      -(P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P) ≤ P.nat_deg_exists_lem ξ ∧
      (1 ≤ P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P →
        P.nat_deg_exists_lem ξ = -1 ∧ P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P = 1) := by
  obtain ⟨matrix_linear_eq_lem_8968, hsep, -⟩ := hc.deriv_ne_zero_lem_48
  have hξ : ξ ≠ 0 := matrix_linear_eq_lem_8968.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.polynomial_rings_eq_lem_6236
  have hmul : ξ * σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 =
      σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 1 := by
    calc ξ * σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 =
        σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 *
          σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 := by rw [hc.prop_fld_1428]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (artin_galois_iff_lem_798 hs0).1 (h.matrix_linear_mem_lem_402 hc σ.polynomial_rings_eq_lem_6236 0) P
  have b := (artin_galois_iff_lem_798 hs1).1 (h.matrix_linear_mem_lem_402 hc σ.polynomial_rings_eq_lem_6236 1) P
  have c := P.artin_galois_ne_zero_lem_4 hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.IsArtinGaloisEqPred104 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base 0) P := fun hg => by
    have he := h.artin_galois_prop_lem_2344 hc hg
    unfold ArtinGaloisNs998 at he
    rw [P.sum_eq_zero_lem_206 hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.artin_galois_prop_lem_2344 hc ((h.artin_galois_prop_lem_1284 hc P).resolve_left hnot)
  unfold ArtinGaloisNs998 at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have matrix_linear_ne_zero_lem_686 := (artin_galois_iff_lem_392.1 (h.artin_galois_mem_lem_1086 hc (σ.inf 0))) P
  have hga := (artin_galois_iff_lem_392.1 (h.artin_galois_mem_lem_1086 hc (σ.inf 1))) P
  simp only [σ.prop_fld_1358, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at matrix_linear_ne_zero_lem_686 hga
  have core_arithmetic_eq_lem_15176 := P.1.map_add (σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.inf 0) *
      σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 ^ 9)
    (σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.inf 1) *
      σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0 ^ 8)
  rw [← h.matrix_linear_eq_lem_7990 hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.sum_eq_zero_lem_206 hs0] at core_arithmetic_eq_lem_15176
  have hv' := core_arithmetic_eq_lem_15176.trans (max_le_max (mul_le_mul_left matrix_linear_ne_zero_lem_686 _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : submoduleSuppDef k ξ P = P.nat_deg_exists_lem (matrixLinearDef_196 k P.u ξ) := artin_galois_ne_zero_lem_34 hsep P
  have h_step_hyp_59630 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_686 P hreg)
    omega
  have h_sum_le_hyp_134 : ¬0 ≤ P.nat_deg_exists_lem ξ := fun h0 => h_step_hyp_59630 ((P.val_eq_zero_lem_16 ξ).1 h0)
  have core_arithmetic_exists_lem_828 : matrixLinearDef_196 k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [CoreArithmeticNs226.nat_deg_exists_lem, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := artin_galois_le_lem_3214 P hξ
  rw [P.sum_eq_zero_lem_206 core_arithmetic_exists_lem_828, WithZero.exp_le_exp] at hd
  omega

theorem Core.matrix_linear_le_lem_1616 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) :
    (∀ P : CoreArithmeticNs226 k K, -1 ≤ P.nat_deg_exists_lem ξ) ∧
      (val_iff_lem_160 k ξ)⁻ = val_iff_lem_160 k (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) +
        ((4 : ℕ) : ℤ) • submoduleSuppDef k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.matrix_linear_le_lem_952 hc P
    by_cases ho : 1 ≤ P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.matrix_linear_le_lem_952 hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      supp_eq_lem_4, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.nat_deg_exists_lem (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) σ.polynomial_rings_eq_lem_6236 0) + 4 * submoduleSuppDef k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.witt_subspace_eq_lem_2302 (h : Core x) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362) (hc : ArtinGaloisNs1122 ξ υ (mvpolyPolyDef_326 x)) :
    MatrixLinearNs2520 x ξ υ := by
  have hp := h.nat_deg_eq_lem_198 hk hc
  obtain ⟨-, hsep, -⟩ := hp.deriv_ne_zero_lem_48
  have IsPolyCoeffNatDegLePred6 : ∀ c, (val_iff_lem_160 k (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c))⁻.degree = σ.coreArithmeticDef_362 := fun c => by
    rw [finrank_deg_eq_lem_2 (hp.CombinatoricsGraphNs350 c).transcendental, ← (hp.CombinatoricsGraphNs350 c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (deg_eq_lem_46 hsep).1
  have hg := σ.two_le
  have h_step_hyp_43076 : genus k K = σ.g := by
    have h1 := IsPolyCoeffNatDegLePred6 σ.polynomial_rings_eq_lem_6236
    rw [hp.prop_fld_1428, (h.matrix_linear_le_lem_1616 hp).2, map_add, deriv_deg_le_of_mvpoly_poly_lem, map_zsmul, hdx, coreArithmeticDef_362] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have h_supp_mem_hyp_54 : ∀ c P, ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0) P ∨
      ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 1) P := fun c =>
    matrix_linear_prop_lem_1182 (hp.ne_zero c) (hp.CombinatoricsGraphNs350 c).transcendental.ne_zero <|
      artin_galois_eq_of_deg_lem_8 (matrix_linear_le_lem_1574 (h.matrix_linear_mem_lem_402 hp c 0) (h.matrix_linear_mem_lem_402 hp c 1) (hp.ne_zero c)
        (hp.CombinatoricsGraphNs350 c).transcendental.ne_zero) <| by
        have h1 := IsPolyCoeffNatDegLePred6 c
        simp only [artinGaloisDef_1550] at h1
        rw [h1, map_add, deriv_deg_le_of_mvpoly_poly_lem, map_zsmul, hdx, h_step_hyp_43076, coreArithmeticDef_362]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { finrank_mem_lem_8 := h_step_hyp_43076
      natDegree_eq := hp.natDegree_eq
      artin_galois_eq_lem_7100 := fun c =>
        { mem := h.matrix_linear_mem_lem_402 hp c
          free := h_supp_mem_hyp_54 c
          transcendental := (hp.CombinatoricsGraphNs350 c).transcendental
          artin_galois_eq_lem_5068 := (hp.CombinatoricsGraphNs350 c).artin_galois_eq_lem_5068
          CombinatoricsGraphNs350 := hp.CombinatoricsGraphNs350 c
          nat_deg_fld_2 := by rw [hp.natDegree_eq c]; exact hp.nat_deg_fld_2 c
          IsMvpolyPolyExistsPred114 := hp.IsMvpolyPolyExistsPred114 c }
      prop_fld_1428 := hp.prop_fld_1428
      prop_fld_1776 := hp.prop_fld_1776
      mem := h.artin_galois_mem_lem_1086 hp
      cover := h.artin_galois_prop_lem_1284 hp
      discr_log_prime_le_lem := (h.matrix_linear_le_lem_1616 hp).1
      value := h.artin_galois_eq_lem_6860 hp }

theorem MatrixLinearNs2520.MatrixLinearStruct10 (h : MatrixLinearNs2520 x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.CoreArithmeticStepNs2}
    {L : α → CoreArithmeticStruct2 d → k} (hL : PolynomialRingsNs88 x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (f a)) = submoduleDef_316 k ξ w := by
  obtain ⟨matrix_linear_eq_lem_8968, hsep, -⟩ := h.toMatrixLinearNs52.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have h_step_hyp_7254 : ∀ a, σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (f a) =
      derivDef_126 ξ υ (mvpolyPolyDef_326 x) σ.coreArithmeticDef_362 w (coreArithmeticDef_2572 x (f a)) := fun a => by
    simp only [artinGaloisDef_68, artinGaloisDef_1272, hf a]
  have hli : LinearIndependent k fun a => σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [h_step_hyp_7254] at ht
    rw [← sum_mem_lem_470] at ht
    have h0 : derivDef_126 ξ υ (mvpolyPolyDef_326 x) σ.coreArithmeticDef_362 w (∑ a, t a • coreArithmeticDef_2572 x (f a)) =
        derivDef_126 ξ υ (mvpolyPolyDef_326 x) σ.coreArithmeticDef_362 w 0 := by
      rw [ht]
      simp [derivDef_126]
    rw [matrix_linear_eq_lem_8968.artin_galois_iff_lem_128 hsep, sub_zero] at h0
    exact congrFun (CoreArithmeticNs2890.core_arithmetic_eq_zero_of_sum_lem (nat_deg_eq_lem_10 x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (f a)) ≤
      submoduleDef_316 k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := finrank_eq_lem_324 hsep hw (h.finrank_mem_lem_8 ▸ hg)
  rw [h.finrank_mem_lem_8] at hrank
  have hfin : Module.finrank k (submoduleDef_316 k ξ w) = Fintype.card α := by
    have h_card_eq_hyp_66 : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans h_card_eq_hyp_66.symm
  have : FiniteDimensional k (submoduleDef_316 k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end WittSubspaceNs8

end Arithmetic2.CurveReduction
