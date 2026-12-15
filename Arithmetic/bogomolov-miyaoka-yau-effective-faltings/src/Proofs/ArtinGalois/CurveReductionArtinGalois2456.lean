module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.CoreArithmeticStepNs2 → k[X][Y]}

private theorem artin_galois_prop_lem_2456 {A : CoreArithmeticNs1746 k K} {s f : K} {P : CoreArithmeticNs226 k K} (h : ArtinGaloisNs998 A s P) (hf : f ≠ 0) :
    ArtinGaloisNs998 (A - val_iff_lem_160 k f) (s * f) P := by
  rw [ArtinGaloisNs998, map_mul, h, P.sum_eq_zero_lem_206 hf, ← WithZero.exp_add, Finsupp.sub_apply, supp_eq_lem_4, sub_eq_add_neg]

theorem ArtinGaloisNs2528.core_arithmetic_eq_lem_72 {A : CoreArithmeticNs1746 k K} {s : Fin 3 → K} {E : k[X][Y]} (h : ArtinGaloisNs2528 A s E) {f : K} (hf : f ≠ 0) :
    ArtinGaloisNs2528 (A - val_iff_lem_160 k f) (fun j => s j * f) E ∧ artinGaloisDef_278 (fun j => s j * f) = artinGaloisDef_278 s ∧
      artinGaloisDef_1564 (fun j => s j * f) = artinGaloisDef_1564 s := by
  have hx : artinGaloisDef_278 (fun j => s j * f) = artinGaloisDef_278 s := mul_div_mul_right _ _ hf
  have hy : artinGaloisDef_1564 (fun j => s j * f) = artinGaloisDef_1564 s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (artin_galois_prop_lem_2456 · hf) (artin_galois_prop_lem_2456 · hf), ?_, ?_⟩,
    ?_, h.nat_deg_fld_2, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [artin_galois_iff_lem_658 (mul_ne_zero e hf), witt_subspace_ne_zero_lem_262 e hf]
    convert (artin_galois_iff_lem_658 e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.artin_galois_eq_lem_5068
  · rw [hx, hy]; exact h.CombinatoricsGraphNs350
  · rw [hx]; exact h.IsMvpolyPolyExistsPred114

namespace WittSubspaceNs8

theorem artin_galois_prop_lem_2600 (hg : genus k K = σ.g) {x₀ : K} (hx₀ : IsDerivCoeffExistsPred2 k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef k x₀) (s c) (G c)) (hξ : ξ = artinGaloisDef_278 (s σ.polynomial_rings_eq_lem_6236))
    (h_mem_hyp_920 : υ = artinGaloisDef_1564 (s σ.polynomial_rings_eq_lem_6236)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.artinGaloisDef_798 ξ υ G N c j = a • (s c j * matrixLinearDef_196 k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.artinGaloisDef_68 ξ υ G N t ∈ submoduleDef_316 k ξ (σ.wt t))
    (hcov : ∀ P : CoreArithmeticNs226 k K, ArtinGaloisNs3078 (artinGaloisDef_278 (s (σ.base 0))) (artinGaloisDef_1564 (s (σ.base 0))) (G (σ.base 0)) P ∨
      ArtinGaloisNs3078 (artinGaloisDef_278 (s (σ.base 1))) (artinGaloisDef_1564 (s (σ.base 1))) (G (σ.base 1)) P)
    (h_step_hyp_37360 : ∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem (s σ.polynomial_rings_eq_lem_6236 0) + (((4 : ℕ) : ℤ) • submoduleSuppDef k x₀) P ≤ 1) :
    σ.MatrixLinearNs52 ξ υ G N ∧ (∀ c, σ.artinGaloisDef_1550 ξ υ G N c = artinGaloisDef_278 (s c)) ∧ ∀ c, σ.artinGaloisDef_428 ξ υ G N c = artinGaloisDef_1564 (s c) := by
  have hsep : IsDerivCoeffExistsPred2 k ξ := hξ ▸ (hs σ.polynomial_rings_eq_lem_6236).IsMvpolyPolyExistsPred114
  have hD : matrixLinearDef_196 k ξ x₀ ≠ 0 := (artin_galois_iff_lem_552 hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * matrixLinearDef_196 k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have h_step_hyp_7254 : ∀ c, σ.artinGaloisDef_798 ξ υ G N c = fun j => s c j * (algebraMap k K a * matrixLinearDef_196 k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have h_step_hyp_42908 : ((4 : ℕ) : ℤ) • submoduleSuppDef k x₀ - val_iff_lem_160 k (algebraMap k K a * matrixLinearDef_196 k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • submoduleSuppDef k ξ := by
    rw [witt_subspace_ne_zero_lem_262 ha' (pow_ne_zero _ hD), artin_galois_iff_lem_718.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, artin_galois_iff_lem_230,
      artin_galois_eq_lem_1198 hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) (σ.artinGaloisDef_798 ξ υ G N c) (G c) ∧
      artinGaloisDef_278 (σ.artinGaloisDef_798 ξ υ G N c) = artinGaloisDef_278 (s c) ∧ artinGaloisDef_1564 (σ.artinGaloisDef_798 ξ υ G N c) = artinGaloisDef_1564 (s c) := by
    intro c
    rw [h_step_hyp_7254 c, ← h_step_hyp_42908]
    exact (hs c).core_arithmetic_eq_lem_72 hf
  have hcx : ∀ c, σ.artinGaloisDef_1550 ξ υ G N c = artinGaloisDef_278 (s c) := fun c => (hc c).2.1
  have h_mem_hyp_4048 : ∀ c, σ.artinGaloisDef_428 ξ υ G N c = artinGaloisDef_1564 (s c) := fun c => (hc c).2.2
  have IsPolyCoeffNatDegLePred6 : ∀ c, (G c).natDegree = σ.coreArithmeticDef_362 := fun c => by
    have e := (hc c).1.coeff_nat_deg_eq_lem
    rw [map_zsmul, (deg_eq_lem_46 hsep).1, hg, smul_eq_mul] at e
    simp only [coreArithmeticDef_362]
    push_cast at e
    omega
  have h_nat_deg_hyp_74 : ∀ P : CoreArithmeticNs226 k K, -1 ≤ P.nat_deg_exists_lem ξ := fun P => by
    have e := congrArg (· P) (hs σ.polynomial_rings_eq_lem_6236).combinatorics_graph_eq_lem_4602
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      supp_eq_lem_4, ← hξ] at e
    have := h_step_hyp_37360 P
    omega
  refine ⟨⟨hg, IsPolyCoeffNatDegLePred6, fun c => (hc c).1, (hcx _).trans hξ.symm, (h_mem_hyp_4048 _).trans h_mem_hyp_920.symm, hmem, fun P => ?_, h_nat_deg_hyp_74⟩,
    hcx, h_mem_hyp_4048⟩
  simpa only [IsArtinGaloisEqPred104, hcx, h_mem_hyp_4048] using hcov P

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem MatrixLinearNs52.artin_galois_eq_lem_6040 (h : σ.MatrixLinearNs52 ξ υ G N) : ArtinGaloisNs1122 ξ υ (G σ.polynomial_rings_eq_lem_6236) :=
  h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.1

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem MatrixLinearNs52.artin_galois_eq_lem_6484 (h : σ.MatrixLinearNs52 ξ υ G N) : IsDerivCoeffExistsPred2 k ξ :=
  h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.1

theorem MatrixLinearNs52.combinatorics_graph_eq_lem_4602 (h : σ.MatrixLinearNs52 ξ υ G N) (c : σ.Γ) :
    (val_iff_lem_160 k (σ.artinGaloisDef_1550 ξ υ G N c))⁻ = val_iff_lem_160 k (σ.artinGaloisDef_798 ξ υ G N c 0) + ((4 : ℕ) : ℤ) • submoduleSuppDef k ξ :=
  (h.artin_galois_eq_lem_7100 c).toIsChart.combinatorics_graph_eq_lem_4602

theorem MatrixLinearNs52.artin_galois_iff_lem_502 (h : σ.MatrixLinearNs52 ξ υ G N) (c : σ.Γ) (P : CoreArithmeticNs226 k K) :
    σ.IsArtinGaloisEqPred104 ξ υ G N c P ↔ ArtinGaloisNs998 (((4 * σ.coreArithmeticDef_362 : ℕ) : ℤ) • submoduleSuppDef k ξ)
      (σ.artinGaloisDef_1272 ξ υ G (4 * σ.coreArithmeticDef_362) (N (σ.s c 0) * σ.derivDef_90 G N c)) P := by
  have e : ((4 * σ.coreArithmeticDef_362 : ℕ) : ℤ) • submoduleSuppDef k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.nat_deg_eq_lem_198.artin_galois_eq_lem_2582 c, e, (h.artin_galois_eq_lem_7100 c).nat_deg_iff_lem_16]

theorem Core.artin_galois_prop_lem_864 {x : σ.AbsVariant6 → k} (h : Core x) (hA : σ.MatrixLinearNs52 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) :
    MatrixLinearNs2520 x ξ υ :=
  { hA with value := h.artin_galois_eq_lem_6860 hA.nat_deg_eq_lem_198 }

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem MatrixLinearNs2520.deriv_eq_lem_790 {x : σ.AbsVariant6 → k} (h : MatrixLinearNs2520 x ξ υ) (c : σ.Γ) (t : σ.CoreArithmeticStepNs2) :
    σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) t *
        aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
          (derivative (mvpolyPolyDef_636 x c)) ^ (σ.wt t * σ.coreArithmeticDef_362) =
      aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
        (coreArithmeticDef_472 x c t) * matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
      (derivative (mvpolyPolyDef_636 x c)) ≠ 0 :=
    (h.artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350.deriv_iff_lem_8.2 (h.artin_galois_eq_lem_7100 c).IsMvpolyPolyExistsPred114
  rw [h.value c t, artinGaloisDef_1016, derivDef_126, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end WittSubspaceNs8

end Arithmetic2.CurveReduction
