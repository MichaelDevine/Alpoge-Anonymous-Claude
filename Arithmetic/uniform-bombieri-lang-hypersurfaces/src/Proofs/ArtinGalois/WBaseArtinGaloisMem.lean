import Proofs.PolynomialRings.WArtinGaloisNs2734

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs1382.W
open Set UniformPoints2.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_mem_lem_580 (O : ValuationSubring K) (o : ArtinGaloisNs3042.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem val_eq_lem_112 [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : ArtinGaloisNs3042.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, artin_galois_mem_lem_580 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, artin_galois_mem_lem_580 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem abs_eq_lem_1416 {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.val_fld_2968.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem artin_galois_le_lem_1764 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ UniformBounds.ht z O := by
  unfold UniformBounds.ht
  exact le_max_left _ _

theorem artin_galois_prop_lem_1220 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : AbelianHeightsNs490 k z c x) (e : c ≤ c') :
    AbelianHeightsNs490 k z c' x := by
  unfold AbelianHeightsNs490 at h ⊢
  obtain ⟨φ, schemesCurvesDef_408, hφ⟩ := h
  exact ⟨φ, schemesCurvesDef_408, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (artin_galois_le_lem_1764 z O) e
    | exact pow_le_pow_right_of_le_one' (artin_galois_le_lem_1764 z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (artin_galois_le_lem_1764 z O) e))⟩
end base

theorem artin_galois_eq_lem_6626 {n s B B' : ℕ} (h : PolynomialRingsNs410 n s B) (e : B ≤ B') : PolynomialRingsNs410 n s B' := by
  unfold PolynomialRingsNs410 UniformBounds.MatrixLinearStruct36 at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => artin_galois_prop_lem_1220 (m ξ hξ) e, v⟩

theorem artin_galois_eq_lem_1030 {n s B : ℕ} (e : s < n) : PolynomialRingsNs410 n s B := by
  unfold PolynomialRingsNs410 UniformBounds.MatrixLinearStruct36
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem artin_galois_eq_lem_8070 {s B : ℕ} (b : 1 ≤ B) : PolynomialRingsNs410 0 s B := by
  unfold PolynomialRingsNs410 UniformBounds.MatrixLinearStruct36
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, MatrixLinearNs2180, -⟩ := d
  haveI := abs_eq_lem_1416 tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold AbelianHeightsNs490
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : UniformBounds.ht ![(1 : K)] O ≤ 1 := by
      unfold UniformBounds.ht ArtinGaloisNs3042.valDef_34
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (artin_galois_le_lem_1764 z O) B
    | exact one_le_pow' (artin_galois_le_lem_1764 z O)
    | exact (pow_zero (UniformBounds.ht z O)).symm.trans_le (pow_le_pow_right' (artin_galois_le_lem_1764 z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact val_eq_lem_112 O' o' fun h0 => MatrixLinearNs2180 (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem abs_eq_lem_664 (polynomial_rings_eq_lem_1706 : IsPolynomialRingsEqPred990) : ∀ n s, PolynomialRingsNs410 n s (SchemesCurvesNs264 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact artin_galois_eq_lem_8070 (AbelianHeightsNs314.abelian_heights_le_lem_14 (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine artin_galois_eq_lem_6626 (polynomial_rings_eq_lem_1706 n s _ (ih _)) ?_
    have hf : AbelianHeightsNs314 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) .abelian_heights_le_lem_14)
    have hE : AbelianHeightsNs314 6 (5 * n + 1 + 3) s (SchemesCurvesNs264 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := AbelianHeightsNs314.matrix_linear_exists_lem_20 le_rfl hf
    have hs := AbelianHeightsNs314.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((AbelianHeightsNs314.mul hs hs).mono (by omega))

end UniformPoints2.CoreArithmeticNs1382.W
