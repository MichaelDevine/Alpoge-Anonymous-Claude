import Proofs.ArtinGalois.CoreArithmeticNs626ZmodLtPred8
import Proofs.ArtinGalois.ArtinGaloisNs1388SumMemPrime

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
open PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388 Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem closed_submodule_mem_lem_6 (u : ArtinGaloisNs880.CoreArithmeticNs3786 p) : @IsClosed (MatrixLinearNs2538 u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := u.tendsto_eq_lem_400 x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := MatrixLinearNs2538 u)).2 mvpoly_poly_eq_lem_1986)
  rw [e]
  exact polynomial_rings_eq_lem_4406 hx
theorem norm_exists_lem_108 {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := res t t1
  have polynomial_rings_eq_lem_4406 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact combinatorics_graph_le_lem_32 t1 mvpoly_poly_eq_lem_1986.le
  refine ⟨b, matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_4406, lt_of_le_of_lt ?_ mvpoly_poly_eq_lem_1986⟩
  simpa using abelian_heights_le_lem (Finset.range p) (fun _ => t) (norm_nonneg _) polynomial_rings_eq_lem_4406 fun _ => ⟨t1, le_rfl⟩
theorem core_arithmetic_exists_lem_366 (u : ArtinGaloisNs880.CoreArithmeticNs3786 p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := norm_exists_lem_108 (C := MatrixLinearNs2538 u) u.polynomial_rings_eq_zero_of_inj_lem_4.2 a1
  have m := sub_mem a0 (pow_mem matrix_linear_eq_lem_4104 p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.polynomial_rings_eq_zero_of_inj_lem_4.1 _ m polynomial_rings_eq_lem_4406
theorem abs_exists_lem_364 {u : ArtinGaloisNs880.CoreArithmeticNs3786 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : ArtinGaloisNs880.LinearRecurrenceNs94} (h : σ ∈ IsPrimeAbsMemPred u e t) (c : ArtinGaloisNs880.IsPolynomialRingsEqPred1472 (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (artin_galois_eq_lem_8900 j a z).symm]

theorem core_arithmetic_eq_lem_24706 : IsPolyCoeffNatDegNeZeroPred8 := fun p hp u e t O _ abs_ne_zero_of_mvpoly_poly_lem_22 IsMvpolyPolyCoeffNeZeroPred u' s b r matrix_linear_mem_lem_1406 ht r1 st h hG hχ mv => by
  obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694, y2⟩ := sum_exists_lem_6 (C := MatrixLinearNs2538 u') hp.1 (mvpoly_poly_val_lt_lem_4 u') (core_arithmetic_exists_lem_366 u) e t IsMvpolyPolyCoeffNeZeroPred.1 IsMvpolyPolyCoeffNeZeroPred.2 s u'.K (closed_submodule_mem_lem_6 u')
    (fun a ha x => (u'.polynomial_rings_eq_zero_of_inj_lem_4.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (matrix_linear_mem_lem_1406 f).1, (matrix_linear_mem_lem_1406 f).2⟩) ht abs_ne_zero_of_mvpoly_poly_lem_22.alg b r1 h
    (abs_exists_lem_364 hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (abs_ne_zero_of_mvpoly_poly_lem_22.int y).2 core_arithmetic_le_lem_1694, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (abs_exists_lem_364 a c z) (d z)) sumDef_200, y2⟩
theorem matrix_linear_eq_lem_10818 : IsMatrixLinearEqPred512 := fun _ _ _ => core_arithmetic_eq_lem_24706

end PureShimura.MatrixLinearNs1454.CoreArithmeticNs626
