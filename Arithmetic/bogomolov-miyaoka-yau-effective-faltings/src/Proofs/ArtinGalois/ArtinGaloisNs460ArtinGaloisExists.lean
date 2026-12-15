import Proofs.ArtinGalois.ArtinGaloisNs460TensorLiouville2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs858
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem artin_galois_exists_lem_770 (hf : Transcendental K f) : tot_deg_sum_prod_exists_lem W f⁻¹ = tot_deg_sum_prod_exists_lem W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem artin_galois_eq_lem_3848 (T : ν.ConvexMeasureAlgebraNs) : ∃ ν' : ArtinGaloisNs3152 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.core_arithmetic_eq_lem_14220 = ν.core_arithmetic_eq_lem_14220 ∧ ν'.ConvexMeasureAlgebraNs := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) : V.zmodZmodDef f ≠ 0 := by simpa using val_ne_zero_lem_12 hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.prop_fld_576 j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.PolynomialRingsStruct14 (residue W a) ≠ 0 := by simpa using a0
    have polynomial_rings_le_lem_1128 := b.1.val_iff_lem_198.1 (b.1.val_iff_lem_208 a ▸ a3)
    rw [artin_galois_eq_lem_8572 hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((artin_galois_ne_zero_lem_770 o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.core_arithmetic_eq_lem_7778 (artin_galois_exists_lem_770 (W := W) ν.tr ▸ hb :).1 (val_iff_lem.1 (by simp [polynomial_rings_le_lem_1128])), b.1.core_arithmetic_ne_zero_lem_542 polynomial_rings_le_lem_1128,
      b.1.core_arithmetic_ne_zero_lem_542 (b.1.val_iff_lem_198.1 (u hb)), b.1.val_iff_lem_208, inv_sub_inv (u hb) a3, ← o]
    exact artin_galois_eq_lem_10138 (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [artin_galois_exists_lem_770 ν.tr] at hb
    rw [b.1.core_arithmetic_ne_zero_lem_542 (b.1.val_iff_lem_198.1 (u hb)), ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : CoreArithmeticNs1746 K L}

theorem prod_eq_zero_of_coeff_lem (T : ν.ConvexMeasureAlgebraNs) (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (hU : WittSubspaceWeightNs2 W U) (s : ∀ x, ¬ ConvexMeasureNs1152 K U x) :
    ∃ l, GeneralPosition ν d C (core_arithmetic_eq_lem_236 W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := core_arithmetic_mem_lem_204 ν T hU (s _) hr
    exact ⟨_, e ▸ artin_galois_prop_lem_48 ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := artin_galois_eq_lem_3848 ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := core_arithmetic_mem_lem_204 ν' T' hU (s _) hr
    obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := artin_galois_prop_lem_48 ν' c T' hd hC
    rw [e, core_arithmetic_iff_lem_874 ν.tr hU] at g2 coreArithmeticDef_2204
    refine ⟨_, g1, fun P i => g2 P ((core_arithmetic_iff_lem_874 ν.tr (artin_galois_eq_lem_7096 W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact coreArithmeticDef_2204 b' (artin_galois_exists_lem_770 (W := W) ν.tr ▸ hb :) ((core_arithmetic_iff_lem_874 ν.tr (artin_galois_eq_lem_3492 b')).trans i)

def artinGaloisDef_480 (V : Comp2 L W) (b : MatrixLinearNs118 L W) : CoreArithmeticNs1746 (ResidueField W) V.PolynomialRingsStruct14 := if h : b.1 = V then IsConvexMeasureExistsPred2 (h ▸ b.2) else 0

theorem artin_galois_eq_lem_1332 : artinGaloisDef_480 b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [artinGaloisDef_480, Finsupp.single_apply]
  · simp [artinGaloisDef_480, n]

theorem deg_sum_exists_lem : (artinGaloisDef_480 V b).degree = if b.1 = V then 1 else 0 := by
  rw [artinGaloisDef_480]; split_ifs <;> simp

theorem deg_sum_mem_lem (T : ν.ConvexMeasureAlgebraNs) (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) : ∃ c : MatrixLinearNs1722 W f,
    c.D = C + ∑ j, IsConvexMeasureExistsPred2 (Q j) + val_iff_lem_160 K (d f) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree = 2 * V.g - 2 + ν.mvpolyPolyDef_276 V := by
  have (V : Comp2 L W) : ∃ δ E, V ∈ tot_deg_sum_prod_exists_lem W f → PolynomialRingsNs448 d f V δ ∧ SchemesCurvesNs732 δ E := by
    by_cases hV : V ∈ tot_deg_sum_prod_exists_lem W f
    · obtain ⟨δ, -, D⟩ := artin_galois_exists_lem_254 hd hV
      exact ⟨δ, _, fun _ => ⟨D, (schemes_curves_exists_lem_208 D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : WittSubspaceWeightNs2 W U) (s) := Classical.epsilon_spec (prod_eq_zero_of_coeff_lem ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => GeneralPosition ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, artinGaloisDef_480 V b + ∑ j, artinGaloisDef_480 V (ν.core_arithmetic_eq_lem_14220 j),
    fun b hb => (g _ (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b)).tensor_liouville_prop_lem_2 ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (artin_galois_eq_lem_7096 W P) (artin_galois_iff_lem_888 W P)
    rw [sum_prod_ne_zero_lem_10 _ k.ne (schemes_curves_ne_zero_lem_158 hd ν.tr), k.generic P rfl, Finsupp.add_apply, supp_eq_lem_4]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, artin_galois_eq_lem_1332, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, deg_sum_exists_lem, ((hE V hV).2.abelianHeightsDef_12 (hE V hV).1.1).deg_ne_lem.1, Finset.sum_boole, add_assoc]
    rfl

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs858 ArtinGaloisNs460

theorem artin_galois_eq_lem_9312 (h : CoreArithmeticStruct14) : WittSubspaceNs1084 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := val_iff_lem_12 L h.toCoreArithmeticStruct386 hW
  exact ⟨artin_galois_eq_lem_3848 ν T, deg_sum_mem_lem ν T hd hC, fun k η hη U hU s hr => artin_galois_eq_of_sum_lem_6 ν T hd hC hη hU s hr⟩

end Arithmetic2.CoreArithmeticNs50
