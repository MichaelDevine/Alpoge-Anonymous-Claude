module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois266
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLe158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart86
public import Proofs.ArtinGalois.FieldIdealZmod
public import Proofs.WittSubspace.AnalyticZeroFreeCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs3012SumMemPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ClosedMatrixDvdIdeal

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2668
open PlacedTensorLiouville AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : CoreArithmeticNs226 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (val_fld_6550 : ArtinGaloisStableNs (h.A.pl p.1.P).T h.ω p.1.P p.1.prime_eventually_lem u f)

theorem artin_galois_prop_of_ideal_matrix_lem_2 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 p.1.ι S).map (t.map p.1.ι)) =
      val_fld_6550.T'.artinGaloisDef_56 (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* PrimeZmodPrimeStruct p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [finrank_card_eq_of_discr_lem (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* PrimeZmodPrimeStruct p.1.P) := Fintype.ofFinite _
  have hsum := h.sum_mem_of_matrix_lem_4 p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := AnalyticZeroFree.witt_subspace_prop_of_matrix_prime_lem_4 (A := h.A) p.1.P (matrixDef_8 h.ω (ε 1 • t)) (h.e κ S)
  have h_step_hyp_40868 := AnalyticZeroFree.Field.ArtinGaloisClosedNs2.artin_galois_prop_of_ideal_matrix_lem h p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S
  have h_abs_hyp_36 : ∀ ι : 𝓞 L →+* PrimeZmodPrimeStruct p.1.P,
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have matrix_linear_le_lem_796 : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := prop_fld_734 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, matrix_linear_le_lem_796]
      rw [hm]
    · have witt_subspace_eq_zero_lem_174 : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (prime_mem_lem_20 ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, witt_subspace_eq_zero_lem_174]
      rw [hm, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
      exact ConvexMeasureNs826.convex_measure_eq_zero_lem_754
  have h_step_hyp_10712 := AnalyticZeroFree.Field.ArtinGaloisNs3012.sum_mem_of_prime_card_lem Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.matrix_linear_prop_of_matrix_lem_126 ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at h_step_hyp_10712
  simp_rw [← h_abs_hyp_36] at h_step_hyp_10712
  have h_eq_hyp_322 : (f : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * val_fld_6550.T'.artinGaloisDef_56 (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) := by
    rw [← h_step_hyp_10712, hsum, ← h_step_hyp_40868]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro core_arithmetic_eq_zero_lem_46
    have h_ne_zero_hyp_494 : f = 0 := by exact_mod_cast core_arithmetic_eq_zero_lem_46
    rw [h_ne_zero_hyp_494, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.prime_eventually_lem := hsub ▸ Submodule.mem_top
    simp [Pair.prime_eventually_lem, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf h_eq_hyp_322

end AnalyticZeroFree.Field.ArtinGaloisNs2668
