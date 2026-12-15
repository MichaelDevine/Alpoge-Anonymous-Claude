import Mathlib
import Proofs.ArtinGalois.DeductionArtinGaloisMem
import Proofs.ArtinGalois.DeductionArtinGaloisLePart4
import Proofs.WittSubspace.DeductionCoreArithmeticMem
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart3
import Proofs.ArtinGalois.DeductionArtinGaloisExistsPart4
import Proofs.ArtinGalois.DeductionSumProdMem
import Proofs.CoreArithmetic.DeductionProdMem306

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem artin_galois_exists_of_lin_indep_lem_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i → y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      x * y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      arithmeticAction K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j ∧
          norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * arithmeticAction K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α k → w - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      z * w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (artin_galois_le_lem_1070 α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, zmodDef_48⟩ : ∃ f : Additive (submoduleMatrixDef_18 K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : submoduleMatrixDef_18 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [zmodDef_48, zmodDef_48] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have matrix_linear_le_lem_250 : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [zmodDef_48, zmodDef_48, zmodDef_48]; rfl
  have witt_subspace_eq_zero_lem_174 : val 0 = 1 := by rw [zmodDef_48]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← matrix_linear_le_lem_250, neg_add_cancel, witt_subspace_eq_zero_lem_174]
  have h_mem_hyp_760 : ∀ x, val x - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := by
    intro x; rw [zmodDef_48]; exact (artin_galois_iff_of_lin_indep_lem_2 α hα c hmul j hj _).1 (Additive.toMul x).2
  have artin_galois_eq_lem_782 : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using artin_galois_prop_of_lin_indep_lem α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (artin_galois_iff_of_lin_indep_lem_2 α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [zmodDef_48]; exact IsUnit.unit_spec hu
  choose T hT using fun x => artin_galois_eq_lem_782 (arithmeticAction K M (v.adicCompletion K) σ (val x)) (by
    rw [show arithmeticAction K M (v.adicCompletion K) σ (val x) - 1 = arithmeticAction K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact artin_galois_mem_lem_742 α σ j _ (h_mem_hyp_760 x))
  let S : AddMonoid.End (Additive (submoduleMatrixDef_18 K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, witt_subspace_eq_zero_lem_174, map_one])
      map_add' := fun x y => hinj (by rw [hT, matrix_linear_le_lem_250, matrix_linear_le_lem_250, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = arithmeticAction K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = arithmeticAction K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, core_arithmetic_eq_lem_248]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', core_arithmetic_eq_lem_24950, ← ih, ← hS]
      rfl
  have h_eq_hyp_1912 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, arithmeticAction K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact witt_subspace_eq_zero_lem_174
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← matrix_linear_le_lem_250]
      rfl
  have hN : ∀ x, val (CoreArithmeticNs1882.sumDef_608 S (orderOf σ) x) = norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (val x) := by
    intro x
    rw [prod_mem_lem_306 σ hσ, ← h_eq_hyp_1912]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = arithmeticAction K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨absDef_552, h_fin_place_prod_eq_hyp_2⟩ : ∃ absDef_552 : ℕ → AddSubgroup (Additive (submoduleMatrixDef_18 K M v α j)),
      ∀ r x, x ∈ absDef_552 r ↔ val x - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r) := ha
          have hb' : val b - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r) := hb
          show val (a + b) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [matrix_linear_le_lem_250]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (h_mem_hyp_760 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r)
          rw [witt_subspace_eq_zero_lem_174, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r) := ha
          show val (-a) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (h_mem_hyp_760 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have deriv_coeff_nat_deg_le_lem_6 : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, core_arithmetic_eq_lem_248]
    rfl
  have hanti : ∀ r, absDef_552 (r + 1) ≤ absDef_552 r := by
    intro r x hx
    rw [h_fin_place_prod_eq_hyp_2] at hx ⊢
    exact artin_galois_le_lem_1070 α (by push_cast; omega) hx
  have htop : absDef_552 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [h_fin_place_prod_eq_hyp_2]; simpa using h_mem_hyp_760 x
  have h_step_hyp_59584 : ∀ r x, x ∈ absDef_552 r → S x ∈ absDef_552 r := by
    intro r x hx
    rw [h_fin_place_prod_eq_hyp_2] at hx ⊢
    rw [hS1]; exact artin_galois_mem_lem_742 α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ absDef_552 r) → x = 0 := by
    intro x hx
    apply hinj
    rw [witt_subspace_eq_zero_lem_174]
    refine sub_eq_zero.1 (artin_galois_eq_zero_of_lin_indep_lem α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (h_fin_place_prod_eq_hyp_2 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact artin_galois_le_lem_1070 α hk this
    · have := (h_fin_place_prod_eq_hyp_2 (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (submoduleMatrixDef_18 K M v α j), (∀ r, y r ∈ absDef_552 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ absDef_552 r := by
    intro y hy
    obtain ⟨s, hs⟩ := artin_galois_mem_of_lin_indep_lem_2 α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, matrix_linear_le_lem_250]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((h_fin_place_prod_eq_hyp_2 r _).1 (hy r)) (h_mem_hyp_760 _))
    have hs0 : s - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, witt_subspace_eq_zero_lem_174] using this
    obtain ⟨matrixLinearDef_1608, hsx⟩ := artin_galois_eq_lem_782 s hs0
    refine ⟨matrixLinearDef_1608, fun r => ?_⟩
    rw [h_fin_place_prod_eq_hyp_2, sub_eq_add_neg matrixLinearDef_1608, matrix_linear_le_lem_250, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (h_mem_hyp_760 _)
  have h_step_hyp_57596 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have matrixLinearDef_936 : ∀ r x, x ∈ absDef_552 r → S x - x ∈ absDef_552 (r + 1) →
      ∃ y ∈ absDef_552 r, x - CoreArithmeticNs1882.sumDef_608 S (orderOf σ) y ∈ absDef_552 (r + 1) := by
    intro r x hx h_step_hyp_32424
    rw [h_fin_place_prod_eq_hyp_2] at hx h_step_hyp_32424
    rw [hcast] at h_step_hyp_32424
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : arithmeticAction K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), matrix_linear_le_lem_250, hS] at h_step_hyp_32424
      have h1 : arithmeticAction K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (arithmeticAction K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(arithmeticAction K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ h_step_hyp_32424 (h_mem_hyp_760 x)
    obtain ⟨b, hb, hab⟩ := artin_galois_mem_of_lin_indep_sum_lem α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := artin_galois_le_lem_1070 α (by omega) hb
    obtain ⟨y, hy⟩ := artin_galois_eq_lem_782 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_fin_place_prod_eq_hyp_2, hy]; simpa using hb
    · rw [h_fin_place_prod_eq_hyp_2, hcast, sub_eq_add_neg x, matrix_linear_le_lem_250]
      have hq' := hneg (CoreArithmeticNs1882.sumDef_608 S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := sum_mem_lem_2154 α c hmul (j + r) hi b hb
      have h1 : val x * val (-CoreArithmeticNs1882.sumDef_608 S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ b) -
            (norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ b))) *
            val (-CoreArithmeticNs1882.sumDef_608 S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (h_mem_hyp_760 _)
  have g1 : ∀ r x, x ∈ absDef_552 r → CoreArithmeticNs1882.sumDef_608 S (orderOf σ) x ∈ absDef_552 (r + 1) →
      ∃ y ∈ absDef_552 r, x - (y - S y) ∈ absDef_552 (r + 1) := by
    intro r x hx h_abs_le_hyp_118
    rw [h_fin_place_prod_eq_hyp_2] at hx h_abs_le_hyp_118
    rw [hcast, hN] at h_abs_le_hyp_118
    have hi : (c : ℤ) < j + r := by omega
    have hc := sum_mem_lem_2154 α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have matrix_linear_mem_lem_1702 : ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ (val x - 1) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ (val x - 1) = (norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (val x) - 1) -
          (norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem h_abs_le_hyp_118 hc
    obtain ⟨b, hb, hab⟩ := artin_galois_exists_of_lin_indep_sum_lem α hα σ hσ (j + r) (val x - 1) hx matrix_linear_mem_lem_1702
    have hbj : b ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := artin_galois_le_lem_1070 α (by omega) hb
    obtain ⟨y, hy⟩ := artin_galois_eq_lem_782 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_fin_place_prod_eq_hyp_2, hy]; simpa using hb
    · rw [h_fin_place_prod_eq_hyp_2, hcast, show x - (y - S y) = x + S y + -y by abel, matrix_linear_le_lem_250, matrix_linear_le_lem_250, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have h_step_hyp_22900 : arithmeticAction K M (v.adicCompletion K) σ b ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r) := artin_galois_mem_lem_742 α σ _ _ hb
      have mvpoly_poly_tot_deg_le_lem_206 : (val x - 1) * arithmeticAction K M (v.adicCompletion K) σ b ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (j + r + 1) :=
        artin_galois_le_lem_1070 α (by omega) (hmul _ _ _ _ hx h_step_hyp_22900)
      have h1 : val x * arithmeticAction K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - arithmeticAction K M (v.adicCompletion K) σ b)) + (val x - 1) * arithmeticAction K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab mvpoly_poly_tot_deg_le_lem_206) (h_mem_hyp_760 _)
  have hH := witt_subspace_prop_of_sum_lem_2 S (orderOf σ) deriv_coeff_nat_deg_le_lem_6 absDef_552 hanti htop h_step_hyp_59584 hsep hcomp matrixLinearDef_936 g1
  have deriv_eq_lem_426 : ∀ x, S x = x → ∃ y, CoreArithmeticNs1882.sumDef_608 S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [h_step_hyp_57596, hx, sub_self]
    have hsub : Subsingleton (CoreArithmeticNs1882.CardStruct S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (CoreArithmeticNs1882.sumDef_608 S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have artin_galois_eq_lem_6348 : ∀ x, CoreArithmeticNs1882.sumDef_608 S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (CoreArithmeticNs1882.sumDef_608 S (orderOf σ)).ker := by
      show CoreArithmeticNs1882.sumDef_608 S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (CoreArithmeticNs1882.CoreArithmeticStruct458 S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (CoreArithmeticNs1882.sumDef_608 S (orderOf σ)).ker) :
        (CoreArithmeticNs1882.sumDef_608 S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (CoreArithmeticNs1882.sumDef_608 S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← h_step_hyp_57596]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu h_step_hyp_16176 => ?_⟩
  · obtain ⟨x, hx⟩ := artin_galois_eq_lem_782 u hu
    obtain ⟨y, hy⟩ := deriv_eq_lem_426 x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : submoduleMatrixDef_18 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← zmodDef_48]; exact h_mem_hyp_760 y, ?_⟩
    rw [← zmodDef_48, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := artin_galois_eq_lem_782 u hu
    obtain ⟨y, hy⟩ := artin_galois_eq_lem_6348 x (hinj (by rw [hN, hx, witt_subspace_eq_zero_lem_174]; exact h_step_hyp_16176))
    refine ⟨((Additive.toMul y : submoduleMatrixDef_18 K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← zmodDef_48]; exact h_mem_hyp_760 y, ?_⟩
    rw [← zmodDef_48, ← hx, ← hS, ← matrix_linear_le_lem_250, ← hy, sub_add_cancel]


end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
