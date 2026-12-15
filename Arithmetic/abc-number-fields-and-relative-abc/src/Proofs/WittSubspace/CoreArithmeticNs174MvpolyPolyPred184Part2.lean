import Proofs.WittSubspace.WittSubspaceNs48WeightsWittSubspacePred52

section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def IsMvpolyPolyPropPred184 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (WittSubspaceNs76 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p), MatrixLinearNs402 I c →
    ∃ Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ κ.PolynomialRingsNs232 𝓜 l D p n c Q R

end Arithmetic2.V.CoreArithmeticNs174

end

end

section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Height

theorem fin_place_log_supp_eq_lem {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem witt_subspace_eq_of_inf_place_fin_place_lem_10 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F)
    (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    infPlaceFinPlaceDef_2 (fun f => x f ^ m * y f ^ k) a b = m * infPlaceFinPlaceDef_2 x a b + k * infPlaceFinPlaceDef_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) =
      m * Real.log r + k * Real.log t :=
    fun r t hr matrix_linear_exists_lem_1318 => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ matrix_linear_exists_lem_1318), Real.log_pow,
                                                     Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
        (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (fin_place_log_supp_eq_lem z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F,
          Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
        (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [infPlaceFinPlaceDef_2]
  rw [e1, e2]
  ring

theorem fin_place_log_height_le_of_inf_place_lem_4 (sizes : InfPlaceFinPlaceLogHeightStruct) {F Φ : Type} [Field F] [NumberField F]
    [Fintype Φ]
    (v : Φ → F) (core_arithmetic_eq_lem_15176 : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have combinatorics_graph_ne_zero_lem_98 : ∀ r : ℝ, Real.log r ≤ Real.posLog r :=
      fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (combinatorics_graph_ne_zero_lem_98 _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (fin_place_log_supp_eq_lem v core_arithmetic_eq_lem_15176 b) hfin fun w => combinatorics_graph_ne_zero_lem_98 _

end Arithmetic2.V.CoreArithmeticNs174

end

end
