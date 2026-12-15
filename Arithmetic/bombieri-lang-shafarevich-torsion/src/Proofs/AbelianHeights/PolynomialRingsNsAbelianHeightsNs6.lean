import Proofs.ArtinGalois.PolynomialRingsNsTransfer
import Proofs.ArtinGalois.PolynomialRingsNsPrimeDvd10

namespace PolynomialRingsNs
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure AbelianHeightsNs6 (f : ArtinGaloisNs82 ArtinGaloisStruct462 N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → ArtinGaloisStruct462
  step : ∀ n, x (n + 1) = f.matrix_linear_exists_lem_20 (x n)
  prop_fld_348 : ∀ m n, m ≠ n → ∀ c : ArtinGaloisStruct462, x m ≠ c • x n

namespace AbelianHeightsNs6
variable {f : ArtinGaloisNs82 ArtinGaloisStruct462 N} (o : AbelianHeightsNs6 f)

theorem coeff_abs_exists_lem_6 (m n : ℕ) : o.x (m + n) = (f.pow n).matrix_linear_exists_lem_20 (o.x m) := by
  rw [ArtinGaloisNs82.abs_eq_lem_822]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 : ∃ K : Subfield ArtinGaloisStruct462, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := artin_galois_mem_lem_324 (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem abelian_heights_le_lem_190 (K : Subfield ArtinGaloisStruct462) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => ideal_prime_eq_zero_lem K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => ideal_prime_eq_zero_lem K (o.x n i) := by
  choose F e1 e2 using fun i => convex_measure_prop_lem_20 K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := log_height_abs_le_of_mvpoly_poly_lem (k := ArtinGaloisStruct462) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.prop_fld_1726 y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => ideal_prime_eq_zero_lem K (o.x n i)) = o.x n := fun n => funext fun i => polynomial_rings_eq_lem_5984 (hx n i)
  refine log_height_eventually_of_abs_lem (fun n i => ideal_prime_eq_zero_lem K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.prop_fld_348 m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => ideal_prime_eq_zero_lem K (o.x (n + 1) i)) = fun i => eval (fun j => ideal_prime_eq_zero_lem K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (polynomial_rings_eq_lem_5984 (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem abelian_heights_exists_lem_166 (p : Fin (N + 1) → ArtinGaloisStruct462) : ∀ᶠ n in atTop, ∀ c : ArtinGaloisStruct462, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : ArtinGaloisStruct462), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.prop_fld_348 m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.prop_fld_348 n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end AbelianHeightsNs6
end PolynomialRingsNs
