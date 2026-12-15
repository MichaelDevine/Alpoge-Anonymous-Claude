import Proofs.WittSubspace.WittSubspaceNs286MvpolyPolyEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (AlgClosureLoc6 p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : ConvexMeasureNs280 p 2 ι} (hx : x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω c) (hy : y ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω c) :
    aeval ![x, y] F ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (δ * c) :=
  witt_subspace_le_lem_190 ω c δ (witt_subspace_mem_of_mvpoly_poly_lem_140 hF hx hy)

theorem tot_deg_mem_of_mvpoly_poly_lem_16 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → ConvexMeasureNs280 p 2 ι)
    (hx : ∀ i, x i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω c) (F : MvPolynomial σ (AlgClosureLoc6 p)) :
    aeval x F ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (F.totalDegree * c) := by
  have h1 : (1 : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω 0 := by
    rw [supp_iff_lem_50]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [deg_ne_lem]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s convex_measure_prop_lem_1812 ih =>
      rw [Finset.prod_insert convex_measure_prop_lem_1812, Finset.sum_insert convex_measure_prop_lem_1812]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (artin_galois_mem_of_prime_lem_34 ?_ (mvpoly_poly_tot_deg_le_lem_206 d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_12 (g : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p 2 g ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := tot_deg_mem_of_mvpoly_poly_lem_16 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (threeSiteGhzOrWittVar p (fun _ : ι => 2) (AlgClosureLoc6 p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact mvpoly_poly_mem_of_prime_lem_2 _ p (le_of_eq (by simp only [val_iff_lem_160, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (AlgClosureLoc6 p)) g)
  refine artin_galois_mem_of_prime_lem_34 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : WittSubspaceNs76 r)

def ConvexMeasurePermNs (x : WittVector p (ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r))) : Prop :=
  x.coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (1 / p) ⊓ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (fun l => (mvpolyPolyIdealDef r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 ⊓ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (fun l => (mvpolyPolyIdealDef r l : ℝ)) 1

theorem mvpoly_poly_prop_lem_158 (l : CoreArithmeticNs2806 r) (hl : mvpolyPolyIdealDef r l = 1) : ConvexMeasurePermNs (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : CoreArithmeticNs2806 r → ℝ} {γ : ℝ} (v : ConvexMeasureNs106 fun _ : CoreArithmeticNs2806 r => 2), ω v.1.1 * val_iff_lem_160 p v ≤ γ →
      (X v : ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r)) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω γ := fun v h => by
    simpa using mvpoly_poly_mem_of_prime_lem_2 (p := p) v 1 (by simpa using h)
  rw [ConvexMeasurePermNs, mvpoly_poly_coeff_eq_lem_180, mvpoly_poly_coeff_eq_lem_40]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (ideal_submodule_eq_zero_lem_2 _ rfl) | exact le_of_eq (witt_subspace_ne_zero_lem_182 _ rfl)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_2 (hs : WittSubspaceNs846) (hp : p ≠ 2) {x y : WittVector p (ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r))} (hx : ConvexMeasurePermNs x)
    (hy : ConvexMeasurePermNs y) : ConvexMeasurePermNs (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : CoreArithmeticNs2806 r → ℝ, x.coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (1 / p) → y.coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (sumDef_32 p) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω 1 := fun ω h₁ h₂ => by
    have := witt_subspace_mem_of_mvpoly_poly_lem_32 (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [coeff_eq_of_witt_prime_lem_2 hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_336 (hs : WittSubspaceNs846) (hp : p ≠ 2) (g : MvPolynomial (CoreArithmeticNs2806 r) ℤ)
    (hg : g = f.computable_eq_lem_10 ∨ g = f.snd) : ConvexMeasurePermNs (symbol p 2 g) := by
  have ha := mvpoly_poly_prop_lem_158 (p := p) (Sum.inl 0 : CoreArithmeticNs2806 r) rfl
  have hb := mvpoly_poly_prop_lem_158 (p := p) (Sum.inl 1 : CoreArithmeticNs2806 r) rfl
  have hab : ConvexMeasurePermNs (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_2 hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [WittSubspaceNs76.computable_eq_lem_10]
    generalize f.matrixDef_10 = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [WittSubspaceNs76.snd]
    generalize f.matrixDef_10 = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem witt_subspace_mem_of_mvpoly_poly_lem_16 (hs : WittSubspaceNs846) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)} (hh : IsCoreArithmeticExistsPred338 B A) :
    mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := witt_subspace_prop_of_mvpoly_poly_lem_336 f hs hp _ (Or.inl rfl)
  have hy := witt_subspace_prop_of_mvpoly_poly_lem_336 f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : matrix_linear_eq_lem_8932 (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 2 :=
    sub_mem (artin_galois_mem_of_prime_lem_34 (by rw [hpp]; norm_num) (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx.1.1 p) hy.2.1))
      (artin_galois_mem_of_prime_lem_34 (by rw [hpp]; norm_num) (witt_subspace_mem_lem_190 (abs_mem_lem_232 hy.1.1 p) hx.2.1))
  rw [mvpoly_poly_finrank_eq_zero_lem]
  refine add_mem (artin_galois_mem_of_prime_lem_34 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_of_mvpoly_poly_lem_32 hB hx.1.1 hy.1.1) hW))
    (artin_galois_mem_of_prime_lem_34 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx.1.1 p) (abs_mem_lem_232 hy.1.1 p)) (witt_subspace_mem_of_mvpoly_poly_lem_32 hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem witt_subspace_mem_of_mvpoly_poly_lem_52 (hs : WittSubspaceNs846) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p)} (hh : IsCoreArithmeticExistsPred338 B A) :
    mvpolyPolySubmoduleDef_26 p 2 f.lead * mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (wittSubspaceDef_864 r) := by
  have hX : ∀ l : CoreArithmeticNs2806 r, (X l : MvPolynomial (CoreArithmeticNs2806 r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.computable_eq_lem_10.totalDegree ≤ 1 := by
    simp only [WittSubspaceNs76.computable_eq_lem_10]; generalize f.matrixDef_10 = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [WittSubspaceNs76.snd]; generalize f.matrixDef_10 = i
    fin_cases i <;> exact hX _
  have hunit : f.tensor_liouville_prop_lem_2.totalDegree ≤ 1 := by
    simp only [WittSubspaceNs76.tensor_liouville_prop_lem_2]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [WittSubspaceNs76.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [WittSubspaceNs76.coreArithmeticDef_646]; omega
      · have := hX (Sum.inr (f, 4)); simp only [WittSubspaceNs76.coreArithmeticDef_646]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.coreArithmeticDef_646 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [WittSubspaceNs76.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [WittSubspaceNs76.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [WittSubspaceNs76.e]
  have core_arithmetic_exists_lem_630 : 3 * f.e + 3 ≤ wittSubspaceDef_864 r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [wittSubspaceDef_864]; omega
  refine artin_galois_mem_of_prime_lem_34 ?_ (witt_subspace_mem_lem_190 (tot_deg_ne_zero_of_mvpoly_poly_lem_12 f.lead) (witt_subspace_mem_of_mvpoly_poly_lem_16 f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ wittSubspaceDef_864 r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ wittSubspaceDef_864 r)
  exact this

end Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278

namespace Arithmetic2.Flat.CoreArithmeticNs6

theorem abelian_heights_eq_lem_1792 : AbelianHeightsNs58 := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨WittSubspaceNs278.witt_subspace_mem_of_mvpoly_poly_lem_16 f hs hp hh, WittSubspaceNs278.witt_subspace_mem_of_mvpoly_poly_lem_52 f hs hp hh,
    WittSubspaceNs286.witt_subspace_mem_of_mvpoly_poly_lem_124 f hs hp he hh hg⟩

end Arithmetic2.Flat.CoreArithmeticNs6
