module
public import Proofs.WittSubspace.WittSubspaceNs66AtPrimeWittSubspaceAt

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.V.EffectiveForm
    Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_mem_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  rw [supp_iff_lem_50]
  intro a ha
  rw [show (1 : CoreArithmeticNs16 K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, deg_ne_lem, map_zero]

private theorem witt_subspace_mem_lem_394 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans h

private theorem supp_coeff_le_lem_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 (val_iff_lem_160 p v) := by
  classical
  rw [supp_iff_lem_50]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem sum_prod_mem_lem_72 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → CoreArithmeticNs16 K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ IsSubmoduleAbsLePred p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ IsSubmoduleAbsLePred p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_of_prime_lem_20 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem witt_subspace_mem_of_prime_lem_22 {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ}
    {K : Type} [CommRing K] (φ : ConvexMeasureNs106 dep → CoreArithmeticNs16 K h_step_hyp_6540) (hφ : ∀ w, φ w ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 (val_iff_lem_160 p w))
    {γ : ℝ} {R : CoreArithmeticNs16 K dep} (hR : R ∈ IsSubmoduleAbsLePred p dep K 1 γ) : bind₁ φ R ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 (sum_prod_mem_lem_72 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (supp_iff_lem_50.1 hR a ha)
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem matrix_linear_eq_lem_2896 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : ArtinGaloisNs1088 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem witt_subspace_eq_of_prime_lem_88 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sum_le_of_mvpoly_poly_lem {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def artinGaloisDef_50 {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : ConvexMeasureNs106 fun _ : ι => n := ⟨(i, j), h⟩

section WittSubspaceNs190
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem witt_subspace_mem_lem_444 {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (artinGaloisDef_50 i 0 hn) : CoreArithmeticNs16 K fun _ : ι => n) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : val_iff_lem_160 p (artinGaloisDef_50 i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [val_iff_lem_160, artinGaloisDef_50]
  rw [← e]
  exact supp_coeff_le_lem_12 _

omit [Fact p.Prime] in
private theorem coeff_eq_lem_658 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (artinGaloisDef_50 i 0 hn)) = (z i).coeff 0 := by
  rw [ideal_eq_lem_354]
  rfl

private def IsWittSubspaceLtPred {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    CoreArithmeticNs16 K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (artinGaloisDef_50 l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem witt_coeff_eq_of_mvpoly_poly_lem_2 {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : ArtinGaloisNs1088 p κ S) :
    ev K _ z (IsWittSubspaceLtPred hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [IsWittSubspaceLtPred, map_sum, map_mul, map_prod, map_pow, matrix_linear_eq_lem_2896, coeff_eq_lem_658]

private theorem witt_subspace_mem_of_mvpoly_poly_lem_88 {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    IsWittSubspaceLtPred hn G ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 d := by
  have h1 : IsWittSubspaceLtPred hn G ∈
      IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 (sum_prod_mem_lem_72 Finset.univ
      (fun l => X (artinGaloisDef_50 l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => witt_subspace_mem_lem_444 hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_of_mvpoly_poly_lem hG hα) (by positivity)
  refine witt_subspace_mem_lem_394 (abs_mem_lem_232 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, witt_subspace_eq_of_prime_lem_88 hn, one_mul]

private def mvpolyPolyMvpolyDef_24 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    CoreArithmeticNs16 K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (artinGaloisDef_50 (.inr (some l)) 0 hn) ^ α l) *
    X (artinGaloisDef_50 (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem witt_subspace_prop_of_mvpoly_poly_lem_112 {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : ArtinGaloisNs1088 p (ζ ⊕ Option Φ) S) :
    ev K _ z (mvpolyPolyMvpolyDef_24 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [mvpolyPolyMvpolyDef_24, map_sum, map_mul, map_prod, map_pow, matrix_linear_eq_lem_2896, coeff_eq_lem_658]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_198 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    mvpolyPolyMvpolyDef_24 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : mvpolyPolyMvpolyDef_24 (ζ := ζ) hn d G ∈
      IsSubmoduleAbsLePred p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sum_le_of_mvpoly_poly_lem hG hα
    have hP := sum_prod_mem_lem_72 (p := p) Finset.univ
      (fun l => (X (artinGaloisDef_50 (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        CoreArithmeticNs16 K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => witt_subspace_mem_lem_444 (p := p) hn _
    have hX := abs_mem_lem_232 (witt_subspace_mem_lem_444 (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have h_eq_hyp_7576 := witt_subspace_mem_lem_190 hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 h_eq_hyp_7576 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine witt_subspace_mem_lem_394 (abs_mem_lem_232 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, witt_subspace_eq_of_prime_lem_88 hn, one_mul]

end WittSubspaceNs190

private theorem supp_coeff_mem_of_mvpoly_poly_lem_36 {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sum_le_of_mvpoly_poly_lem hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def wittSubspaceDef_722 {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : CoreArithmeticNs16 K fun _ : ζ => n) :
    CoreArithmeticNs16 K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : ConvexMeasureNs106 (fun _ : ζ => n) => X (artinGaloisDef_50 (.inl w.1.1) w.1.2 w.2)) R

private theorem witt_subspace_prop_lem_374 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : ArtinGaloisNs1088 p (ζ ⊕ Option Φ) S) (R : CoreArithmeticNs16 K fun _ : ζ => n) :
    ev K _ z (wittSubspaceDef_722 (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem witt_subspace_prop_of_prime_lem_22 {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : CoreArithmeticNs16 K fun _ : ζ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    wittSubspaceDef_722 (Φ := Φ) K R ∈ IsSubmoduleAbsLePred p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine witt_subspace_mem_of_prime_lem_22 _ (fun w => ?_) hR
  have e : val_iff_lem_160 p (artinGaloisDef_50 (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = val_iff_lem_160 p w := by
    simp only [val_iff_lem_160, artinGaloisDef_50]
  rw [← e]
  exact supp_coeff_le_lem_12 _

section h_step_hyp_40892
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ)

private def prodDef_26 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def wittSubspaceDef_250 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * prodDef_26 y μ.2

private def wittSubspaceDef_648 {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  wittSubspaceDef_250 y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def wittSubspaceDef_980 {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (wittSubspaceDef_250 y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem witt_subspace_eq_lem_3168 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (prodDef_26 y e) = prodDef_26 (fun l => φ (y l)) e := by
  simp only [prodDef_26, map_prod, map_mul, map_pow]

private theorem witt_subspace_eq_lem_2576 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (wittSubspaceDef_250 y μ) = wittSubspaceDef_250 (fun l => φ (y l)) μ := by
  simp only [wittSubspaceDef_250, map_mul, witt_subspace_eq_lem_3168]

private theorem witt_subspace_eq_lem_528 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (wittSubspaceDef_648 𝒞 b D y f) = wittSubspaceDef_648 𝒞 b D (fun l => φ (y l)) f := by
  simp only [wittSubspaceDef_648, map_mul, map_pow, witt_subspace_eq_lem_2576]

private theorem witt_subspace_eq_lem_1666 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (wittSubspaceDef_980 𝒞 inv y f i) = wittSubspaceDef_980 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [wittSubspaceDef_980, h, witt_subspace_eq_lem_2576]
  · simp [wittSubspaceDef_980]
  · simp [wittSubspaceDef_980]

private theorem prod_eq_lem_452 {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    prodDef_26 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem witt_subspace_eq_lem_3500 {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    wittSubspaceDef_648 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.wittSubspaceDef_800 b D v u f := by
  simp only [wittSubspaceDef_648, wittSubspaceDef_250, prod_eq_lem_452, Sum.elim_inl, WittSubspaceAtPrimeNs.wittSubspaceDef_800, WittSubspaceAtPrimeNs.wittSubspaceDef_534,
    prodDef_142]

private theorem witt_subspace_eq_lem_838 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    wittSubspaceDef_980 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.wittPrimeDef_16 inv v u f := by
  have hm : wittSubspaceDef_250 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      prodDef_142 v u :=
    funext fun μ => by simp only [wittSubspaceDef_250, prod_eq_lem_452, Sum.elim_inl, prodDef_142]
  funext i
  rcases i with i | o
  · simp only [wittSubspaceDef_980, WittSubspaceAtPrimeNs.wittPrimeDef_16, WittSubspaceAtPrimeNs.wittSubspaceDef_20, Sum.elim_inl, hm]
  · simp only [wittSubspaceDef_980, WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Sum.elim_inl]

end h_step_hyp_40892

private theorem witt_subspace_eq_of_mvpoly_poly_lem_422 {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : MatrixLinearNs402 I c) :
    MatrixLinearNs402 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeff_eq_of_witt_mvpoly_lem_14 {γ Φ : Type} {s : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : PolyDerivProdStruct 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (AlgClosureLoc6 p)} (hc : MatrixLinearNs402 I c) {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]
    {T : ArtinGaloisNs1088 p (Fin s) S} {Θ : WittVector p S} {v : ArtinGaloisNs1088 p Φ S} (h : ArtinGaloisNs1010 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (witt_subspace_eq_of_mvpoly_poly_lem_422 (WittVector.map (algebraMap (AlgClosureLoc6 p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem coeff_eq_of_witt_prime_lem_14 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_eq_of_witt_prime_lem_4 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem witt_subspace_eq_lem_2264 : IsWittSubspaceEqPred674 := by
  intro hComp h_mem_hyp_686 γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc h_step_hyp_45194
  classical
  obtain ⟨m, h_step_hyp_19224, hF, hA, SchemesCurvesNs116, h_eq_hyp_460, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : PolyDerivProdStruct 𝓜 I := hV.1
  have polynomial_rings_eq_lem_1442 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold WittInjStruct at h_step_hyp_45194
  choose Q hQ using fun i => h_step_hyp_45194 (h_step_hyp_19224 i) (SchemesCurvesNs116 i) (h_eq_hyp_460 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : MatrixLinearNs166 (AlgClosureLoc6 p) n Φ := ∑ j, IsWittSubspaceLtPred hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let IsAbsExistsPred146 : ψ × Φ → CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, mvpolyPolyMvpolyDef_24 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      wittSubspaceDef_722 (Φ := Φ) (AlgClosureLoc6 p) (R j f.1) ^ b
  have hPdeg : P ∈ IsSubmoduleAbsLePred p (fun _ : Φ => n) (AlgClosureLoc6 p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190
      (witt_subspace_mem_of_mvpoly_poly_lem_88 hn (Γ j) (2 * g) (hrep j).2.2.1) (abs_mem_lem_232 (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have h_deg_hyp_20 : ∀ f, IsAbsExistsPred146 f ∈
      IsSubmoduleAbsLePred p (fun _ : ζ ⊕ Option Φ => n) (AlgClosureLoc6 p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190
      (witt_subspace_prop_of_mvpoly_poly_lem_198 hn (2 * g) (Γ j) (hrep j).2.2.1)
      (abs_mem_lem_232 (witt_subspace_prop_of_prime_lem_22 (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have h_step_hyp_15226 : ∀ {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (v : ArtinGaloisNs1088 p Φ S), ev (AlgClosureLoc6 p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, witt_coeff_eq_of_mvpoly_poly_lem_2]
  have h_step_hyp_4930 : ∀ i, ev (AlgClosureLoc6 p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [h_step_hyp_15226, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow polynomial_rings_eq_lem_1442, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h_step_hyp_23506 : ∀ i, ev (AlgClosureLoc6 p) _ (vr i) P ≠ 0 := fun i => by
    rw [h_step_hyp_4930]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have matrix_linear_mem_lem_1702 : ∀ (Ω' : Type) [Field Ω'] [Algebra (AlgClosureLoc6 p) Ω'] (v' : ArtinGaloisNs1088 p Φ Ω') (i : Fin m)
      (χ : h_step_hyp_19224 i →ₐ[AlgClosureLoc6 p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : h_step_hyp_19224 i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have h_ne_hyp_196 : InjStruct 𝓜 p n c P := by
    intro Ω' _ _ T' witt_fld v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' witt_fld v' hW hinj
    have hz : ev (AlgClosureLoc6 p) (fun _ : Φ => n) (ArtinGaloisNs1088.map (χ : h_step_hyp_19224 i →+* Ω') (vr i)) = ev (AlgClosureLoc6 p) _ v' :=
      combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => matrix_linear_mem_lem_1702 Ω' v' i χ hχ l
    rw [← hz, ← witt_eq_lem_238]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : h_step_hyp_19224 i →+* Ω'))).2 (h_step_hyp_23506 i)
  let U := threeSiteGhzOrWittVar p (fun _ : Φ ⊕ η ⊕ η => n) (AlgClosureLoc6 p)
  let Diff : ψ × Φ → MatrixLinearNs166 (AlgClosureLoc6 p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (AlgClosureLoc6 p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (wittSubspaceDef_648 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (AlgClosureLoc6 p) _ (wittSubspaceDef_980 𝒞 𝓜.inv U f) (IsAbsExistsPred146 f)
  have h_step_hyp_49848 : ∀ f {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (Φ ⊕ η ⊕ η) S),
      ev (AlgClosureLoc6 p) _ x (Diff f) = ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) P -
        (wittSubspaceDef_648 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (AlgClosureLoc6 p) _ (wittSubspaceDef_980 𝒞 𝓜.inv x f) (IsAbsExistsPred146 f) := by
    intro f S _ _ x
    set φ := ev (AlgClosureLoc6 p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : MatrixLinearNs166 (AlgClosureLoc6 p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => witt_eq_lem_228 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := AlgClosureLoc6 p) x l
    have h1 : φ (ev (AlgClosureLoc6 p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (AlgClosureLoc6 p) _ (fun l => x (.inl l)) P := by
      rw [witt_eq_lem_238]
      exact DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => hU (.inl l)) P
    have h2 : φ ((wittSubspaceDef_648 𝒞 b (2 * g) U f).coeff 0) = (wittSubspaceDef_648 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : MatrixLinearNs166 (AlgClosureLoc6 p) n (Φ ⊕ η ⊕ η) →+* S)
        (wittSubspaceDef_648 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, witt_subspace_eq_lem_528]
      refine coeff_eq_of_witt_prime_lem_4 hn ?_
      rw [witt_subspace_eq_lem_528 𝒞 (WittVector.truncate n), witt_subspace_eq_lem_528 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (AlgClosureLoc6 p) _ (wittSubspaceDef_980 𝒞 𝓜.inv U f) (IsAbsExistsPred146 f)) =
        ev (AlgClosureLoc6 p) _ (wittSubspaceDef_980 𝒞 𝓜.inv x f) (IsAbsExistsPred146 f) := by
      rw [witt_eq_lem_238]
      refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) (IsAbsExistsPred146 f)
      change WittVector.truncate n (WittVector.map _ (wittSubspaceDef_980 𝒞 𝓜.inv U f i)) = _
      rw [witt_subspace_eq_lem_1666, witt_subspace_eq_lem_1666 𝒞 (WittVector.truncate n),
        witt_subspace_eq_lem_1666 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, h_ne_hyp_196, fun f => ⟨IsAbsExistsPred146 f, h_deg_hyp_20 f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (AlgClosureLoc6 p) Ω'] T' witt_fld (v' : ArtinGaloisNs1088 p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), ArtinGaloisNs1010 𝓜 p c T' witt_fld v' →
      Function.Injective (ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T') → ev (AlgClosureLoc6 p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' witt_fld v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' witt_fld v' hW' hinj
    let _ : Algebra (h_step_hyp_19224 i) Ω' := (χ : h_step_hyp_19224 i →+* Ω').toAlgebra
    have : IsScalarTower (AlgClosureLoc6 p) (h_step_hyp_19224 i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (AlgClosureLoc6 p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (AlgClosureLoc6 p) _ (Sum.elim (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_
      rcases l with l | l
      · exact (matrix_linear_mem_lem_1702 Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, h_step_hyp_49848, sub_eq_zero, witt_subspace_eq_lem_3500, witt_subspace_eq_lem_838]
    simp only [Sum.elim_inl]
    have h_step_hyp_56288 : ∀ l, (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 i) Ω') (vr i) l).coeff 0 =
        algebraMap (h_step_hyp_19224 i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 i) Ω') (vr i) f.2).coeff 0 *
        (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [h_step_hyp_56288, h_step_hyp_56288, ← map_mul, coeff_eq_of_witt_mvpoly_lem_14 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (h_step_hyp_19224 i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [h_step_hyp_56288]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [h_step_hyp_15226, WittSubspaceAtPrimeNs.wittSubspaceDef_800, coeff_eq_of_witt_prime_lem_14]
    simp only [IsAbsExistsPred146, map_sum, map_mul, map_pow, witt_subspace_prop_of_mvpoly_poly_lem_112, witt_subspace_prop_lem_374, Finset.mul_sum,
      WittSubspaceAtPrimeNs.wittPrimeDef_16, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      supp_coeff_mem_of_mvpoly_poly_lem_36 (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map (algebraMap (h_step_hyp_19224 j) Ω') (vr j)) (Q j) =
          algebraMap (h_step_hyp_19224 j) Ω' (ev (AlgClosureLoc6 p) _ (vr j) (Q j)) :=
        (witt_eq_lem_238 (IsScalarTower.toAlgHom (AlgClosureLoc6 p) (h_step_hyp_19224 j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', mvpolyPolyDef_66]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow polynomial_rings_eq_lem_1442, zero_mul, zero_mul]
  have hz := h_mem_hyp_686 γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [h_step_hyp_49848, sub_eq_zero, witt_subspace_eq_lem_3500, witt_subspace_eq_lem_838] at hz
  simp only [Sum.elim_inl] at hz
  rw [mvpolyPolyDef_66]
  exact hz

end Arithmetic2.V.WittSubspaceNs66
