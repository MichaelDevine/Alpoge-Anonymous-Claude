module
public import Proofs.ArtinGalois.CurvesLogStruct42

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Finset

namespace MatrixLinearNs1678
variable {F : Type} [Field F]

lemma artin_galois_prop_lem_2054 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ} {H H' : ℝ} (hf : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

lemma polynomial_rings_prop_lem_1226 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {P : F[X][X]} {y : K} {g : ℕ} {H H' : ℝ} (hS : Sized2 𝓑 P y g H)
    (hH : H ≤ H') : Sized2 𝓑 P y g H' where
  polynomial_rings_mem_of_has_deriv_deriv_lem := hS.polynomial_rings_mem_of_has_deriv_deriv_lem
  model := hS.model
  degree := hS.degree
  height_le := hS.height_le.trans hH
  smooth := hS.smooth
  integral := hS.integral
  integral_inv := hS.integral_inv
  card_le := hS.card_le
  card_le_lem_162 := hS.card_le_lem_162
  basis := fun l => ⟨artin_galois_prop_lem_2054 (hS.basis l).1 le_rfl hH, artin_galois_prop_lem_2054 (hS.basis l).2 le_rfl hH⟩
  table := fun l l' a j => (hS.table l l' a j).trans hH

lemma log_height_abs_ne_zero_lem (w : AbsoluteValue F ℝ) (N : ℕ) : 1 ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

lemma artin_galois_mem_lem_24 {L : Type} [Field L] (z : CoreArithmeticNs62 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have hab : a * b ∈ z.A := z.A.mul_mem ha hb
  simp only [CoreArithmeticNs62.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_mul]; rfl

lemma polynomial_rings_mem_lem_6 {L : Type} [Field L] (z : CoreArithmeticNs62 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a b : L}
    (ha : a ∈ z.A) (hb : b ∈ z.A) (polynomial_rings_eq_lem_496 : z.val b ≠ 0) : z.val (a / b) = z.val a / z.val b := by
  have matrix_linear_eq_lem_7622 : b⁻¹ ∈ z.A := hinv b hb polynomial_rings_eq_lem_496
  have hb1 : z.val b * z.val b⁻¹ = 1 := by
    have coeff_ne_zero_of_val_lem : b ≠ 0 := by
      rintro rfl; apply polynomial_rings_eq_lem_496; simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    rw [← artin_galois_mem_lem_24 z hb matrix_linear_eq_lem_7622, mul_inv_cancel₀ coeff_ne_zero_of_val_lem]
    simp only [CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]
    exact map_one z.φ
  rw [div_eq_mul_inv, artin_galois_mem_lem_24 z ha matrix_linear_eq_lem_7622, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hb1]

lemma sum_prod_eq_lem_162 {M A : Type} [Fintype M] [DecidableEq M] [Fintype A] (μ : M → ℝ)
    (j : A → M) (e : A → ℕ) (m : ℕ) (i₀ : M) :
    ∏ i, μ i ^ ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (∏ b, μ (j b) ^ e b) * μ i₀ ^ m := by
  have key : ∀ i, ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (((∑ b, if i = j b then e b else 0) + (if i = i₀ then m else 0) : ℕ) : ℤ) := by
    intro i; simp [Pi.single_apply, Finset.sum_apply]
  simp_rw [key, zpow_natCast, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [pow_ite]

lemma sum_prod_mem_lem_2 {M : Type} [Fintype M] [DecidableEq M] (μ : M → ℝ) (i : M) :
    ∏ x, μ x ^ ((Pi.single i 1 : M → ℤ) x) = μ i := by
  rw [Fintype.prod_eq_single i fun x hx => by simp [hx]]
  simp

lemma artin_galois_eq_lem_8564 (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w) {d N : ℕ} (hd : d ∣ N)
    (hN : w (N : F) = 1) : w (d : F) = 1 := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : w (d : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (r : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h3 : w (d : F) * w (r : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, hN]
  nlinarith [w.nonneg (d : F), w.nonneg (r : F)]

lemma mvpoly_poly_coeff_le_lem_114 {ν a b : ℝ} (hν : 1 ≤ ν) (hab : a ≤ b) : ν ^ a ≤ ν ^ b :=
  Real.rpow_le_rpow_of_exponent_le hν hab

lemma mvpoly_poly_le_lem_276 {A : Type} (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {IsDiffOnDiffNormMemPred : MvPolynomial A F} {d : ℕ} (hH : IsDiffOnDiffNormMemPred.IsHomogeneous d) (hc : ∀ β, w (IsDiffOnDiffNormMemPred.coeff β) ≤ 1)
    {v : A → F} {μ : ℝ} (hμ : 0 ≤ μ) (core_arithmetic_eq_lem_15176 : ∀ a, w (v a) ≤ μ) : w (MvPolynomial.aeval v IsDiffOnDiffNormMemPred) ≤ μ ^ d := by
  have he : MvPolynomial.aeval v IsDiffOnDiffNormMemPred = MvPolynomial.eval v IsDiffOnDiffNormMemPred := rfl
  rw [he, MvPolynomial.eval_eq]
  rcases IsDiffOnDiffNormMemPred.support.eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
  · rw [h0, Finset.sum_empty, map_zero]; positivity
  refine (hna.apply_sum_le_sup coeff_ne_zero_of_val_lem).trans (Finset.sup'_le _ _ fun β hβ => ?_)
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [map_mul, map_prod]
  calc w (IsDiffOnDiffNormMemPred.coeff β) * ∏ i ∈ β.support, w (v i ^ β i)
      ≤ 1 * ∏ i ∈ β.support, μ ^ β i := by
        refine mul_le_mul (hc β) ?_ (Finset.prod_nonneg fun i _ => w.nonneg _) zero_le_one
        gcongr with i hi
        rw [map_pow]; exact pow_le_pow_left₀ (w.nonneg _) (core_arithmetic_eq_lem_15176 i) _
    _ = μ ^ d := by rw [one_mul, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]

lemma card_supp_le_of_mvpoly_poly_lem_46 {R A J : Type} [CommRing R] [Fintype J] [DecidableEq J] (u : J → A → R)
    (H : MvPolynomial A R) {d : ℕ} (hH : H.IsHomogeneous d) :
    (mvpolyPolyDerivDef_50 u H).support.card ≤ (d + 1) ^ Fintype.card J := by
  classical
  have hh : (mvpolyPolyDerivDef_50 u H).IsHomogeneous (1 * d) :=
    hH.aeval _ fun a =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rw [one_mul] at hh
  have hle : ∀ β ∈ (mvpolyPolyDerivDef_50 u H).support, ∀ j, β j ≤ d := by
    intro β hβ j
    have IsPolyCoeffNatDegLePred6 : ∑ i ∈ β.support, β i = d := by
      have := hh (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases hj : j ∈ β.support
    · rw [← IsPolyCoeffNatDegLePred6]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj]; exact Nat.zero_le _
  let f : (J →₀ ℕ) → J → Fin (d + 1) := fun β j => ⟨min (β j) d, by omega⟩
  have hinj : Set.InjOn f (mvpolyPolyDerivDef_50 u H).support := by
    intro β hβ β' hβ' he
    ext j
    have := congr_arg (fun g => (g j : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ j), min_eq_left (hle β' hβ' j)] at this
  calc (mvpolyPolyDerivDef_50 u H).support.card ≤ (Finset.univ : Finset (J → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card J := by simp
namespace ArtinGaloisNs2228
variable {F J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (ψ : J → ℝ)

def IsCoeffProdMvpolyLePred (p : MvPolynomial J F) : Prop := ∀ β : J →₀ ℕ, w (p.coeff β) ≤ ∏ j, ψ j ^ β j

variable {w ψ}

lemma coeff_le_lem_160 (hψ : ∀ j, 0 ≤ ψ j) : IsCoeffProdMvpolyLePred w ψ 0 := fun β => by
  have h0 : (0 : MvPolynomial J F).coeff β = 0 := by simp
  rw [h0, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma mvpoly_poly_coeff_eq_lem_42 (hψ : ∀ j, 0 ≤ ψ j) {c : F} (hc : w c ≤ 1) : IsCoeffProdMvpolyLePred w ψ (MvPolynomial.C c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · rw [map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma artin_galois_le_lem_500 (hna : IsNonarchimedean w) {p q : MvPolynomial J F} (hp : IsCoeffProdMvpolyLePred w ψ p) (hq : IsCoeffProdMvpolyLePred w ψ q) :
    IsCoeffProdMvpolyLePred w ψ (p + q) := fun β => by
  have hs : (p + q).coeff β = p.coeff β + q.coeff β := by simp
  rw [hs]
  exact (hna _ _).trans (max_le (hp β) (hq β))

lemma norm_le_lem_362 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p q : MvPolynomial J F} (hp : IsCoeffProdMvpolyLePred w ψ p)
    (hq : IsCoeffProdMvpolyLePred w ψ q) : IsCoeffProdMvpolyLePred w ψ (p * q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  have coeff_ne_zero_of_val_lem : (Finset.HasAntidiagonal.antidiagonal β).Nonempty := ⟨(0, β), by simp⟩
  refine (hna.apply_sum_le_sup coeff_ne_zero_of_val_lem).trans (Finset.sup'_le _ _ fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc w (p.coeff x.1) * w (q.coeff x.2) ≤ (∏ j, ψ j ^ x.1 j) * ∏ j, ψ j ^ x.2 j :=
        mul_le_mul (hp _) (hq _) (w.nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _)
    _ = ∏ j, ψ j ^ β j := by
        rw [← Finset.prod_mul_distrib, ← hx]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

lemma sum_le_lem_1372 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, IsCoeffProdMvpolyLePred w ψ (f i)) : IsCoeffProdMvpolyLePred w ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact coeff_le_lem_160 hψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact artin_galois_le_lem_500 hna (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma abs_le_lem_1984 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p : MvPolynomial J F} (hp : IsCoeffProdMvpolyLePred w ψ p)
    (n : ℕ) : IsCoeffProdMvpolyLePred w ψ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact mvpoly_poly_coeff_eq_lem_42 hψ (by simp)
  | succ n ih => rw [pow_succ]; exact norm_le_lem_362 hna hψ ih hp

lemma prod_mem_of_submodule_lem (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, IsCoeffProdMvpolyLePred w ψ (f i)) : IsCoeffProdMvpolyLePred w ψ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1]; exact mvpoly_poly_coeff_eq_lem_42 hψ (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_le_lem_362 hna hψ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mvpoly_poly_prop_lem_194 [DecidableEq J] (hψ : ∀ j, 0 ≤ ψ j) {c : F} (j : J) (hc : w c ≤ ψ j) :
    IsCoeffProdMvpolyLePred w ψ (MvPolynomial.C c * MvPolynomial.X j) := fun β => by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simpa using hc
  · rw [mul_zero, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end ArtinGaloisNs2228

open ArtinGaloisNs2228 in
lemma coeff_prod_le_of_mvpoly_poly_lem_2 {F A J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    (H : MvPolynomial A F) (hc : ∀ β, w (H.coeff β) ≤ 1) (u : J → A → F) (ψ : J → ℝ) (hψ : ∀ j, 0 ≤ ψ j)
    (hu : ∀ j a, w (u j a) ≤ ψ j) : ∀ β : J →₀ ℕ, w ((mvpolyPolyDerivDef_50 u H).coeff β) ≤ ∏ j, ψ j ^ β j := by
  classical
  have hf : ∀ a, IsCoeffProdMvpolyLePred w ψ (∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j) := fun a =>
    sum_le_lem_1372 hna hψ _ _ fun j _ => mvpoly_poly_prop_lem_194 hψ j (hu j a)
  have key : IsCoeffProdMvpolyLePred w ψ (mvpolyPolyDerivDef_50 u H) := by
    unfold mvpolyPolyDerivDef_50
    rw [MvPolynomial.as_sum H, map_sum]
    refine sum_le_lem_1372 hna hψ _ _ fun β _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine norm_le_lem_362 hna hψ ?_ (prod_mem_of_submodule_lem hna hψ _ _ fun a _ => abs_le_lem_1984 hna hψ (hf a) _)
    rw [MvPolynomial.algebraMap_eq]
    exact mvpoly_poly_coeff_eq_lem_42 hψ (hc β)
  exact key


lemma matrix_linear_prop_of_mvpoly_poly_lem_514 {L A : Type} [Field L] (z : CoreArithmeticNs62 L F) {H : MvPolynomial A L} {d : ℕ}
    (hH : H.IsHomogeneous d) : (absZmodDef_42 z H).IsHomogeneous d := by
  classical
  unfold absZmodDef_42
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hH (MvPolynomial.mem_support_iff.1 hβ)

lemma artin_galois_eq_lem_1470 {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    (β.sum fun i k => k • (Pi.single i (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  funext i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · simp [Finsupp.notMem_support_iff.1 h]

lemma artin_galois_prop_of_mono_lem_2 (hPG : ProdStruct14) (h_step_hyp_58528 : IsProdIffPred2) (InfPlacePrimeCardStruct : SchemesCurvesNs258)
    (hPow : IsMvpolyPolyCardLePred34) (h_step_hyp_45194 : MatrixDetCardStruct6) (val_fld_656 : MvpolyPolyCardStruct24) (h_mem_hyp_3310 : MatrixLinearFlowNs) (G : ℕ → ℕ)
    (hG : Monotone G) {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
    (q : 𝓑.WittSubspaceNs16 → points_2 F K) (MatrixLinearNs1132 : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (sum_eq_lem_1310 : CoreArithmeticNs62 MatrixLinearNs1132.L F) (Γ : Finset K)
    (g k' D₀ D₁ : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → points_2 F K) (k D L : ℕ)
        (S : IsSubadditiveTensorNorm F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → ArtinGaloisStruct170 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ β : M →₀ ℕ,
            (mvpolyPolyDerivDef_50 (fun i a => value_2 (x i) (𝓑.s a)) (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_eq_hyp_3386 : G (g + k') ≤ D₀) (h_step_hyp_41040 : 1 ≤ D₀)
    (M' : Type) [Fintype M'] [DecidableEq M'] [Nonempty M'] (x' : M' → points_2 F K)
    (hM' : Fintype.card M' ≤ g) (hst : ∀ i, ∀ f ∈ (x' i).1, 𝓑.D f ∈ (x' i).1) (w : AbsoluteValue F ℝ)
    (μ : M' → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i) (hν : 1 ≤ ν) (hθ : 1 ≤ θ)
    (h_step_hyp_16452 : IsNonarchimedean w ∨ 2 ≤ θ) (h_coeff_hyp_60 : ∀ j : ℕ, j ≤ 4 * D₁ → w (j : F)⁻¹ ≤ θ)
    (h_mem_hyp_1066 : ∀ i, ∀ f ∈ Γ, f ∈ (x' i).1 ∧ w (value_2 (x' i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
      value_2 (x' i) (𝓑.D^[m] f) ≠ 0 ∧
        w (value_2 (x' i) (𝓑.D^[m + 1] f) / value_2 (x' i) (𝓑.D^[m] f)) ≤ μ i)
    (hdiff : ∀ i (c : F), (∃ l ≠ i, c = value_2 (x' l) 𝓑.t) ∨ (∃ j, c = value_2 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, c = (e : ℕ)) → value_2 (x' i) 𝓑.t ≠ c ∧ w (value_2 (x' i) 𝓑.t - c)⁻¹ ≤ μ i) :
    ∃ S : IsSubadditiveTensorNorm F M' (4 * D₁), (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) ∧
      ∀ H ∈ mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁, ∀ β : M' →₀ ℕ,
        (mvpolyPolyDerivDef_50 (fun i a => value_2 (x' i) (𝓑.s a)) H).coeff β ∈ S.V (β.sum fun i k => k • Pi.single i 1)
          ((D₁.factorial ^ 2 : ℕ) / (k' + 1)) (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) := by
  classical
  obtain ⟨S, hS⟩ := hPG F M' (4 * D₁) w μ ν θ hμ hν hθ h_step_hyp_16452 h_coeff_hyp_60
  have hT : ArtinGaloisStruct170 𝓑 q x' Γ S :=
    h_step_hyp_58528 InfPlacePrimeCardStruct F K 𝓑 q M' x' Γ (4 * D₁) S w μ ν θ hμ hν hθ hS hst h_mem_hyp_1066 hdiff
  refine ⟨S, hS, fun H hH β => ?_⟩
  obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨he, hD⟩ := Finset.mem_product.1 hp
  have matrix_linear_eq_zero_lem_1192 : e ≤ Fintype.card 𝓑.WittSubspaceNs16 := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  obtain ⟨hD0, hD1⟩ := Finset.mem_Icc.1 hD
  have h_lt_hyp_780 : 1 ≤ D := h_step_hyp_41040.trans hD0
  have h_step_hyp_46282 : (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e D)).IsHomogeneous (D ^ 2) :=
    matrix_linear_prop_of_mvpoly_poly_lem_514 sum_eq_lem_1310 ((h_mem_hyp_3310 F K 𝓑 Empty MatrixLinearNs1132).2 e D).1
  have hc := hΓ M' x' k' D (4 * D₁) S hM' hst (h_eq_hyp_3386.trans hD0) (by omega) hT e matrix_linear_eq_zero_lem_1192
  have hsupp : (mvpolyPolyDerivDef_50 (fun i a => value_2 (x' i) (𝓑.s a)) (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e D))).support.card ≤
      2 ^ ((D ^ 2 + 1) * Fintype.card M') := by
    calc _ ≤ (D ^ 2 + 1) ^ Fintype.card M' := card_supp_le_of_mvpoly_poly_lem_46 _ _ h_step_hyp_46282
      _ ≤ (2 ^ (D ^ 2 + 1)) ^ Fintype.card M' := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  have hmem := hPow h_step_hyp_45194 val_fld_656 F M' M' 𝓑.WittSubspaceNs16 (4 * D₁) S (fun i => Pi.single i 1)
    (fun i a => value_2 (x' i) (𝓑.s a)) (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e D)) ((D : ℝ) ^ 2 / (k' + 1)) (G (g + D))
    ((D ^ 2 + 1) * Fintype.card M') (D₁.factorial ^ 2 / D ^ 2) hsupp
    (fun β => by simpa only [artin_galois_eq_lem_1470] using hc β) β
  have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial h_lt_hyp_780 hD1) 2
  refine S.mono _ _ _ _ _ (le_of_eq ?_) ?_ hmem
  · have e1 : ((D₁.factorial ^ 2 / D ^ 2 : ℕ) : ℝ) * (D : ℝ) ^ 2 = ((D₁.factorial ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← e1]; ring
  · refine Nat.mul_le_mul (Nat.div_le_self _ _) (add_le_add (hG (by omega)) (Nat.mul_le_mul ?_ hM'))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hD1 2) 1

lemma artin_galois_eq_lem_5000 {M B : Type} [DecidableEq M] (β : M ⊕ B →₀ ℕ) (i : M) :
    (β.sum fun j k => k • (Sum.elim (fun i => (Pi.single i (1 : ℤ) : M → ℤ)) (fun _ => 0) j)) i =
      (β (Sum.inl i) : ℤ) := by
  classical
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · rintro (i' | b) _ coeff_ne_zero_of_val_lem
    · have : i ≠ i' := fun h => coeff_ne_zero_of_val_lem (by rw [h])
      simp [Pi.single_apply, this]
    · simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

lemma artin_galois_prop_of_mono_lem (hPG : ProdStruct14) (h_step_hyp_12044 : ArtinGaloisStruct142) (h_step_hyp_58528 : IsProdIffPred2)
    (InfPlacePrimeCardStruct : SchemesCurvesNs258) (hPow : IsMvpolyPolyCardLePred34) (h_step_hyp_45194 : MatrixDetCardStruct6) (val_fld_656 : MvpolyPolyCardStruct24) (h_mem_hyp_3310 : MatrixLinearFlowNs)
    (h_step_hyp_15350 : IsMatrixDetExistsPred34) (G : ℕ → ℕ) (hG : Monotone G) (h_step_hyp_41886 : MvpolyPolyCardStruct32 G)
    {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ)
    (q : 𝓑.WittSubspaceNs16 → points_2 F K) (MatrixLinearNs1132 : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (sum_eq_lem_1310 : CoreArithmeticNs62 MatrixLinearNs1132.L F) (Γ : Finset K)
    (g k k' D₀ D₁ g'' idealNormIdealDiscrDef_2 : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → points_2 F K) (k D L : ℕ)
        (S : IsSubadditiveTensorNorm F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → ArtinGaloisStruct170 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ β : M →₀ ℕ,
            (mvpolyPolyDerivDef_50 (fun i a => value_2 (x i) (𝓑.s a)) (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_eq_hyp_3386 : G (g + k') ≤ D₀) (h_step_hyp_41040 : 1 ≤ D₀) (hk' : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * ((k : ℝ) + 1))
    (h_step_hyp_24468 : SchemesCurvesNs554 ⊥ (D₁.factorial ^ 2) (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁))
    (hg1 : D₁.factorial ^ 2 + (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁).card + Fintype.card 𝓑.WittSubspaceNs16 ≤ g'')
    (hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'') (h_log_ne_zero_hyp : G g'' ≤ idealNormIdealDiscrDef_2)
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M)
    (hM : Fintype.card M ≤ g) (hMg : Fintype.card M + Fintype.card 𝓑.WittSubspaceNs16 ≤ g'')
    (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F) (hx : ∀ i, WittSubspaceSystemNs 𝓑 y H (x i)) (hz : ArtinGaloisStruct94 P z (Sum.elim q x))
    (hsx : ∀ i a, 𝓑.s a ∈ (x i).1) (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0) :
    ∃ (c : 𝓑.WittSubspaceNs16 → F) (m : 𝓑.WittSubspaceNs16 → ℕ) (e : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → ℕ),
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * m a) ∧
      ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
        (∀ ν : ℝ, 1 ≤ ν →
          (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_2 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
            value_2 (x i) (𝓑.D^[m] f) ≠ 0 ∧
              w (value_2 (x i) (𝓑.D^[m + 1] f) / value_2 (x i) (𝓑.D^[m] f)) ≤ μ i) →
          (∀ i (c : F), (∃ l ≠ i, c = value_2 (x l) 𝓑.t) ∨ (∃ j, c = value_2 (q j) 𝓑.t) ∨
            (∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, c = (e : ℕ)) →
              value_2 (x i) 𝓑.t ≠ c ∧ w (value_2 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
          ∀ a i, w (c a * z.val (combinatoricsGraphDef_376 P j a i) ^ m a) ≤
            max 1 (w ((2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 : ℕ) : F)) *
              max 1 (w ((2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 : ℕ) : F)⁻¹) *
              ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)))) ∧
        (IsNonarchimedean w →
          (∀ e' ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D β, D ≤ D₁ → w ((absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e' D)).coeff β) ≤ 1) →
          (∀ i a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ i) →
          ∀ a b, w (c a * z.val (matrixDef_28 P j a b) ^ m a) ≤ ∏ b', μ (j b') ^ e a b') := by
  classical
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvc, h_eq_hyp_9068⟩ := h_step_hyp_15350 InfPlacePrimeCardStruct F K 𝓑 y H q M P j x z hx hz diff_det_eq_of_matrix_lem_6
  have hn : 0 < D₁.factorial ^ 2 := by positivity
  choose c m e hc hm he hE using fun a =>
    h_step_hyp_41886 F 𝓑.WittSubspaceNs16 (D₁.factorial ^ 2) g'' (mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁) v a hn h_step_hyp_24468 hg1
  refine ⟨c, m, e, fun a => ⟨hc a, hm a, he a⟩, fun w μ hw hμ => ⟨fun ν hν h_mem_hyp_1066 hdiff a i => ?_,
    fun hna hint abelianHeightsDef_556 a b => ?_⟩⟩
  · obtain ⟨θ, h_le_hyp_10488, h_step_hyp_16452, h_coeff_hyp_60, h_eq_hyp_5564⟩ := h_step_hyp_12044 F w (4 * D₁) idealNormIdealDiscrDef_2 hw
    obtain ⟨S, hS, hSc⟩ := artin_galois_prop_of_mono_lem_2 hPG h_step_hyp_58528 InfPlacePrimeCardStruct hPow h_step_hyp_45194 val_fld_656 h_mem_hyp_3310 G hG 𝓑 q MatrixLinearNs1132 sum_eq_lem_1310 Γ g k' D₀ D₁ hΓ
      h_eq_hyp_3386 h_step_hyp_41040 M x hM (fun i => (hx i).1) w μ ν θ hμ hν h_le_hyp_10488 h_step_hyp_16452 h_coeff_hyp_60 h_mem_hyp_1066 hdiff
    have h_tendsto_hyp_12 : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) =
        1 / ((k' : ℝ) + 1) * ((D₁.factorial ^ 2 : ℕ) : ℝ) := by ring
    have h := hE a M M (4 * D₁) S (fun i => Pi.single i 1) (fun i a => value_2 (x i) (𝓑.s a)) j
      (1 / ((k' : ℝ) + 1)) (by positivity) (by omega) (fun b => (core_arithmetic_eq_lem_15176 b).symm)
      (fun IsDiffOnDiffNormMemPred h_eq_hyp_2402 β => S.mono _ _ _ _ _ (le_of_eq h_tendsto_hyp_12) hg2 (hSc IsDiffOnDiffNormMemPred h_eq_hyp_2402 β)) i
    rw [hS, sum_prod_eq_lem_162] at h
    have hν' : (2 : ℝ) ^ Fintype.card 𝓑.WittSubspaceNs16 * (1 / ((k' : ℝ) + 1)) * (m a : ℝ) =
        (m a : ℝ) / (k + 1) := by
      rw [hk']; field_simp
    rw [hν'] at h
    rw [(h_eq_hyp_9068 a i).2]
    have h_step_hyp_27092 : θ ^ G g'' ≤ max 1 (w ((2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 : ℕ) : F)) *
        max 1 (w ((2 ^ idealNormIdealDiscrDef_2 * (4 * D₁).factorial ^ idealNormIdealDiscrDef_2 : ℕ) : F)⁻¹) :=
      (pow_le_pow_right₀ h_le_hyp_10488 h_log_ne_zero_hyp).trans h_eq_hyp_5564
    have hX : 0 ≤ (∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)) := by
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b _ => pow_nonneg (hμ _).le _)
        (pow_nonneg (hμ i).le _)) (Real.rpow_nonneg (by linarith) _)
    refine h.trans ?_
    rw [mul_assoc (θ ^ G g'')]
    exact mul_le_mul_of_nonneg_right h_step_hyp_27092 hX
  · obtain ⟨S₀, h_eq_hyp_2056⟩ := hPG F M 0 w μ 1 1 hμ le_rfl le_rfl (Or.inl hna) (fun j hj => by
      rw [Nat.le_zero.1 hj]; simp)
    let wt : M ⊕ 𝓑.WittSubspaceNs16 → M → ℤ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)
    let u : M ⊕ 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → F := Sum.elim (fun i a => value_2 (x i) (𝓑.s a)) (fun b => Pi.single b 1)
    have h_step_hyp_1262 : ∀ i a, w (value_2 (x i) (𝓑.s a)) ≤ μ i := fun i a => by
      have h2 : z.val (suppCoeffDef P (.inr i) a) = value_2 (x i) (𝓑.s a) := (hz.mem (.inr i) _ (hsx i a)).2
      rw [← h2]; exact abelianHeightsDef_556 i a
    have h_mem_hyp_1500 : ∀ IsDiffOnDiffNormMemPred ∈ mvpolyPolyDef_1290 MatrixLinearNs1132 sum_eq_lem_1310 D₀ D₁, ∀ β, w (IsDiffOnDiffNormMemPred.coeff β) ≤ 1 := by
      intro IsDiffOnDiffNormMemPred h_eq_hyp_2402 β
      obtain ⟨⟨e', D⟩, hp, rfl⟩ := Finset.mem_image.1 h_eq_hyp_2402
      obtain ⟨matrix_linear_eq_zero_lem_1192, hD⟩ := Finset.mem_product.1 hp
      have hb : ArtinGaloisNs2228.IsCoeffProdMvpolyLePred w (fun _ : 𝓑.WittSubspaceNs16 => (1 : ℝ)) (absZmodDef_42 sum_eq_lem_1310 (mvpolyPolyDef_744 MatrixLinearNs1132 e' D)) := fun β => by
        simpa using hint e' (Nat.lt_succ_iff.1 (Finset.mem_range.1 matrix_linear_eq_zero_lem_1192)) D β (Finset.mem_Icc.1 hD).2
      simpa using ArtinGaloisNs2228.abs_le_lem_1984 hna (fun _ => zero_le_one) hb _ β
    have hψ : ∀ j : M ⊕ 𝓑.WittSubspaceNs16, 0 ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b)
      · exact (hμ i).le
      · exact zero_le_one
    have hu : ∀ j a, w (u j a) ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b) a'
      · exact h_step_hyp_1262 i a'
      · simp only [u, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp
    have h := hE a M (M ⊕ 𝓑.WittSubspaceNs16) 0 S₀ wt u (Sum.inl ∘ j) 0 le_rfl
      (by rw [Fintype.card_sum]; exact hMg) (fun b => by simp [u, core_arithmetic_eq_lem_15176 b])
      (fun IsDiffOnDiffNormMemPred h_eq_hyp_2402 β => by
        rw [h_eq_hyp_2056]
        have hb := coeff_prod_le_of_mvpoly_poly_lem_2 w hna IsDiffOnDiffNormMemPred (h_mem_hyp_1500 IsDiffOnDiffNormMemPred h_eq_hyp_2402) u _ hψ hu β
        rw [Fintype.prod_sum_type] at hb
        simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at hb
        simp only [one_pow, one_mul, Real.one_rpow, mul_one]
        refine hb.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        rw [artin_galois_eq_lem_5000, zpow_natCast])
      (Sum.inr b)
    rw [h_eq_hyp_2056] at h
    have hw : (∑ b', e a b' • wt ((Sum.inl ∘ j) b') + m a • wt (Sum.inr b)) =
        ∑ b', e a b' • Pi.single (j b') (1 : ℤ) + 0 • Pi.single (j b) (1 : ℤ) := by
      simp [wt]
    have combinatoricsGraphDef_132 : u (Sum.inr b) = Pi.single b 1 := rfl
    rw [hw, sum_prod_eq_lem_162, combinatoricsGraphDef_132] at h
    rw [(hvc a b).2]
    simpa using h

end MatrixLinearNs1678
end Corollaries.Curves
