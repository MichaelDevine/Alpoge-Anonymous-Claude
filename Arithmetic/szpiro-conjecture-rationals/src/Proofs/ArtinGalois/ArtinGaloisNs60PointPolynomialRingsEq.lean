module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height Module AbcStatement MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold CoreArithmeticNs62.val
  simp [hy]

private lemma artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem z.A)]
  exact map_one z.φ

private lemma artin_galois_eq_lem_28 (z : CoreArithmeticNs62 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma artin_galois_mem_lem_22 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]
  rfl

private lemma artin_galois_mem_lem_24 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]
  rfl

private lemma mvpoly_poly_mem_lem_304 (z : CoreArithmeticNs62 K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, artin_galois_eq_lem_28 z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [artin_galois_mem_lem_24 z hp.1 (he i), hp.2]⟩

private lemma polynomial_rings_ne_zero_lem_4 (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := artin_galois_mem_lem_24 z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, tensor_liouville_eq_zero_lem_2] at h1
  exact one_ne_zero h1

end Point

private lemma matrix_linear_le_lem_1304 (P : Pair) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) : 0 ≤ tensorLiouvilleDef_6 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma artin_galois_prop_of_mvpoly_poly_lem_426 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (matrix_eq_zero_lem_168 : IsMvpolyPolyPropPred186 J h c v) : IsMvpolyPolyPropPred186 I h c v :=
  ⟨fun f hf => matrix_eq_zero_lem_168.1 f (hle hf), matrix_eq_zero_lem_168.2⟩

private lemma ideal_prop_of_mvpoly_poly_lem_6 {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : IsMvpolyPolyPropPred186 I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    IsMvpolyPolyPropPred186 (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma artin_galois_prop_of_mvpoly_poly_lem_84 {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : MvpolyPolyIdealStruct56 I h s) : MvpolyPolyIdealStruct56 J h s := by
  intro L _ _ c v hon
  exact hI L c v (artin_galois_prop_of_mvpoly_poly_lem_426 hle hon)

private lemma ideal_lt_of_mvpoly_poly_lem {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section IsMvpolyPolyPropPred160
variable {P : Pair} (𝒰 : Frames2 P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma artin_galois_prop_of_mvpoly_poly_lem_364 {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      IsMvpolyPolyPropPred186 I h c (fun i => z.val (𝒰.gen i)) →
        IsMvpolyPolyPropPred186 I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ IsMvpolyPolyPropPred186 I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I₁ h₁) (e₂ : 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I₂ h₂) : 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, h_le_hyp_12318, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, h_le_hyp_13762, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min h_le_hyp_12318 h_le_hyp_13762, ?_⟩
  intro F _ _ hF z c hG hc hon core_arithmetic_eq_lem_15176
  have hs := matrix_linear_le_lem_1304 P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * tensorLiouvilleDef_6 P z) ∧ 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨core_arithmetic_eq_lem_15176.1.trans (mul_le_mul_of_nonneg_right hle hs), core_arithmetic_eq_lem_15176.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma artin_galois_prop_of_mvpoly_poly_lem_210 {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ IsMvpolyPolyPropPred186 I h c (fun i => z.val (𝒰.gen i))) : 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma mvpoly_poly_ideal_lt_lem : 𝒰.MvpolyPolyIdealStruct78 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine artin_galois_prop_of_mvpoly_poly_lem_210 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr 
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma artin_galois_prop_of_mvpoly_poly_lem_36 (hopen : IsMvpolyPolyIdealExistsPred66 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.MvpolyPolyIdealStruct78 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)) :
    MvpolyPolyIdealStruct56 I h (s + 1) → 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have h_step_hyp_4422 : ∀ a, a ∉ I → 𝒰.IsMvpolyPolyPropPred160 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (ideal_lt_of_mvpoly_poly_lem ha) (artin_galois_prop_of_mvpoly_poly_lem_84 le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine artin_galois_prop_of_mvpoly_poly_lem_210 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have coeff_ne_zero_of_val_lem : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨coeff_ne_zero_of_val_lem, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine artin_galois_prop_of_mvpoly_poly_lem_364 𝒰 ∅ ?_ (h_step_hyp_4422 a ha) (h_step_hyp_4422 b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (ideal_prop_of_mvpoly_poly_lem_6 hon h0)
    · exact Or.inr (ideal_prop_of_mvpoly_poly_lem_6 hon h0)
  by_cases hdom : Dominates I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have core_arithmetic_eq_zero_lem_46 : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine artin_galois_prop_of_mvpoly_poly_lem_210 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have core_arithmetic_eq_lem_15176 := mvpoly_poly_mem_lem_304 z 𝒰.gen (fun i => hG _ (by simp)) f
      refine polynomial_rings_ne_zero_lem_4 z core_arithmetic_eq_lem_15176.1 (hG _ (by simp)) core_arithmetic_eq_zero_lem_46 ?_
      rw [core_arithmetic_eq_lem_15176.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have core_arithmetic_eq_zero_lem_46 : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine artin_galois_prop_of_mvpoly_poly_lem_364 𝒰 (Finset.univ.image 𝒰.gen) ?_ (h_step_hyp_4422 _ hr) (h_step_hyp_4422 _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (ideal_prop_of_mvpoly_poly_lem_6 hon ?_)
      have core_arithmetic_eq_lem_15176 := (mvpoly_poly_mem_lem_304 z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [core_arithmetic_eq_zero_lem_46, artin_galois_eq_zero_lem_6] at core_arithmetic_eq_lem_15176
      rw [aeval_rename, Sum.elim_comp_inr]
      exact core_arithmetic_eq_lem_15176.symm
  obtain ⟨h', hh', h_step_hyp_41356⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine artin_galois_prop_of_mvpoly_poly_lem_364 𝒰 ∅ ?_ h_step_hyp_41356 (h_step_hyp_4422 h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (ideal_prop_of_mvpoly_poly_lem_6 hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end IsMvpolyPolyPropPred160

theorem abs_eq_lem_440 : IsWittSubspaceEqPred374 := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact mvpoly_poly_ideal_lt_lem 𝒰
  | succ s ih => exact fun γ _ I h => artin_galois_prop_of_mvpoly_poly_lem_36 𝒰 hopen hε ih h I

end Arithmetic2.V.ArtinGaloisNs60
