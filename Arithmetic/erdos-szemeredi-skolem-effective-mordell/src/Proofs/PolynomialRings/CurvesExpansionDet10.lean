module

public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

private def detDef_10 {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma coeff_eq_of_mvpoly_poly_lem_42 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (detDef_10 F q).coeff β = F (q.coeff β) := by
  classical
  rw [detDef_10, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma mvpoly_poly_coeff_le_lem_24 {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma mvpoly_poly_coeff_eq_lem_222 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * detDef_10 F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [mvpoly_poly_coeff_le_lem_24, mvpoly_poly_coeff_le_lem_24]
  split_ifs
  · exact coeff_eq_of_mvpoly_poly_lem_42 hF _ _
  · exact hF.symm

section WittSubspaceNs360
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P} (𝒪 : WittSubspaceNs360 Y)

private def PolynomialRingsExpansionNs (q : 𝓑.WittSubspaceNs16 ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.sumDef_340 q ⟨f, h⟩ = s

private def deriv_sum_eq_of_mvpoly_poly_lem_4 (q : 𝓑.WittSubspaceNs16 ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.WittSubspaceNs16 ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma coeff_mem_lem_108 (h : f ∈ 𝒪.O (𝒪.pt q)) : PolynomialRingsExpansionNs 𝒪 q f (deriv_sum_eq_of_mvpoly_poly_lem_4 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [deriv_sum_eq_of_mvpoly_poly_lem_4, WittSubspaceNs360.coeff, h]

private lemma PolynomialRingsExpansionNs.convex_measure_mem_lem_12 (h : PolynomialRingsExpansionNs 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma PolynomialRingsExpansionNs.coeff (h : PolynomialRingsExpansionNs 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [WittSubspaceNs360.coeff, hf]

private lemma PolynomialRingsExpansionNs.convex_measure_mem_lem_14 (h : PolynomialRingsExpansionNs 𝒪 q f s) (h' : PolynomialRingsExpansionNs 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma PolynomialRingsExpansionNs.add (h : PolynomialRingsExpansionNs 𝒪 q f s) (h' : PolynomialRingsExpansionNs 𝒪 q g u) : PolynomialRingsExpansionNs 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma PolynomialRingsExpansionNs.core_arithmetic_prop_lem_12 (h : PolynomialRingsExpansionNs 𝒪 q f s) (h' : PolynomialRingsExpansionNs 𝒪 q g u) : PolynomialRingsExpansionNs 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma PolynomialRingsExpansionNs.mul (h : PolynomialRingsExpansionNs 𝒪 q f s) (h' : PolynomialRingsExpansionNs 𝒪 q g u) : PolynomialRingsExpansionNs 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma PolynomialRingsExpansionNs.smul (c : P.L) (h : PolynomialRingsExpansionNs 𝒪 q f s) : PolynomialRingsExpansionNs 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma PolynomialRingsExpansionNs.pow (h : PolynomialRingsExpansionNs 𝒪 q f s) (n : ℕ) : PolynomialRingsExpansionNs 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma polynomial_rings_eq_lem_140 (c : P.L) : PolynomialRingsExpansionNs 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma polynomial_rings_eq_lem_1676 : PolynomialRingsExpansionNs 𝒪 q 0 0 := by
  simpa using polynomial_rings_eq_lem_140 (𝒪 := 𝒪) (q := q) 0

private lemma sum_mem_lem_2106 {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, PolynomialRingsExpansionNs 𝒪 q (F a) (G a)) : PolynomialRingsExpansionNs 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using polynomial_rings_eq_lem_1676
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma coeff_eq_zero_lem_22 : PolynomialRingsExpansionNs 𝒪 q (Y.polynomial_rings_exists_lem_18 q) PowerSeries.X := ⟨𝒪.combinatorics_graph_mem_of_prime_lem_14 q, 𝒪.prop_fld_228 q⟩

private lemma coeff_eq_zero_lem_202 (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [polynomial_rings_eq_lem_1676.coeff, map_zero]

private lemma sum_le_lem_358 (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end WittSubspaceNs360

private lemma matrix_linear_prop_of_sum_lem_120 {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma coeff_sum_le_lem_8 {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma mvpoly_poly_coeff_eq_lem_60 {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma mvpoly_poly_coeff_le_lem_98 {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * matrixLinearDef_1362 (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [matrixLinearDef_1362, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι M : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P} {𝒪 : WittSubspaceNs360 Y}

private lemma mvpoly_poly_coeff_mem_lem_64 (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = matrixLinearDef_1572 (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrixLinearDef_1572, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma mvpoly_poly_coeff_mem_lem_86 (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.WittSubspaceNs16 ⊕ ι) (i : M)
    (h_step_hyp_60028 : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = matrixLinearDef_1572 (MvPolynomial.X i * MvPolynomial.C (Y.polynomial_rings_exists_lem_18 q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    PolynomialRingsExpansionNs 𝒪 q (Y.polynomial_rings_exists_lem_18 q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        deriv_sum_eq_of_mvpoly_poly_lem_4 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [mvpoly_poly_coeff_mem_lem_64 ψ Ξ i _ h, Finset.mul_sum]
  refine sum_mem_lem_2106 _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [mvpoly_poly_coeff_le_lem_24]
    split_ifs
    exacts [h_step_hyp_60028 _ _, zero_mem _]
  have e : Y.polynomial_rings_exists_lem_18 q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.polynomial_rings_exists_lem_18 q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.polynomial_rings_exists_lem_18 q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [sum_le_lem_358, mul_smul_comm, pow_sub₀ _ (𝒪.prop_fld_988 q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((coeff_eq_zero_lem_22.pow _).mul (coeff_mem_lem_108 hmem)).smul _

end Expansion

section CoreArithmeticNs2976
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} {Y : ArtinGaloisDefsNs P}

private def IsCoeffLtPred4 (𝒪 : WittSubspaceNs360 Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.polynomial_rings_exists_lem_18 (.inr l) ^ m * f) else 0

open Classical in
private def IsSumExistsPred84 (𝒪 : WittSubspaceNs360 Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, IsCoeffLtPred4 𝒪 l m n f • Y.artin_galois_exists_lem_16 l n
  then h.2.choose else 0

variable {𝒪 : WittSubspaceNs360 Y}

private lemma polynomial_rings_eq_zero_lem_314 (l : ι) (m n : ℕ) : IsCoeffLtPred4 𝒪 l m n 0 = 0 := by
  simp [IsCoeffLtPred4, coeff_eq_zero_lem_202]

private lemma sum_exists_lem_284 (I : Finset ι) (m : ℕ) : IsSumExistsPred84 𝒪 I m 0 = 0 := by
  simp [IsSumExistsPred84]

private lemma sum_mem_lem_1690 (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, IsCoeffLtPred4 𝒪 l m n f • Y.artin_galois_exists_lem_16 l n) :
    f = algebraMap P.L Y.E (IsSumExistsPred84 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, IsCoeffLtPred4 𝒪 l m n f • Y.artin_galois_exists_lem_16 l n := by
  by_cases hf : f = 0
  · subst hf
    simp [sum_exists_lem_284, polynomial_rings_eq_zero_lem_314]
  · rw [IsSumExistsPred84, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end CoreArithmeticNs2976


theorem polynomial_rings_eq_lem_1568 : IsArtinGaloisEqPred1022 := by
  intro h_eq_hyp_7050 h_step_hyp_40716 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := h_step_hyp_40716 k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, h_mem_hyp_2074⟩ := h_eq_hyp_7050 k K 𝓑 ι P Y 𝒪
  choose Ξ h_ne_zero_hyp_624 h_step_hyp_60028 using hx
  have hS : ∀ i m β, PolynomialRingsExpansionNs 𝒪 (.inr (p i)) (Y.polynomial_rings_exists_lem_18 (.inr (p i)) ^ m * (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        deriv_sum_eq_of_mvpoly_poly_lem_4 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => mvpoly_poly_coeff_mem_lem_86 _ _ _ i (h_ne_zero_hyp_624 i) (h_step_hyp_60028 i) m β
  have matrix_linear_eq_lem_5150 : ∀ m β, (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β =
      algebraMap P.L Y.E (IsSumExistsPred84 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, IsCoeffLtPred4 𝒪 (p l) m n ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β) •
          Y.artin_galois_exists_lem_16 (p l) n := by
    intro m β
    have := sum_mem_lem_1690 (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := h_mem_hyp_2074 (univ.map p) m _
      (fun v core_arithmetic_eq_lem_15176 => hoff m β v (fun j h => core_arithmetic_eq_lem_15176 ⟨_, h.symm⟩) (fun i h => core_arithmetic_eq_lem_15176 ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).convex_measure_mem_lem_12)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [IsCoeffLtPred4, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      IsSumExistsPred84 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β) :=
    ⟨PowerSeries.mk fun m => detDef_10 (IsSumExistsPred84 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)),
      fun m β => by rw [PowerSeries.coeff_mk, coeff_eq_of_mvpoly_poly_lem_42 (sum_exists_lem_284 _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = IsCoeffLtPred4 𝒪 (p l) m n ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => detDef_10 (IsCoeffLtPred4 𝒪 (p l) m n) (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, coeff_eq_of_mvpoly_poly_lem_42 (polynomial_rings_eq_zero_lem_314 _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => detDef_10 (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, mvpoly_poly_coeff_eq_lem_222 (coeff_eq_zero_lem_202 _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, IsCoeffLtPred4, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact matrix_linear_eq_lem_5150 m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.mvpolyPolySumDef_88 p) = 1 := by simp [ArtinGaloisDefsNs.mvpolyPolySumDef_88, mvpolyPolyDef_18]
    have hc : IsSumExistsPred84 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := sum_mem_lem_1690 (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact sum_exists_lem_284 _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [mvpoly_poly_coeff_le_lem_98, hχ]
    refine Eq.trans ?_ ((matrix_linear_prop_of_sum_lem_120 (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold IsCoeffLtPred4
    split_ifs with artin_galois_eq_lem_8704
    · rw [(hS i m β).coeff, coeff_sum_le_lem_8]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [deriv_sum_eq_of_mvpoly_poly_lem_4, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have h_coeff_eq_zero_hyp : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then IsSumExistsPred84 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, h_coeff_eq_zero_hyp, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, mvpoly_poly_coeff_eq_lem_60, hγ, mvpoly_poly_coeff_le_lem_98, hχ]
    set f := (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β with h_step_hyp_24744
    set c := IsSumExistsPred84 𝒪 (univ.map p) m f with h_step_hyp_53444
    set z := Y.polynomial_rings_exists_lem_18 (.inr (p i)) with h_step_hyp_5108
    have hG : ∀ l k, k ∉ range m → IsCoeffLtPred4 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [IsCoeffLtPred4, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, IsCoeffLtPred4 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.artinGaloisDef_366 (p l) k (p i)) = ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.artinGaloisDef_366 (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (polynomial_rings_eq_lem_140 (𝒪 := 𝒪) (q := .inr (p i)) c).add (sum_mem_lem_2106 univ
      (fun l => ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p l) m k f • Y.artinGaloisDef_366 (p l) k (p i)) _
      fun l _ => sum_mem_lem_2106 _ _ _ fun k _ => (coeff_mem_lem_108 (hrp _ _ _)).smul (IsCoeffLtPred4 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p l) m k f •
        Y.artinGaloisDef_366 (p l) k (p i) = f - ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := matrix_linear_eq_lem_5150 m β
      rw [← h_step_hyp_24744] at hf
      simp only [ArtinGaloisDefsNs.artinGaloisDef_366, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← h_step_hyp_5108]
      linear_combination -hf
    have h_mem_hyp_4080 : PolynomialRingsExpansionNs 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          deriv_sum_eq_of_mvpoly_poly_lem_4 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.prop_fld_988 _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).core_arithmetic_prop_lem_12 (sum_mem_lem_2106 _ _ _ fun k _ => (coeff_eq_zero_lem_22.pow _).smul _)
    rw [← hgf] at h_mem_hyp_4080
    have key := congrArg (PowerSeries.coeff (j + m)) (((coeff_eq_zero_lem_22.pow m).mul hg).convex_measure_mem_lem_14 h_mem_hyp_4080)
    have h_step_hyp_21172 : PowerSeries.coeff (j + m) (∑ k ∈ range m, IsCoeffLtPred4 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, h_step_hyp_21172, sub_zero, coeff_sum_le_lem_8, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, deriv_sum_eq_of_mvpoly_poly_lem_4, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end Corollaries.Curves
