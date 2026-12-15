import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2
import Proofs.WittSubspace.WittSubspaceNs606SubmoduleLe70Part2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544 IsWittPrimeMonoMemPred)
open Arithmetic2.FixedDegree.WittSubspaceNs606

namespace WittSubspaceNs1042

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem witt_subspace_mem_of_submodule_lem_32 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w a) (hy' : y' ∈ wittSubmoduleWittDef_2 p K (m + 1) w b) :
    y * y' ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => witt_subspace_mem_lem_228 hL w hc hd) hd

theorem matrix_linear_mem_of_coeff_lem_12 (hL : IsWittPrimeMonoMemPred) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, ArtinGaloisNs544 p K (m + 1) w c (a i k))
    (b : CombinatoricsGraphNs4 fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ wittSubmoduleWittDef_2 p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have mvpoly_poly_tot_deg_le_lem_206 := MatrixLinearNs532.sum_prod_mem_of_mvpoly_poly_lem_2 (wittSubmoduleWittDef_2 p K (m + 1) w) h1 hmul
    (fun v : ConvexMeasureNs106 (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine hmono (le_of_eq ?_) mvpoly_poly_tot_deg_le_lem_206
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_sum_lem_14 {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : CombinatoricsGraphNs4 fun _ : κ × μ => m + 1) (I : CombinatoricsGraphNs4 fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, absDef_436 p b (i, k) = absDef_436 p I k) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← MatrixLinearNs532.sum_eq_lem_1752, ← MatrixLinearNs532.sum_eq_lem_1752, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem witt_subspace_mem_of_witt_matrix_lem_10 {Γ θ : ℕ} (hL : IsWittPrimeMonoMemPred) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, ArtinGaloisNs544 p K (m + 1) w c (a i k))
    (b : CombinatoricsGraphNs4 fun _ : κ × μ => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, absDef_436 p b (i, k) = absDef_436 p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ wittSubmoduleWittDef_2 p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine submodule_le_lem_70 hL w ?_ (matrix_linear_mem_of_coeff_lem_12 hL w a ha b)
  have hW := MatrixLinearNs532.matrix_linear_le_lem_290 (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [witt_subspace_eq_of_sum_lem_14 b I hcol]
  have hle : (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem coeff_mem_of_witt_submodule_lem_2 (hL : IsWittPrimeMonoMemPred) (lin : PolynomialRingsNs2118) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, ArtinGaloisNs544 p K (m + 1) w c (ν l i)) (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 p m Γ θ x Q 𝔅)
    (I : CombinatoricsGraphNs4 fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (mvpolyPolyDerivDef_50 p m x ν Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (polynomial_rings_le_of_mvpoly_poly_lem_152 I' (by omega))
    (witt_subspace_mem_of_witt_matrix_lem_10 hL hΓ w ν hν b I hcol hI))

theorem witt_subspace_exists_of_submodule_lem {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ h_submodule_hyp_42 : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ h_submodule_hyp_42) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ h_submodule_hyp_42, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem sum_le_lem_1416 {ι : Type} [Fintype ι] (κ : WittSubspaceNs8 ι) {D W : ℕ} (h : κ.IsLinearRecurrenceEqZeroPred W) :
    κ.artin_galois_exists_lem_16 D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold WittSubspaceNs8.artin_galois_exists_lem_16
  exact (hk κ.kind).trans (by omega)

theorem witt_subspace_le_lem_668 {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem core_arithmetic_le_lem_6674 {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end WittSubspaceNs1042

open WittSubspaceNs1042 in
theorem witt_subspace_eq_lem_600 : WittSubspaceNs1042 := by
  intro hL lin threeSiteGhzOrWittVar det_eq_lem_342 h_le_hyp_4372 h_step_hyp_31332 hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk h_le_hyp_4390 hB
    hI h_step_hyp_51326 h_mem_hyp_2910
  obtain ⟨-, -, -, h_eq_hyp_6774, hσ, -⟩ := hC.matrix_linear_le_lem_2140
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, h_eq_hyp_5914⟩ := hC.convex_measure_eq_zero_lem_160
  obtain ⟨-, -, h_step_hyp_20038⟩ := h_eq_hyp_5914 f
  obtain ⟨-, witt_subspace_eq_zero_lem_174, hfr, hβ⟩ := h_step_hyp_20038 j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨core_arithmetic_eq_lem_15176, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have h_step_hyp_27566 := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have h_le_hyp_12946 : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, ArtinGaloisNs544 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_mem_hyp_2074 : ∀ i k, ArtinGaloisNs544 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast Nat.add_le_add_left
                                                           (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (witt_subspace_prop_of_witt_lem_40 hL w (hb (i, k)) (witt_subspace_prop_of_witt_lem_78 hL w hv' (P.σ j k)))
  have h_step_hyp_21166 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixDef_68 z j = P.artin_galois_eq_lem_7100 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [WittSubspaceNs422.matrixDef_68, WittSubspaceNs422.artin_galois_eq_lem_7100, Matrix.mul_apply, ha]
    calc z.x l * P.matrixDef_10 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.matrixDef_10 z j l k) := by
          linear_combination (-(z.x l * P.matrixDef_10 z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.matrixDef_10 z j l k * h_step_hyp_21166 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, ArtinGaloisNs544 p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, ArtinGaloisNs544 p K (m + 1) w (g + (g + g) : ℕ) (P.artin_galois_eq_lem_7100 z j f l i) := fun l i => by
    unfold WittSubspaceNs422.artin_galois_eq_lem_7100
    rw [hinv]
    refine witt_subspace_prop_of_witt_lem_40 hL w (hxE l).1 (witt_subspace_prop_of_witt_lem_24 hL w ?_ ?_)
    · exact witt_subspace_prop_of_witt_lem_82 hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := witt_subspace_prop_of_witt_lem_40 hL w (witt_subspace_prop_of_witt_lem_40 hL w (witt_prop_lem_40 (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.artin_galois_eq_lem_7100 z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b h_step_hyp_49306 => ?_
  obtain ⟨artin_galois_le_lem_3434, h_step_hyp_40944, hidx⟩ := hM I' I b h_step_hyp_49306
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := witt_subspace_mem_of_witt_matrix_lem_10 hL hΓ w a h_mem_hyp_2074 b I h_step_hyp_40944 hI
  have h_le_hyp_7720 : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := core_arithmetic_le_lem_6674 (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (mvpolyPolyDerivDef_50 p m z.x (P.artin_galois_eq_lem_7100 z j f) Q).coeff I' ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (d : ℝ) →
      (mvpolyPolyDerivDef_50 p m z.x (P.artin_galois_eq_lem_7100 z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          wittSubmoduleWittDef_2 p K (m + 1) (P.wittSubspaceDef_20 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd h_eq_hyp_7304
    refine Submodule.mem_sup_right ?_
    have h := witt_subspace_mem_of_submodule_lem_32 hL w 𝔅 h_eq_hyp_7304 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (submodule_le_lem_70 hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have h_step_hyp_21130 : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (coeff_mem_of_witt_submodule_lem_2 hL lin hΓ Q z.x (P.artin_galois_eq_lem_7100 z j f) w 𝔅 hch h_le_hyp_4390 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := witt_subspace_le_lem_668 (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ absDef_436 p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        h_le_hyp_4372 p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.prime_eq_lem_28.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have h_step_hyp_31558 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.measurableDef_6
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := threeSiteGhzOrWittVar p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.artin_galois_eq_lem_7100 z j f) w 𝔅 I' i (by omega)
          (by have := hC.val_fld_1034; omega) h_step_hyp_31558 hQ hC.mvpolyPolyDerivDef_32 hch h_le_hyp_4390 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases h_step_hyp_3686 : ∑ i : Fin (s + r) with j.val ≤ i.val,
      absDef_436 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk h_le_hyp_4390
        hB I' hI' h_step_hyp_3686)
  simp only [not_exists, not_le] at hUc
  have abs_sum_le_lem_246 : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (coeff_prop_of_witt_lem_2 ⟨core_arithmetic_eq_lem_15176, v', hvv', hv'⟩).ne_zero
  have core_arithmetic_exists_lem_718 : 2 * Finsupp.weight (fun q : ConvexMeasureNs106 (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have h_eq_hyp_6180 := det_eq_lem_342 p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b abs_sum_le_lem_246
        (fun q => by rw [ha]; linear_combination z.b j f q * h_step_hyp_21166 (P.σ j q.2))
    (fun q hq => witt_subspace_eq_zero_lem_174 q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) core_arithmetic_exists_lem_718
        (fun i => by rw [artin_galois_le_lem_3434 i]; exact (hUc i).le)
    (fun k => by rw [h_step_hyp_40944 k]; exact h_step_hyp_51326 k) (by simp only [artin_galois_le_lem_3434]; exact not_lt.1 h_step_hyp_3686)
        (by simp only [h_step_hyp_40944]; exact h_mem_hyp_2910)
  have hcc := h_step_hyp_31332 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk h_le_hyp_4390 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).artin_galois_exists_lem_16 D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have val_fld_4958 : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).artin_galois_exists_lem_16 D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).artin_galois_exists_lem_16 D W * p ^ m) = 1 := by
    rw [← mul_pow, witt_coeff_eq_lem_66 huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, witt_coeff_eq_lem_66 hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := witt_subspace_exists_of_submodule_lem val_fld_4958 hV1 hXY hcc h_eq_hyp_6180
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have h_step_hyp_1538 : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        ArtinGaloisNs544 p K (m + 1) (P.wittSubspaceDef_20 z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [WittSubspaceNs422.wittSubspaceDef_20] using witt_eq_lem_244 (K := K) (n := m + 1) hL (P.wittSubspaceDef_20 z (some j) f)
            (Sum.inr none)
      · simpa [WittSubspaceNs422.wittSubspaceDef_20] using witt_eq_lem_244 (K := K) (n := m + 1) hL (P.wittSubspaceDef_20 z (some j) f)
            (Sum.inr (some q))
    have h_eq_hyp_1890 := witt_subspace_le_of_witt_lem hL (P.wittSubspaceDef_20 z (some j) f) _ h_step_hyp_1538 _ he₂
    refine submodule_le_lem_70 hL _ ?_ (witt_subspace_mem_lem_228 hL _ he₁ h_eq_hyp_1890)
    have h_le_hyp_724 := (hσ j).1
    have h_sum_hyp_338 : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := witt_subspace_le_lem_668 (a := g + k + 2) (by omega)
    have h_le_hyp_6414 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ wittSubmoduleWittDef_2 p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := witt_subspace_eq_of_witt_abs_lem hL w hu0 ((P.shape f).artin_galois_exists_lem_16 D W * p ^ m)
    have h := witt_subspace_mem_of_submodule_lem_32 hL w 𝔅 hb₁ (witt_subspace_mem_lem_228 hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (submodule_le_lem_70 hL w ?_ hd')) h
    have h_step_hyp_59630 := sum_le_lem_1416 (P.shape f) (D := D) (h_eq_hyp_6774 f)
    simp only [Fintype.card_sum, Fintype.card_fin] at h_step_hyp_59630
    have hpg : (P.shape f).artin_galois_exists_lem_16 D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul h_step_hyp_21130 h_step_hyp_21130
      have h1 : (P.shape f).artin_galois_exists_lem_16 D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).artin_galois_exists_lem_16 D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 h_step_hyp_21130
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).artin_galois_exists_lem_16 D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).artin_galois_exists_lem_16 D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have h_step_hyp_20874 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_step_hyp_220 : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).artin_galois_exists_lem_16 D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem witt_subspace_prop_of_witt_lem_82 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem witt_prop_lem_40 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (c : ℕ) (k : ℤ) :
    ArtinGaloisNs544 p K n w (c : ℝ) (k : WittVector p S) :=
  witt_subspace_prop_of_witt_lem_82 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem sum_mem_of_witt_lem_4 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, ArtinGaloisNs544 p K n w (c : ℝ) (f i)) : ArtinGaloisNs544 p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_prop_lem_40 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem sum_prod_mem_of_witt_lem_4 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, ArtinGaloisNs544 p K n w (c : ℝ) (f i)) :
    ArtinGaloisNs544 p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_prop_lem_40 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem det_card_prop_of_witt_matrix_lem_2 (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, ArtinGaloisNs544 p K n w (c : ℝ) (A a b)) :
    ArtinGaloisNs544 p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine sum_mem_of_witt_lem_4 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (witt_prop_lem_40 h 0 (Equiv.Perm.sign σ : ℤ))
    (sum_prod_mem_of_witt_lem_4 h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem card_prop_of_witt_matrix_lem (h : Arithmetic2.V.CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, ArtinGaloisNs544 p K n w (c : ℝ) (A a b))
    (i l : ι) :
    ArtinGaloisNs544 p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine det_card_prop_of_witt_matrix_lem_2 h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using witt_prop_lem_40 (K := K) (w := w) h c 1
    · simpa using witt_prop_lem_40 (K := K) (w := w) h c 0
  · exact hA a b
end

theorem combinatorics_graph_eq_lem_908 : IsWittSubspaceEqPred568 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, diff_det_eq_of_matrix_lem_6⟩ := hc.units
  obtain ⟨h_le_hyp_4608, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.matrixDef_10 z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_mem_hyp_26⟩ := (diff_det_eq_of_matrix_lem_6 j).1
  choose x' hx' h_step_hyp_11356 using fun l => (hx l).2
  have hC : P.matrixDef_68 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [WittSubspaceNs422.matrixDef_68, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have h_eq_hyp_8116 : ∀ a b, ArtinGaloisNs544 p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, WittSubspaceNs422.matrixDef_10]
    split_ifs
    · exact (h_le_hyp_4608 _).2 _
    · simpa using witt_prop_lem_40 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using witt_prop_lem_40 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := card_prop_of_witt_matrix_lem (n := m + 1) h F g h_eq_hyp_8116 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_mem_hyp_26 hadj) (h_step_hyp_11356 l)
    refine witt_subspace_prop_of_witt_lem_82 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end Arithmetic2.FixedDegree

end
