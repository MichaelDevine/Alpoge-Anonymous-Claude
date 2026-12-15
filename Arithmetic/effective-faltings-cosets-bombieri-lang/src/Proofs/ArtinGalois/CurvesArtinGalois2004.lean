module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.MatrixLinear.CoreArithmeticNs3454CoeffNatDeg
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois982
public import Proofs.CoreArithmetic.CoreArithmeticNs3454CoreArithmeticIff
public import Proofs.SchemesCurves.CoreArithmeticNs3454SchemesCurves494
public import Proofs.ArtinGalois.CoreArithmeticNs3454CoreArithmeticIff
public import Proofs.ArtinGalois.CoreArithmeticNs3454IdealPrime16
public import Proofs.MatrixLinear.CoreArithmeticNs3454MatrixLinear188
public import Proofs.MatrixLinear.CoreArithmeticNs3454BasisMatrixLinearBasis
public import Proofs.CoreArithmetic.CoreArithmeticNs3454MatrixLinear2582

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Arithmetic2.CoreArithmeticNs3454 Arithmetic2.CoreArithmeticNs3454.MatrixLinearBasisNs2

namespace ArtinGaloisNs2778

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_prop_lem_2004 {ι κ : Type} [Fintype ι] [Fintype κ] {t : K} {ω : ι → K} {d : ι → ℤ} {l₀ : ι}
    (h : MatrixLinearStruct256 k K t ω d l₀) (e : κ ≃ ι) : MatrixLinearStruct256 k K t (ω ∘ e) (d ∘ e) (e.symm l₀) where
  indep := h.indep.comp e e.injective
  span := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.span]
  fin x := by
    rw [h.fin]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e, (e.sum_comp fun l => aeval t (p l) * ω l).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e.symm, by rw [← e.sum_comp]; simp⟩
  inf x := by
    rw [h.inf]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e, b ∘ e, fun l => hb _, fun l => hab _,
        (e.sum_comp fun l => aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))).symm⟩
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e.symm, b ∘ e.symm, fun l => hb _, fun l => hab _, by rw [← e.sum_comp]; simp⟩
  one := by simp [h.one]
  zero := by simp [h.zero]
  pos l hl := h.pos _ fun h' => hl (by rw [← h', e.symm_apply_apply])
  trace_zero l hl := h.trace_zero _ fun h' => hl (by rw [← h', e.symm_apply_apply])

theorem polynomial_rings_exists_lem_564 {t : K} (ht : t ≠ 0) {a : K} (ha : a ∈ Algebra.adjoin k ({t⁻¹} : Set K)) :
    ∃ M : ℕ, ∀ n, M ≤ n → t ^ n * a ∈ Algebra.adjoin k ({t} : Set K) := by
  have htm : t ∈ Algebra.adjoin k ({t} : Set K) := Algebra.subset_adjoin rfl
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    exact pow_mem htm _
  | algebraMap c => exact ⟨0, fun n _ => mul_mem (pow_mem htm _) (Subalgebra.algebraMap_mem _ c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn => by
      rw [mul_add]; exact add_mem (hM n (le_of_max_le_left hn)) (hN n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : t ^ (M + N + j) * (x * y) = t ^ M * x * (t ^ (N + j) * y) := by ring
    rw [e]
    exact mul_mem (hM M le_rfl) (hN _ (by omega))

theorem artin_galois_prop_lem_1292 {t : K} (ht : t ≠ 0) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ N : ℕ, IsIntegral (Algebra.adjoin k ({t} : Set K)) (t ^ N * f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  choose M hM using fun i => polynomial_rings_exists_lem_564 (k := k) ht (p.coeff i).2
  have hMN : ∀ i ≤ p.natDegree, M i ≤ ∑ j ∈ Finset.range (p.natDegree + 1), M j := fun i hi =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set N := ∑ j ∈ Finset.range (p.natDegree + 1), M j
  have IsPolyCoeffNatDegLePred6 : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).natDegree = p.natDegree :=
    hp.natDegree_map _
  have hlift : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).scaleRoots (t ^ N) ∈
      lifts (algebraMap (Algebra.adjoin k ({t} : Set K)) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, IsPolyCoeffNatDegLePred6, coeff_map]
    have hmem : algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K (p.coeff i) * (t ^ N) ^ (p.natDegree - i) ∈
        Algebra.adjoin k ({t} : Set K) := by
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · rw [mul_comm, ← pow_mul]
        exact hM i _ (le_trans (hMN i hi.le) (Nat.le_mul_of_pos_right _ (by omega)))
      · simp [hp.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, h_step_hyp_9986, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hp.map _))
  refine ⟨N, q, hqm, ?_⟩
  have key := scaleRoots_eval₂_mul (p := p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K))
    (RingHom.id K) f (t ^ N)
  simp only [RingHom.id_apply, eval₂_id, eval_map, hpf, mul_zero] at key
  rw [eval₂_eq_eval_map, h_step_hyp_9986]
  exact key

theorem nat_deg_sum_ne_zero_lem_6 {t x : K} (hx : x ∈ IsAbsMemPred44 k K t⁻¹) : x ∈ IsAbsMemPred42 k K t :=
  fun O hO ht => hx O hO ((O.mem_or_inv_mem t).resolve_left ht)

theorem nat_deg_le_of_sum_lem_2 {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : ArtinGaloisNs2306 k K t ω d) {l l' a : ι} {p : ι → k[X]} (hp : ω l * ω l' = ∑ j, aeval t (p j) * ω j)
    (hpa : p a ≠ 0) : ((p a).natDegree : ℤ) ≤ d l + d l' - d a := by
  classical
  have matrix_linear_exists_lem_1318 : t ≠ 0 := matrix_linear_ne_zero_lem_824 ht
  obtain ⟨r, hr, hrx⟩ := (nat_deg_iff_lem_24 h _).1 (matrix_linear_mem_lem_2538 (matrix_linear_mem_lem_1190 h l) (matrix_linear_mem_lem_1190 h l'))
  have hx : ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ∑ j, aeval t (p j) * t ^ (-(d l + d l')) * ω j := by
    rw [show ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ω l * ω l' * t ^ (-(d l + d l')) by
      rw [neg_add, zpow_add₀ matrix_linear_exists_lem_1318]; ring, hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc := witt_subspace_eq_zero_lem_10 h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(d l + d l')))
    (fun j => sub_mem (mul_mem (hr j).convex_measure_mem_lem_12 (matrix_linear_mem_lem_1618 (k := k) t _))
      (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_28 t _) (matrix_linear_mem_lem_1618 (k := k) t _))) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hx, sub_eq_zero, hrx]
      exact Finset.sum_congr rfl fun j _ => by ring) a
  rw [sub_eq_zero] at hc
  have key : aeval t (p a) * t ^ (-(d l + d l' - d a)) = r a := by
    rw [show -(d l + d l' - d a) = -(d l + d l') + d a by ring, zpow_add₀ matrix_linear_exists_lem_1318, ← mul_assoc, ← hc, mul_assoc,
      ← zpow_add₀ matrix_linear_exists_lem_1318, neg_add_cancel, zpow_zero, mul_one]
  exact nat_deg_abs_le_lem_22 ht hpa (by rw [key]; exact hr a)

theorem sum_eq_lem_1228 {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : ArtinGaloisNs2306 k K t ω d) (hd : ∀ l, 0 ≤ d l) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ (d l).toNat) := by
  classical
  have matrix_linear_exists_lem_1318 : t ≠ 0 := matrix_linear_ne_zero_lem_824 ht
  obtain ⟨N, hN⟩ := artin_galois_prop_lem_1292 matrix_linear_exists_lem_1318 hf
  obtain ⟨p, hp⟩ := (h.fin _).1 ((core_arithmetic_eq_lem_9718 k K t _).2 hN)
  obtain ⟨r, hr, hrf⟩ := (nat_deg_iff_lem_24 h f).1 (nat_deg_sum_ne_zero_lem_6 ((core_arithmetic_eq_lem_9718 k K t⁻¹ f).2 hf))
  have hfp : f = ∑ l, aeval t (p l) * t ^ (-(N : ℤ)) * ω l := by
    apply mul_left_cancel₀ (pow_ne_zero N matrix_linear_exists_lem_1318)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have IsPolyCoeffNatDegLePred6 : ∀ l, p l ≠ 0 → (p l).natDegree + (d l).toNat ≤ N := fun l hl => by
    have hc := witt_subspace_eq_zero_lem_10 h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(N : ℤ)))
      (fun j => sub_mem (mul_mem (hr j).convex_measure_mem_lem_12 (matrix_linear_mem_lem_1618 (k := k) t _))
        (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_28 t _) (matrix_linear_mem_lem_1618 (k := k) t _))) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hfp, sub_eq_zero]
        conv_rhs => rw [hrf]
        exact Finset.sum_congr rfl fun j _ => by ring) l
    rw [sub_eq_zero] at hc
    have key : aeval t (p l) * t ^ (-((N : ℤ) - d l)) = r l := by
      rw [show -((N : ℤ) - d l) = -(N : ℤ) + d l by ring, zpow_add₀ matrix_linear_exists_lem_1318, ← mul_assoc, ← hc, mul_assoc,
        ← zpow_add₀ matrix_linear_exists_lem_1318, neg_add_cancel, zpow_zero, mul_one]
    have := nat_deg_abs_le_lem_22 ht hl (by rw [key]; exact hr l)
    have := hd l
    omega
  refine ⟨fun l => reflect (N - (d l).toNat) (p l), ?_⟩
  rw [hfp]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p l = 0
  · simp [hl]
  dsimp only
  have hle := IsPolyCoeffNatDegLePred6 l hl
  obtain ⟨M, hM⟩ : ∃ M, N = M + (d l).toNat := ⟨N - (d l).toNat, by omega⟩
  rw [show N - (d l).toNat = M by omega, zpow_neg, zpow_natCast, hM, pow_add,
    ← ArtinGaloisNs1352.artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 (by omega : (p l).natDegree ≤ M)]
  have := pow_ne_zero M matrix_linear_exists_lem_1318
  have := pow_ne_zero (d l).toNat matrix_linear_exists_lem_1318
  field_simp

theorem polynomial_rings_eq_lem_2502 [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
    (B : Module.Basis ι k⟮t⟯ K) :
    ∃ δ : ι → K, ∀ l l', Algebra.trace k⟮t⟯ K (B l * δ l') = if l = l' then 1 else 0 := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ K := Module.Finite.of_basis B
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  refine ⟨fun l => (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) B l, fun l l' => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k⟮t⟯ K) B l' l
  rw [Algebra.traceForm_apply, mul_comm] at this
  exact this

theorem artin_galois_eq_lem_6786 [CharZero k] (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have h0 := (schemes_curves_eq_lem_882 k K hK t ht).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω[K⁄k], φ (KaehlerDifferential.D k K t) ≠ 0 := by
    by_contra hc
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h => hc ⟨φ, h⟩)
  refine ⟨((φ (KaehlerDifferential.D k K t))⁻¹ • φ).compDer (KaehlerDifferential.D k K), ?_⟩
  simp [hφ]

theorem sum_eq_lem_1054 [CharZero k] (hK : ArtinGaloisStruct84 k K) {t : K} (ht : Transcendental k t) {m : ℕ}
    {ω : Fin (m + 1) → K} {d : Fin (m + 1) → ℤ} (h : MatrixLinearStruct256 k K t ω d 0) :
    ∃ 𝓑 : Corollaries.Curves.CombinatoricsGraphNs10 k K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l) := by
  have hd : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = 0
    · rw [hl, h.zero]
    · exact (h.pos l hl).le
  let B : Module.Basis (Fin (m + 1)) k⟮t⟯ K := .mk h.indep h.span.ge
  have hB : ∀ l, B l = ω l := fun l => Module.Basis.mk_apply _ _ _
  choose table htable using fun l l' => (h.fin (ω l * ω l')).1
    (matrix_linear_mem_lem_2564 (matrix_linear_mem_lem_568 h.toArtinGaloisNs2306 l) (matrix_linear_mem_lem_568 h.toArtinGaloisNs2306 l'))
  obtain ⟨δ, hδ⟩ := polynomial_rings_eq_lem_2502 B
  obtain ⟨D, hD⟩ := artin_galois_eq_lem_6786 hK ht
  refine ⟨{
      t := t
      transcendental := ht
      m := m
      ω := B
      d := fun l => (d l).toNat
      prop_fld_1652 := by rw [hB, h.one]
      d_zero := by simp [h.zero]
      d_pos := fun l hl => by have := h.pos l hl; omega
      prod_mem_lem_156 := fun l hl => by rw [hB]; exact h.trace_zero l hl
      table := table
      mul_eq := fun l l' => by simp only [hB]; exact htable l l'
      nat_deg_ne_zero_fld := fun l l' a ha => by
        have := nat_deg_le_of_sum_lem_2 ht h.toArtinGaloisNs2306 (htable l l') ha
        have := hd l
        have := hd l'
        have := hd a
        omega
      dual := δ
      artin_galois_eq_lem_924 := hδ
      D := D
      prop_fld_716 := hD }, rfl, ?_, ?_⟩
  · intro f hf
    simp only [hB]
    exact (h.fin f).1 ((core_arithmetic_eq_lem_9718 k K t f).2 hf)
  · intro f hf
    simp only [hB]
    exact sum_eq_lem_1228 ht h.toArtinGaloisNs2306 hd hf

end ArtinGaloisNs2778

theorem artin_galois_eq_lem_1848 : Corollaries.Curves.ArtinGaloisNs2778 := by
  intro k K _ _ _ _ hK t ht
  have h_le_hyp_5402 : ArtinGaloisStruct84 k K := artin_galois_eq_lem_950 k K hK
  obtain ⟨n, e, he, core_arithmetic_eq_lem_4516, hef⟩ := artin_galois_eq_lem_6992 k K h_le_hyp_5402 t ht
  obtain ⟨n', f, hf, matrix_eq_lem_1888, hfi⟩ := artin_galois_eq_lem_3046 k K h_le_hyp_5402 t ht
  obtain rfl : n' = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk he core_arithmetic_eq_lem_4516.ge)
    have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hf matrix_eq_lem_1888.ge)
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨ω, d, hω⟩ := matrix_det_ne_zero_lem_30 matrix_linear_eq_lem_12400 k K h_le_hyp_5402 t ht n' e f he core_arithmetic_eq_lem_4516 hef hf matrix_eq_lem_1888 hfi
  obtain ⟨ω', d', l₀, hN⟩ := matrix_linear_eq_lem_6992 core_arithmetic_eq_lem_2534 k K h_le_hyp_5402 t ht n' ω d hω
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := l₀.pos; omega⟩
  have h0 := ArtinGaloisNs2778.artin_galois_prop_lem_2004 hN (Equiv.swap 0 l₀)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h0
  exact ArtinGaloisNs2778.sum_eq_lem_1054 h_le_hyp_5402 ht h0

end Corollaries.Curves
