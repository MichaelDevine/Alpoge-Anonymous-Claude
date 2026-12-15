import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace MatrixLinearNs2858

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def tensor_liouville_le_lem_6 : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

theorem artin_galois_ne_zero_lem_4 (j : K →ₐ[k] k⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 ha) ((map_ne_zero j).2 hb)]

theorem artin_galois_eq_lem_18 (j : K →ₐ[k] k⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n * (j a).order := by
  rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]

theorem artin_galois_eq_lem_9850 (j : K →ₐ[k] k⸨X⸩) {a : K} (ha : a ≠ 0) : (j a⁻¹).order = -(j a).order := by
  have h := artin_galois_ne_zero_lem_4 j ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, HahnSeries.order_one] at h
  omega

theorem artin_galois_ne_zero_lem_566 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [AlgHom.commutes, LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

def submoduleIrredDef (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (tensor_liouville_le_lem_6 (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : f ≠ 0 := by
        rintro rfl
        rw [map_zero, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j f⁻¹).order
      rw [artin_galois_eq_lem_9850 j hf]
      omega

theorem artin_galois_iff_lem_114 (j : K →ₐ[k] k⸨X⸩) (f : K) : f ∈ submoduleIrredDef j ↔ 0 ≤ (j f).order := Iff.rfl

theorem artin_galois_iff_lem_806 (A : Subalgebra k K) (b : K) :
    IsIntegral A b ↔ ∀ P : ValuationSubring K, (A : Set K) ⊆ P → b ∈ P := by
  have h := iInf_valuationSubring_superset (K := K) (s := (A : Set K))
  have hc : Subring.closure (A : Set K) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have key : IsIntegral A b ↔ b ∈ (integralClosure A.toSubring K).toSubring := Iff.rfl
  rw [key, ← h, Subring.mem_iInf]
  exact ⟨fun H P hP => H ⟨P, hP⟩, fun H V => H V.1 V.2⟩

theorem matrix_linear_mem_lem_2510 (φ b : K) : IsIntegral (Algebra.adjoin k {φ}) b ↔
    ∀ P : ValuationSubring K, (∀ c, algebraMap k K c ∈ P) → φ ∈ P → b ∈ P := by
  rw [artin_galois_iff_lem_806]
  constructor
  · intro H P hk hφ
    apply H P
    let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := hk }
    have hS : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
    exact fun x hx => hS hx
  · intro H P hP
    exact H P (fun c => hP (Subalgebra.algebraMap_mem _ c)) (hP (Algebra.subset_adjoin rfl))

theorem matrix_linear_iff_lem_866 {i j : K →ₐ[k] k⸨X⸩} {h : K} : IsWittSubspaceExistsPred176 i j h ↔ IsWittSubspaceExistsPred176 j i h :=
  ⟨fun H P hk hj hi => H P hk hi hj, fun H P hk hj hi => H P hk hi hj⟩

theorem matrix_linear_ne_zero_lem_600 {i j : K →ₐ[k] k⸨X⸩} {e : ℕ} {f : K} (hd : IsWittSubspaceExistsPred84 i j e f) :
    f ≠ 0 := by
  obtain ⟨-, -, he, hi, -, -, -⟩ := hd
  rintro rfl
  rw [map_zero, HahnSeries.order_zero] at hi
  omega

theorem matrix_linear_prop_lem_2494 {i j : K →ₐ[k] k⸨X⸩} {e : ℕ} {f : K} (hd : IsWittSubspaceExistsPred84 i j e f) :
    IsWittSubspaceExistsPred84 j i e f⁻¹ := by
  have hf := matrix_linear_ne_zero_lem_600 hd
  obtain ⟨ht, hs, he, hi, hj, ho, ho'⟩ := hd
  refine ⟨hs, ht, he, ?_, ?_, matrix_linear_iff_lem_866.1 ho', ?_⟩
  · rw [artin_galois_eq_lem_9850 j hf, hj, neg_neg]
  · rw [artin_galois_eq_lem_9850 i hf, hi]
  · rw [inv_inv]
    exact matrix_linear_iff_lem_866.1 ho

theorem poly_ideal_iff_lem (P : ValuationSubring K) {a : K} {n : ℕ} (hn : 0 < n) : a ^ n ∈ P ↔ a ∈ P := by
  refine ⟨fun h => ?_, fun h => P.pow_mem h n⟩
  by_contra ha
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ P.zero_mem)
  have hinv : a⁻¹ ∈ P := (P.mem_or_inv_mem a).resolve_left ha
  apply ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : a = a ^ (m + 1) * a⁻¹ ^ m := by
    rw [pow_succ, inv_pow, mul_comm (a ^ m), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0),
      mul_one]
  rw [e]
  exact mul_mem h (P.pow_mem hinv _)

theorem matrix_linear_iff_lem_336 {i j : K →ₐ[k] k⸨X⸩} {u a : K} {n : ℕ} (hn : 0 < n) (hu : IsWittSubspaceExistsPred176 i j u)
    (hu' : IsWittSubspaceExistsPred176 i j u⁻¹) (hu0 : u ≠ 0) : IsWittSubspaceExistsPred176 i j (a ^ n * u) ↔ IsWittSubspaceExistsPred176 i j a := by
  constructor
  · intro H P hk h1 h2
    have e : a ^ n = a ^ n * u * u⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    rw [← poly_ideal_iff_lem P hn, e]
    exact mul_mem (H P hk h1 h2) (hu' P hk h1 h2)
  · intro H P hk h1 h2
    exact mul_mem (P.pow_mem (H P hk h1 h2) n) (hu P hk h1 h2)

theorem combinatorics_graph_le_of_fin_place_lem_2 (n : ℕ) (hn : 0 < n) (s t : ℤ) : 0 ≤ (n : ℤ) * s + t ↔ -(t / n) ≤ s := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [neg_le, Int.le_ediv_iff_mul_le hn']
  constructor <;> intro h <;> linarith

theorem abelian_heights_iff_of_mvpoly_poly_lem_2 {i j : K →ₐ[k] k⸨X⸩} {u a : K} {n : ℕ} (hn : 0 < n) (hu : IsWittSubspaceExistsPred176 i j u)
    (hu' : IsWittSubspaceExistsPred176 i j u⁻¹) (hu0 : u ≠ 0) :
    (IsWittSubspaceExistsPred176 i j (a ^ n * u) ∧ 0 ≤ (i (a ^ n * u)).order) ↔
      a = 0 ∨ IsWittSubspaceExistsPred176 i j a ∧ -((i u).order / n) ≤ (i a).order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [true_or, iff_true]
    rw [zero_pow hn.ne', zero_mul]
    exact ⟨fun P _ _ _ => P.zero_mem, by simp⟩
  · rw [matrix_linear_iff_lem_336 hn hu hu' hu0, artin_galois_ne_zero_lem_4 i (pow_ne_zero _ ha) hu0, artin_galois_eq_lem_18, combinatorics_graph_le_of_fin_place_lem_2 n hn]
    simp [ha]

end

theorem matrix_linear_iff_lem_156 {k L : Type} [Field k] [Field L] [Algebra k L] (φ x : L) (m : ℕ) :
    x ∈ IsSubmoduleCoeffWittLtPred k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) x ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (x / φ ^ m) := by
  let N : Submodule k L :=
    { carrier := {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
        IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)}
      zero_mem' := ⟨isIntegral_zero, by rw [zero_div]; exact isIntegral_zero⟩
      add_mem' := by
        rintro a b ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ ⟨hb1, hb2⟩
        refine ⟨polynomial_rings_lt_lem_106.add hb1, ?_⟩
        rw [add_div]
        exact matrix_linear_eq_lem_2406.add hb2
      smul_mem' := by
        rintro c a ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩
        refine ⟨polynomial_rings_lt_lem_106.smul c, ?_⟩
        rw [smul_div_assoc]
        exact matrix_linear_eq_lem_2406.smul c }
  have h : IsSubmoduleCoeffWittLtPred k φ m = N := Submodule.span_eq N
  rw [h]
  rfl

theorem card_dvd_lem_8 (n e : ℕ) (hn : 0 < n) :
    ((Finset.range n).filter (fun l => n ∣ l * e)).card = n.gcd e := by
  obtain ⟨n', e', matrix_linear_eq_lem_10524, hn', matrix_linear_eq_zero_lem_1192⟩ := Nat.exists_coprime n e
  set d := n.gcd e with hd
  have core_arithmetic_exists_lem_828 : 0 < d := Nat.gcd_pos_of_pos_left e hn
  have h_lt_hyp_1992 : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, zero_mul] at hn'
      omega
    · exact h
  have key : (Finset.range n).filter (fun l => n ∣ l * e) =
      (Finset.range d).map ⟨fun q => n' * q, fun a b h => Nat.eq_of_mul_eq_mul_left h_lt_hyp_1992 h⟩ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hl, hdvd⟩
      have h1 : n' ∣ l * e' := by
        rw [hn', matrix_linear_eq_zero_lem_1192, ← mul_assoc] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_right core_arithmetic_exists_lem_828 hdvd
      obtain ⟨q, rfl⟩ := matrix_linear_eq_lem_10524.dvd_of_dvd_mul_right h1
      refine ⟨q, ?_, rfl⟩
      rw [hn', mul_comm n' d] at hl
      exact Nat.lt_of_mul_lt_mul_left (a := n') (by rw [mul_comm n' d] at *; linarith)
    · rintro ⟨q, hq, rfl⟩
      show n' * q < n ∧ n ∣ n' * q * e
      refine ⟨?_, ?_⟩
      · rw [hn']
        nlinarith
      · rw [hn', matrix_linear_eq_zero_lem_1192]
        exact ⟨q * e', by ring⟩
  rw [key, Finset.card_map, Finset.card_range]

theorem matrix_linear_eq_of_sum_lem_32 (n e : ℕ) (hn : 0 < n) :
    ∑ l : Fin n, (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) = (n.gcd e : ℤ) - n := by
  have h_abs_hyp_36 : ∀ l : ℕ, ((l : ℤ) * e / n + (-((l : ℤ) * e)) / n) =
      -1 + (if n ∣ l * e then 1 else 0) := by
    intro l
    rw [Int.neg_ediv]
    have h : ((n : ℤ) ∣ (l : ℤ) * e) ↔ n ∣ l * e := by exact_mod_cast Int.natCast_dvd_natCast
    simp only [h, Int.sign_natCast_of_ne_zero hn.ne']
    split_ifs <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun l => ((l : ℤ) * e / n + (-((l : ℤ) * e)) / n)) n]
  simp only [h_abs_hyp_36, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_boole]
  rw [card_dvd_lem_8 n e hn]
  simp
  ring

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem matrix_linear_iff_lem_702 (hB : CoreArithmeticStruct334) [PerfectField k] {g e : ℕ} (hg : IsFinrankEventuallyPred k K g)
    {i j : K →ₐ[k] k⸨X⸩} {f : K} (hd : IsWittSubspaceExistsPred84 i j e f) (b : K) :
    (∀ P : ValuationSubring K, (∀ c, algebraMap k K c ∈ P) → f ∈ P → b ∈ P) ↔
      IsWittSubspaceExistsPred176 i j b ∧ 0 ≤ (i b).order := by
  obtain ⟨core_arithmetic_le_of_exp_norm_lem, -, he, hi, hj, ho, -⟩ := hd
  constructor
  · intro H
    refine ⟨fun P hk h1 h2 => H P hk (ho P hk h1 h2), ?_⟩
    refine H (submoduleIrredDef i) (fun c => ?_) ?_
    · rw [artin_galois_iff_lem_114, artin_galois_ne_zero_lem_566]
    · rw [artin_galois_iff_lem_114, hi]
      positivity
  · rintro ⟨h_eq_hyp_9796, hib⟩ P hk hf
    by_cases h1 : ∃ y ∈ P, (i y).order < 0
    · by_cases h2 : ∃ y ∈ P, (j y).order < 0
      · exact h_eq_hyp_9796 P hk h1 h2
      · exfalso
        apply h2
        exact ⟨f, hf, by rw [hj]; omega⟩
    · simp only [not_exists, not_and, not_lt] at h1
      exact (hB.prime_abs_eq_lem k K g i hg core_arithmetic_le_of_exp_norm_lem).2 P hk h1 b hib

end

end MatrixLinearNs2858

theorem matrix_linear_eq_lem_2704 : IsWittSubspaceEqPred248 := by
  intro hB par two k K K' _ _ _ _ _ _ _ g g' n e f w i j hk hn hg hd hr hg'
  classical
  have := hk
  have core_arithmetic_le_lem_1142 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact absurd (by rw [h, Nat.cast_zero]) hn
    · exact h
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := MatrixLinearNs2858.matrix_linear_ne_zero_lem_600 hd
  obtain ⟨core_arithmetic_le_of_exp_norm_lem, h_step_hyp_17044, he, hi, hj, ho, ho'⟩ := id hd
  obtain ⟨hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := id hr
  have : Module.Finite K K' := Module.finite_of_finrank_pos (by rw [h_le_hyp_7358]; exact core_arithmetic_le_lem_1142)
  have hint : IsIntegral K w := IsIntegral.of_finite K w
  have IsPolyCoeffNatDegLePred6 : (minpoly K w).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hint, core_arithmetic_exists_lem_718, IntermediateField.finrank_top', h_le_hyp_7358]
  have li : LinearIndependent K (fun l : Fin n => w ^ (l : ℕ)) := by
    have h := linearIndependent_pow (K := K) w
    rw [IsPolyCoeffNatDegLePred6] at h
    exact h
  have : Nonempty (Fin n) := ⟨⟨0, core_arithmetic_le_lem_1142⟩⟩
  let bas : Module.Basis (Fin n) K K' :=
    basisOfLinearIndependentOfCardEqFinrank li (by rw [Fintype.card_fin, h_le_hyp_7358])
  have artin_galois_eq_lem_1764 : ∀ l, bas l = w ^ (l : ℕ) := fun l =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li _) l
  let Φ : (Fin n → K) →ₗ[k] K' := (bas.equivFun.symm.toLinearMap).restrictScalars k
  have hΦ : ∀ a, Φ a = ∑ l, a l • w ^ (l : ℕ) := by
    intro a
    show bas.equivFun.symm a = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [artin_galois_eq_lem_1764]
  have h_inj_hyp_260 : Function.Injective Φ := bas.equivFun.symm.injective
  have h_surj_hyp_62 : ∀ x, Φ (bas.equivFun x) = x := bas.equivFun.symm_apply_apply
  have h_step_hyp_15192 : ∀ (m : ℕ) (a : Fin n → K), Φ a ∈ IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m ↔
      ∀ l : Fin n, IsIntegral (Algebra.adjoin k {f}) (a l ^ n * f ^ (l : ℕ)) ∧
        IsIntegral (Algebra.adjoin k {f⁻¹}) ((a l / f ^ m) ^ n * f ^ (l : ℕ)) := by
    intro m a
    have e2 : (∑ l, a l • w ^ (l : ℕ)) / (algebraMap K K' f) ^ m =
        ∑ l, (a l / f ^ m) • w ^ (l : ℕ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_div₀, map_pow]
      ring
    rw [MatrixLinearNs2858.matrix_linear_iff_lem_156, hΦ, e2, par k K K' n f f w a hn hr,
      show (algebraMap K K' f)⁻¹ = algebraMap K K' f⁻¹ from (map_inv₀ _ _).symm,
      par k K K' n f f⁻¹ w _ hn hr]
    exact forall_and.symm
  let W : ℕ → Fin n → Submodule k K := fun m l =>
    Submodule.comap (Φ.comp (LinearMap.single k (fun _ : Fin n => K) l))
      (IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m)
  have hW : ∀ m l c, c ∈ W m l ↔ IsIntegral (Algebra.adjoin k {f}) (c ^ n * f ^ (l : ℕ)) ∧
      IsIntegral (Algebra.adjoin k {f⁻¹}) ((c / f ^ m) ^ n * f ^ (l : ℕ)) := by
    intro m l c
    show Φ (Pi.single l c) ∈ IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m ↔ _
    rw [h_step_hyp_15192]
    constructor
    · intro h
      simpa using h l
    · intro h l'
      by_cases hl : l' = l
      · subst hl
        simpa using h
      · rw [Pi.single_eq_of_ne hl, zero_pow core_arithmetic_le_lem_1142.ne', zero_mul, zero_div, zero_pow core_arithmetic_le_lem_1142.ne',
          zero_mul]
        exact ⟨isIntegral_zero, isIntegral_zero⟩
  have h_step_hyp_20288 : ∀ l : ℕ, IsWittSubspaceExistsPred176 i j (f ^ l) ∧ IsWittSubspaceExistsPred176 i j (f ^ l)⁻¹ := fun l =>
    ⟨fun P hk h1 h2 => pow_mem (ho P hk h1 h2) l,
      fun P hk h1 h2 => by rw [← inv_pow]; exact pow_mem (ho' P hk h1 h2) l⟩
  let tensorLiouvilleDef_56 : ℕ → ℕ → K := fun m l => f ^ l * ((f ^ m)⁻¹) ^ n
  have hu₂ : ∀ m l, IsWittSubspaceExistsPred176 j i (tensorLiouvilleDef_56 m l) ∧ IsWittSubspaceExistsPred176 j i (tensorLiouvilleDef_56 m l)⁻¹ ∧ tensorLiouvilleDef_56 m l ≠ 0 := by
    intro m l
    refine ⟨fun P hk h1 h2 => ?_, fun P hk h1 h2 => ?_, ?_⟩
    · have a := ho P hk h2 h1
      have b := ho' P hk h2 h1
      exact mul_mem (pow_mem a l) (pow_mem (by rw [← inv_pow]; exact pow_mem b m) n)
    · have a := ho P hk h2 h1
      have b := ho' P hk h2 h1
      have matrix_linear_eq_lem_662 : (tensorLiouvilleDef_56 m l)⁻¹ = f⁻¹ ^ l * (f ^ m) ^ n := by
        simp only [tensorLiouvilleDef_56, mul_inv, inv_pow, inv_inv]
      rw [matrix_linear_eq_lem_662]
      exact mul_mem (pow_mem b l) (pow_mem (pow_mem a m) n)
    · exact mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_zero_lem_46) (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ core_arithmetic_eq_zero_lem_46)))
  have hI1 : ∀ (l : ℕ) c, IsIntegral (Algebra.adjoin k {f}) (c ^ n * f ^ l) ↔
      c = 0 ∨ IsWittSubspaceExistsPred176 i j c ∧ -((i (f ^ l)).order / n) ≤ (i c).order := by
    intro l c
    rw [MatrixLinearNs2858.matrix_linear_mem_lem_2510, MatrixLinearNs2858.matrix_linear_iff_lem_702 hB hg hd]
    exact MatrixLinearNs2858.abelian_heights_iff_of_mvpoly_poly_lem_2 core_arithmetic_le_lem_1142 (h_step_hyp_20288 l).1 (h_step_hyp_20288 l).2 (pow_ne_zero _ core_arithmetic_eq_zero_lem_46)
  have hI2 : ∀ (m l : ℕ) c, IsIntegral (Algebra.adjoin k {f⁻¹}) ((c / f ^ m) ^ n * f ^ l) ↔
      c = 0 ∨ IsWittSubspaceExistsPred176 i j c ∧ -((j (tensorLiouvilleDef_56 m l)).order / n) ≤ (j c).order := by
    intro m l c
    have matrix_linear_eq_lem_9940 : (c / f ^ m) ^ n * f ^ l = c ^ n * tensorLiouvilleDef_56 m l := by
      simp only [tensorLiouvilleDef_56]
      rw [div_pow, div_eq_mul_inv, inv_pow]
      ring
    rw [matrix_linear_eq_lem_9940, MatrixLinearNs2858.matrix_linear_mem_lem_2510, MatrixLinearNs2858.matrix_linear_iff_lem_702 hB hg (MatrixLinearNs2858.matrix_linear_prop_lem_2494 hd),
      MatrixLinearNs2858.abelian_heights_iff_of_mvpoly_poly_lem_2 core_arithmetic_le_lem_1142 (hu₂ m l).1 (hu₂ m l).2.1 (hu₂ m l).2.2,
      MatrixLinearNs2858.matrix_linear_iff_lem_866 (i := j)]
  have h_step_hyp_33888 : ∀ m (l : Fin n) c, c ∈ W m l ↔ c = 0 ∨ IsWittSubspaceExistsPred176 i j c ∧
      -((i (f ^ (l : ℕ))).order / n) ≤ (i c).order ∧
        -((j (tensorLiouvilleDef_56 m l)).order / n) ≤ (j c).order := by
    intro m l c
    rw [hW, hI1, hI2]
    tauto
  have hα : ∀ l : ℕ, (i (f ^ l)).order = (l : ℤ) * e := by
    intro l
    rw [MatrixLinearNs2858.artin_galois_eq_lem_18, hi]
  have hβ : ∀ m l : ℕ, (j (tensorLiouvilleDef_56 m l)).order / n = (-((l : ℤ) * e)) / n + m * e := by
    intro m l
    have h : (j (tensorLiouvilleDef_56 m l)).order = -((l : ℤ) * e) + n * (m * e) := by
      simp only [tensorLiouvilleDef_56]
      rw [MatrixLinearNs2858.artin_galois_ne_zero_lem_4 j (pow_ne_zero _ core_arithmetic_eq_zero_lem_46)
          (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ core_arithmetic_eq_zero_lem_46))),
        MatrixLinearNs2858.artin_galois_eq_lem_18, MatrixLinearNs2858.artin_galois_eq_lem_18, MatrixLinearNs2858.artin_galois_eq_lem_9850 j (pow_ne_zero _ core_arithmetic_eq_zero_lem_46),
        MatrixLinearNs2858.artin_galois_eq_lem_18, hj]
      ring
    rw [h, Int.add_mul_ediv_left _ _ (by exact_mod_cast core_arithmetic_le_lem_1142.ne')]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ l : Fin n, ∀ᶠ m : ℕ in atTop, FiniteDimensional k (W m l) ∧
      (finrank k (W m l) : ℤ) + g =
        ((l : ℕ) : ℤ) * e / n + ((-(((l : ℕ) : ℤ) * e)) / n + m * e) + 1 := by
    intro l
    obtain ⟨B, hB'⟩ := Filter.eventually_atTop.1 (two k K g j hg h_step_hyp_17044 i e f hd
      (((l : ℕ) : ℤ) * e / n))
    refine Filter.eventually_atTop.2 ⟨(B - (-(((l : ℕ) : ℤ) * e)) / n).toNat, fun m hm => ?_⟩
    have hm' : B ≤ (-(((l : ℕ) : ℤ) * e)) / n + m * e := by
      have h1 := Int.self_le_toNat (B - (-(((l : ℕ) : ℤ) * e)) / n)
      have h2 : ((B - (-(((l : ℕ) : ℤ) * e)) / n).toNat : ℤ) ≤ m := by exact_mod_cast hm
      have h3 : (m : ℤ) ≤ m * e := by
        have : (1 : ℤ) ≤ e := by exact_mod_cast he
        nlinarith
      linarith
    refine hB' _ hm' (W m l) fun c => ?_
    rw [h_step_hyp_33888, hα, hβ]
  have hnc : algebraMap K K' f ∉ (algebraMap k K').range := by
    rintro ⟨c, hc⟩
    rw [IsScalarTower.algebraMap_apply k K K'] at hc
    have h := (algebraMap K K').injective hc
    have h2 := MatrixLinearNs2858.artin_galois_ne_zero_lem_566 i c
    rw [h, hi] at h2
    omega
  obtain ⟨-, -, h_step_hyp_38134⟩ := hg'.2 _ hnc
  have hdim : ∀ m, (∀ l, FiniteDimensional k (W m l)) →
      finrank k (IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m) = ∑ l, finrank k (W m l) := by
    intro m hfin
    let Ψ : (∀ l, W m l) →ₗ[k] K' :=
      Φ.comp (LinearMap.pi fun l => (W m l).subtype.comp (LinearMap.proj l))
    have hΨ : ∀ a, Ψ a = Φ (fun l => (a l : K)) := fun a => rfl
    have hinj : Function.Injective Ψ := by
      intro a b hab
      rw [hΨ, hΨ] at hab
      funext l
      exact Subtype.ext (congrFun (h_inj_hyp_260 hab) l)
    have hrange : LinearMap.range Ψ = IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        rw [hΨ, h_step_hyp_15192]
        exact fun l => (hW m l _).1 (a l).2
      · intro hx
        refine ⟨fun l => ⟨bas.equivFun x l,
          (hW m l _).2 (((h_step_hyp_15192 m _).1 (by rw [h_surj_hyp_62]; exact hx)) l)⟩, ?_⟩
        rw [hΨ]
        exact h_surj_hyp_62 x
    have : ∀ l, Module.Finite k (W m l) := hfin
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all.2 matrix_linear_eq_of_mvpoly_poly_lem_12).and h_step_hyp_38134)
  set D := finrank k⟮algebraMap K K' f⟯ K' with hD
  set S : ℤ := ∑ l : Fin n, (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) with h_step_hyp_43226
  have hS : S = (n.gcd e : ℤ) - n := MatrixLinearNs2858.matrix_linear_eq_of_sum_lem_32 n e core_arithmetic_le_lem_1142
  have hE : ∀ m, N ≤ m → S + n * ((m : ℤ) * e + 1 - g) + g' = m * D + 1 := by
    intro m hm
    obtain ⟨h1, h2⟩ := hN m hm
    have hl : ∀ l : Fin n, (finrank k (W m l) : ℤ) =
        (((l : ℕ) : ℤ) * e / n + (-(((l : ℕ) : ℤ) * e)) / n) + ((m : ℤ) * e + 1 - g) := by
      intro l
      linarith [(h1 l).2]
    have h3 : (finrank k (IsSubmoduleCoeffWittLtPred k (algebraMap K K' f) m) : ℤ) + g' = m * D + 1 := by
      exact_mod_cast h2
    rw [hdim m fun l => (h1 l).1] at h3
    push_cast at h3
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [h_step_hyp_43226]
    linarith
  have PolynomialRingsNs1206 := hE N le_rfl
  have CoreArithmeticNs3744 := hE (N + 1) (Nat.le_succ N)
  push_cast at CoreArithmeticNs3744
  have hfin : (g' : ℤ) + n.gcd e = n * g + 1 := by
    linear_combination PolynomialRingsNs1206 - (N : ℤ) * (CoreArithmeticNs3744 - PolynomialRingsNs1206) - hS
  exact_mod_cast hfin

end Arithmetic2.MilnorWood.ArtinGaloisNs490
