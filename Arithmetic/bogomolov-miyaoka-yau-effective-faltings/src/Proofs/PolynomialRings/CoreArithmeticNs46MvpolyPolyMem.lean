import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1696Sum192

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

open PolynomialRingsNs50 PolynomialRingsNs1078 PolynomialRingsNs1250 MatrixLinearNs1696

variable {L : Type} [Field L] {g : ℕ}

private theorem mvpoly_poly_mem_lem_140 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvpoly_poly_eq_lem_1940 {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, mvpoly_poly_mem_lem_140 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, mvpoly_poly_mem_lem_140 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have core_arithmetic_eq_lem_15176 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, core_arithmetic_eq_lem_15176]
  have core_arithmetic_eq_lem_15176 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, core_arithmetic_eq_lem_15176]
  rfl

private theorem artin_galois_mem_lem_482 {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem witt_subspace_mem_of_zmod_lem {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) : C.polynomial_rings_eq_lem_74 b ∈ C.ring :=
  C.ring.add_mem (artin_galois_mem_lem_482 C _) (C.ring.sum_mem fun _ _ => core_arithmetic_mem_lem_1086 _ _ (artin_galois_mem_lem_482 C _))

private theorem polynomial_rings_prop_lem_1166 {R : Type} [CommRing R] {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : CoreArithmeticEchelonNs2 a (C.polynomial_rings_eq_lem_74 b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, MatrixLinearNs2618.coeff_eq_lem_162 hC (MatrixLinearNs2618.coeff_eq_lem_112 hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem sum_mem_lem_84 (C : CoreArithmeticNs2430 L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.polynomial_rings_eq_lem_74 b, witt_subspace_mem_of_zmod_lem C b⟩ : C.ring) = sumDef_192 C a + ∑ j, b j • sumDef_192 C j := by
  apply Subtype.ext
  simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, sumDef_192, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus.polynomial_rings_eq_lem_646]
  exact (Algebra.smul_def _ _).symm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_684 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : IsMvpolyPolySuppEqZeroPred a b y z F) : IsCoeffMvpolyPolyEqZeroPred a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_154 (hS : WittSubspaceNs56) (h_step_hyp_39002 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z)
    (h_step_hyp_36306 : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : IsCoeffMvpolyPolyEqZeroPred a b y z F) :
    IsMvpolyPolySuppEqZeroPred a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_step_hyp_36306 hzC
  rwa [(h_step_hyp_39002 L a b y z ha hb hab hy hz).1.unique hF (polynomial_rings_prop_of_mvpoly_poly_lem_684 hG)]

private theorem polynomial_rings_prop_of_coeff_lem_10 {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : CoreArithmeticEchelonNs2 q y) (hf : CoreArithmeticEchelonNs2 r f) (hP : P < q + r) :
    CoreArithmeticEchelonNs2 (q + r) (w + y * f) := by
  have hm := MatrixLinearNs2618.core_arithmetic_prop_lem_2280 hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem artin_galois_mem_of_mvpoly_poly_lem [IsAlgClosed L] (hSR : MatrixLinearNs602) {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : CoreArithmeticEchelonNs2 a y.1)
    (hz : CoreArithmeticEchelonNs2 b z.1) {F : MvPolynomial (Fin 2) L} (hF : IsMvpolyPolySuppEqZeroPred a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem ideal_sum_le_lem {C : CoreArithmeticNs2430 L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (det_exists_lem_30 : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(sumDef_192 C a + ∑ j, τ j • sumDef_192 C j) -
      algebraMap L C.ring (χ (sumDef_192 C a + ∑ j, τ j • sumDef_192 C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine ideal_le_lem_24 χ hy₀ det_exists_lem_30 hk ?_
  set e : ℕ → C.ring := fun j => sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • sumDef_192 C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (sumDef_192 C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have core_arithmetic_eq_lem_15176 : χ (sumDef_192 C a + ∑ j, τ j • sumDef_192 C j) =
      χ (sumDef_192 C a) + ∑ j : Fin a, τ j * χ (sumDef_192 C j) := by
    simp [map_sum]
  have key : (sumDef_192 C a + ∑ j, τ j • sumDef_192 C j) -
      algebraMap L C.ring (χ (sumDef_192 C a + ∑ j, τ j • sumDef_192 C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, core_arithmetic_eq_lem_15176]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem polynomial_rings_le_lem_1442 (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem polynomial_rings_eq_lem_2198 : IsCoreArithmeticEqPred1048 := by
  intro h_step_hyp_49970 h_step_hyp_39002 L _ _ g C t hg h_step_hyp_47216 ht hC
  classical
  have hS := h_step_hyp_49970.core_arithmetic_eq_lem_24118
  have hSR := h_step_hyp_49970.core_arithmetic_eq_lem_23980
  obtain ⟨h1, h2, h3⟩ := (h_step_hyp_49970.val_fld_1982 g).1 L C hC
  obtain ⟨h_step_hyp_49394, prop_fld_1538, hK, hlt, hsum, hMN⟩ := polynomial_rings_le_lem_1442 hg
  set M := 4 * g ^ 2 - 1 with h_step_hyp_22732
  set K := 12 * M + 1 with h_step_hyp_26958
  set N := (4 * g + 2) ^ 4 with h_step_hyp_57466
  have coeff_ne_zero_of_val_lem : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk h_le_hyp_13218 h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_le_hyp_13218
    apply h_step_hyp_47216
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have h_ne_zero_hyp_354 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply coeff_ne_zero_of_val_lem (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have h_le_hyp_13506 : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_7792 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (coeff_ne_zero_of_val_lem _ (by omega) h_le_hyp_13506).isUnit
  have h_coprime_eq_hyp_4 : (2 * g).Coprime (2 * g + 1) := by simp
  have h_coprime_hyp_34 : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have h_coprime_hyp_28 : M.Coprime (13 * M + 1) := by simp
  have h_le_hyp_11368 : CoreArithmeticEchelonNs2 (2 * g) (C.f (2 * g)) := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC le_rfl
  have val_fld_588 : CoreArithmeticEchelonNs2 (2 * g + 1) (C.f (2 * g + 1)) := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega)
  have hfK : CoreArithmeticEchelonNs2 K (C.f K) := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC hK
  have h_step_hyp_32508 : ∀ F₁, IsCoeffMvpolyPolyEqZeroPred (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      CoreArithmeticEchelonNs2 M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [h_step_hyp_49394]
    exact ((h_step_hyp_39002 L _ _ _ _ (by omega) (by omega) h_coprime_eq_hyp_4 h_le_hyp_11368 val_fld_588).2 F₁ hF₁).2.1 t ht
  have h_norm_le_hyp_160 : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), IsMvpolyPolySuppEqZeroPred (4 * g + 2) (4 * g + 3) (C.polynomial_rings_eq_lem_74 b) (C.polynomial_rings_eq_lem_74 b') F₂ → CoreArithmeticEchelonNs2 M y →
      CoreArithmeticEchelonNs2 (13 * M + 1) (MvPolynomial.aeval ![C.polynomial_rings_eq_lem_74 b, C.polynomial_rings_eq_lem_74 b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := mvpoly_poly_deriv_prop_lem (by omega) hu2 (polynomial_rings_prop_lem_1166 hC (by omega) b)
      (polynomial_rings_prop_lem_1166 hC (by omega) b') hF₂
    rw [← hsum]
    refine polynomial_rings_prop_of_coeff_lem_10 (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, h_step_hyp_11274, h_eq_hyp_4166⟩, hd⟩
    have h_mem_hyp_2592 := polynomial_rings_prop_lem_1166 hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := polynomial_rings_prop_lem_1166 hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := polynomial_rings_prop_of_mvpoly_poly_lem_154 hS h_step_hyp_39002 hC (by omega) (by omega) h_coprime_eq_hyp_4 h_le_hyp_11368 val_fld_588 (artin_galois_mem_lem_482 C _) (artin_galois_mem_lem_482 C _) hF₁
    have hR₂ := polynomial_rings_prop_of_mvpoly_poly_lem_154 hS h_step_hyp_39002 hC (by omega) (by omega) h_coprime_hyp_34 h_mem_hyp_2592 hZ2 (witt_subspace_mem_of_zmod_lem C _)
      (witt_subspace_mem_of_zmod_lem C _) hF₂
    have hP1 := mvpoly_poly_mem_lem_140 C.ring (artin_galois_mem_lem_482 C (2 * g)) (artin_galois_mem_lem_482 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := mvpoly_poly_mem_lem_140 C.ring (witt_subspace_mem_of_zmod_lem C fun h => ((b h : ℕ) : L)) (witt_subspace_mem_of_zmod_lem C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have h_step_hyp_36306 : y ∈ C.ring := hy ▸ core_arithmetic_mem_lem_1086 _ t hP1
    have h_step_hyp_56996 : CoreArithmeticEchelonNs2 M y := hy ▸ h_step_hyp_32508 F₁ hF₁
    have h_norm_sum_le_hyp_2 := h_norm_le_hyp_160 _ _ F₂ y hR₂ h_step_hyp_56996
    have hzC := C.ring.add_mem hW (C.ring.mul_mem h_step_hyp_36306 (artin_galois_mem_lem_482 C K))
    have h_le_hyp_12424 := polynomial_rings_prop_of_mvpoly_poly_lem_154 hS h_step_hyp_39002 hC prop_fld_1538 (by omega) h_coprime_hyp_28 h_step_hyp_56996 h_norm_sum_le_hyp_2 h_step_hyp_36306 hzC h_step_hyp_11274
    have h_eq_hyp_8150 := hSR L g M (13 * M + 1) C ⟨y, h_step_hyp_36306⟩ ⟨_, hzC⟩ F₃ hC prop_fld_1538 (by omega) h_coprime_hyp_28 h_step_hyp_56996 h_norm_sum_le_hyp_2 h_le_hyp_12424
    refine h1.2 fun χ => ?_
    by_cases h_step_hyp_14052 : χ ⟨y, h_step_hyp_36306⟩ = 0
    · refine artin_galois_mem_of_mvpoly_poly_lem hSR hC (by omega) (by omega) h_coprime_hyp_34 (y := ⟨_, witt_subspace_mem_of_zmod_lem C _⟩)
        (z := ⟨_, witt_subspace_mem_of_zmod_lem C _⟩) h_mem_hyp_2592 hZ2 hR₂ χ ?_
      rw [← mvpoly_poly_eq_lem_1940 C.ring χ (witt_subspace_mem_of_zmod_lem C _) (witt_subspace_mem_of_zmod_lem C _)]
      intro h0
      apply hd
      rw [h_eq_hyp_4166]
      refine h_eq_hyp_8150.1.2 ⟨χ, h_step_hyp_14052, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, h_step_hyp_36306⟩ * ⟨C.f K, artin_galois_mem_lem_482 C K⟩ := rfl
      rw [this, map_add, map_mul, h0, h_step_hyp_14052, zero_mul, add_zero]
    · refine artin_galois_mem_of_mvpoly_poly_lem hSR hC (by omega) (by omega) h_coprime_eq_hyp_4 (y := ⟨_, artin_galois_mem_lem_482 C _⟩)
        (z := ⟨_, artin_galois_mem_lem_482 C _⟩) h_le_hyp_11368 val_fld_588 hR₁ χ ?_
      rw [← mvpoly_poly_eq_lem_1940 C.ring χ (artin_galois_mem_lem_482 C _) (artin_galois_mem_lem_482 C _)]
      intro h0
      apply h_step_hyp_14052
      have : (⟨y, h_step_hyp_36306⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, Genus.polynomial_rings_eq_lem_646]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro h_le_hyp_2146
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_coprime_eq_hyp_4 h_le_hyp_11368 val_fld_588).2.2.2 g C inferInstance hC
      (artin_galois_mem_lem_482 C _) (artin_galois_mem_lem_482 C _)
    have hP1 := mvpoly_poly_mem_lem_140 C.ring (artin_galois_mem_lem_482 C (2 * g)) (artin_galois_mem_lem_482 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, core_arithmetic_mem_lem_1086 _ t hP1⟩ with hyr
    have h_step_hyp_56996 : CoreArithmeticEchelonNs2 M yr.1 := h_step_hyp_32508 F₁ (polynomial_rings_prop_of_mvpoly_poly_lem_684 hR₁)
    obtain ⟨hy1, hy2⟩ := matrix_linear_ne_zero_lem_98 h_step_hyp_56996
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have h_finite_hyp_12 : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := h_finite_hyp_12.toFinset with h_step_hyp_32496
    have hZc : Z.card ≤ M := by
      rw [h_finite_hyp_12.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ det_exists_lem_30 using h1.1 h_le_hyp_2146
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => matrix_linear_mem_of_ideal_lem_30 χ (hy₀ χ) (det_exists_lem_30 χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! core_arithmetic_eq_lem_7230
      apply h2 χ
      refine (ideal_le_lem_50 hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [core_arithmetic_eq_lem_7230 j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := sum_ne_zero_of_card_lem h_ne_zero_hyp_354 Z (hZc.trans h_le_hyp_7792) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun core_arithmetic_eq_lem_15176 => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun core_arithmetic_eq_lem_15176 ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set h_step_hyp_52510 : C.ring := ⟨C.polynomial_rings_eq_lem_74 bL, witt_subspace_mem_of_zmod_lem C bL⟩ with h_step_hyp_13418
    have h_step_hyp_50784 : h_step_hyp_52510 = sumDef_192 C (4 * g + 2) + ∑ j, bL j • sumDef_192 C j := sum_mem_lem_84 C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {h_step_hyp_52510 - algebraMap L C.ring (χ h_step_hyp_52510)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [h_step_hyp_50784]
      exact ideal_sum_le_lem χ (hy₀ χ) (det_exists_lem_30 χ) (c χ) (hc χ) bL (hτ χ hχ)
    have h_step_hyp_47616 : CoreArithmeticEchelonNs2 (4 * g + 2) h_step_hyp_52510.1 := polynomial_rings_prop_lem_1166 hC (by omega) bL
    have h_step_hyp_26934 : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' h_step_hyp_52510 = χ h_step_hyp_52510 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := matrix_linear_ne_zero_lem_98 (matrix_linear_prop_lem_854 (by omega) h_step_hyp_47616 (χ h_step_hyp_52510))
      have hQ' := h3 (4 * g + 2) (h_step_hyp_52510 - algebraMap L C.ring (χ h_step_hyp_52510)) (fun h => hw1 (congrArg Subtype.val h)) core_arithmetic_exists_lem_718
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T h_mem_hyp_1064 hT using h_step_hyp_26934
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with h_step_hyp_50862
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (h_mem_hyp_1064 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := sum_ne_zero_of_card_lem h_ne_zero_hyp_354 P hPc
      (fun p => p.2 (sumDef_192 C (4 * g + 3)) - p.1 (sumDef_192 C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (sumDef_192 C j) - p.1 (sumDef_192 C j)) (fun p hp => Or.inr fun core_arithmetic_eq_lem_15176 => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply matrix_linear_eq_lem_10874 hC
        intro j hj
        have := congrFun core_arithmetic_eq_lem_15176 ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set h_step_hyp_24518 : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with h_step_hyp_14362
    set h_step_hyp_42848 : C.ring := ⟨C.polynomial_rings_eq_lem_74 h_step_hyp_24518, witt_subspace_mem_of_zmod_lem C h_step_hyp_24518⟩ with h_le_hyp_2950
    have h_step_hyp_62904 : CoreArithmeticEchelonNs2 (4 * g + 3) h_step_hyp_42848.1 := polynomial_rings_prop_lem_1166 hC (by omega) h_step_hyp_24518
    have h_step_hyp_31460 : ∀ ψ : C.ring →ₐ[L] L,
        ψ h_step_hyp_42848 = ψ (sumDef_192 C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (sumDef_192 C j) * h_step_hyp_24518 j := by
      intro ψ
      have h_step_hyp_23826 : h_step_hyp_42848 = sumDef_192 C (4 * g + 3) + ∑ j, h_step_hyp_24518 j • sumDef_192 C j := sum_mem_lem_84 C h_step_hyp_24518
      rw [h_step_hyp_23826, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' h_step_hyp_52510 = χ h_step_hyp_52510 → χ' h_step_hyp_42848 = χ h_step_hyp_42848 → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [h_step_hyp_31460, h_step_hyp_31460] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (sumDef_192 C j) - χ (sumDef_192 C j)) * h_step_hyp_24518 j =
          ∑ j : Fin (4 * g + 3), χ' (sumDef_192 C j) * h_step_hyp_24518 j - ∑ j : Fin (4 * g + 3), χ (sumDef_192 C j) * h_step_hyp_24518 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_coprime_hyp_34 h_step_hyp_47616 h_step_hyp_62904).2.2.2 g C inferInstance hC
      h_step_hyp_52510.2 h_step_hyp_42848.2
    have hW := mvpoly_poly_mem_lem_140 C.ring h_step_hyp_52510.2 h_step_hyp_42848.2 (MvPolynomial.pderiv 1 F₂)
    have h_norm_sum_le_hyp_2 := h_norm_le_hyp_160 bL h_step_hyp_24518 F₂ yr.1 hR₂ h_step_hyp_56996
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (artin_galois_mem_lem_482 C K))
    obtain ⟨F₃, h_le_hyp_12424⟩ := (hS.relation L _ _ _ _ prop_fld_1538 (by omega) h_coprime_hyp_28 h_step_hyp_56996 h_norm_sum_le_hyp_2).2.2.2 g C inferInstance hC yr.2 hzC
    have h_eq_hyp_8150 := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC prop_fld_1538 (by omega) h_coprime_hyp_28 h_step_hyp_56996 h_norm_sum_le_hyp_2 h_le_hyp_12424
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, polynomial_rings_prop_of_mvpoly_poly_lem_684 hR₁, polynomial_rings_prop_of_mvpoly_poly_lem_684 hR₂, rfl,
        polynomial_rings_prop_of_mvpoly_poly_lem_684 h_le_hyp_12424, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, h_step_hyp_14052, h_eq_hyp_8760⟩ := h_eq_hyp_8150.1.1 h0
    have h_mem_hyp_2582 : χ ∈ Z := by
      rw [h_step_hyp_32496, Set.Finite.mem_toFinset]
      exact h_step_hyp_14052
    have h_step_hyp_57664 : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, artin_galois_mem_lem_482 C K⟩ := rfl
      rw [this, map_add, map_mul, h_step_hyp_14052, zero_mul, add_zero] at h_eq_hyp_8760
      exact h_eq_hyp_8760
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ h_step_hyp_52510, χ h_step_hyp_42848] (MvPolynomial.pderiv 1 F₂) :=
      mvpoly_poly_eq_lem_1940 C.ring χ h_step_hyp_52510.2 h_step_hyp_42848.2 _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h_step_hyp_57664
    exact ((hSR L g _ _ C h_step_hyp_52510 h_step_hyp_42848 F₂ hC (by omega) (by omega) h_coprime_hyp_34 h_step_hyp_47616 h_step_hyp_62904 hR₂).2 χ).2
      ⟨hsep χ h_mem_hyp_2582, hgen χ h_mem_hyp_2582⟩ h_step_hyp_57664

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
