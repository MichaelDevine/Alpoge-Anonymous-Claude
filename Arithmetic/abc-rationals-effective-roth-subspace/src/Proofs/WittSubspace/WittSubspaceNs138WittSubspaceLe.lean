import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart4
import Proofs.WittSubspace.WittSubspaceNs972Prime100
import Proofs.WittSubspace.WittSubspaceWeightsNs12WeightsWittSubspaceEq

open MvPolynomial
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.PolynomialRingsNs1992 (polynomialRingsDef_1092)

private theorem witt_subspace_le_lem_266 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem witt_subspace_le_lem_124 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    polynomialRingsDef_1092 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ coreArithmeticDef_1626 a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have artin_galois_eq_lem_782 : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have mvpoly_poly_tot_deg_le_lem_206 : polynomialRingsDef_1092 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold polynomialRingsDef_1092
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have matrix_linear_le_lem_250 : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have core_arithmetic_eq_lem_23628 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h_dvd_hyp_98 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h_dvd_hyp_98.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := core_arithmetic_eq_lem_23628
  have matrix_linear_eq_lem_5150 : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h_eq_hyp_32 := witt_subspace_le_lem_266 (s + 1) m
    have h_step_hyp_48100 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_step_hyp_13094 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc polynomialRingsDef_1092 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_5150
    _ = coreArithmeticDef_1626 a k := by rw [hA]; rfl

private theorem witt_subspace_le_lem_620 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : G b ≤ G^[9] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : coreArithmeticDef_1626 a x ≤ G x := hG.2 x
    unfold coreArithmeticDef_1626 at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G b)

private theorem witt_subspace_mem_of_prime_inj_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ} (hA : A ∈ submoduleAbsDef_16
        p _ K 1 γ) :
    rename (WittSubspaceNs972.primeDef_100 n e) A ∈ submoduleAbsDef_16 p _ K 1 γ := by
  refine supp_iff_lem_32.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := WittSubspaceNs972.supp_exists_of_mvpoly_poly_lem_10 he hb
  rw [WittSubspaceNs972.witt_subspace_eq_lem_2562, Pi.one_comp]
  exact supp_iff_lem_32.1 hA a ha

private theorem witt_subspace_mem_of_prime_inj_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ} (hR : R ∈
        IsIdealSuppAbsExistsPred p c A) :
    WittSubspaceNs940.matrixLinearDef_40 p K n e R ∈ IsIdealSuppAbsExistsPred p c (WittSubspaceNs940.matrixLinearDef_40 p K n e A) := by
  have hle : IsIdealSuppAbsExistsPred p c A ≤ (IsIdealSuppAbsExistsPred p c (WittSubspaceNs940.matrixLinearDef_40 p K n e A)).comap (WittSubspaceNs940.matrixLinearDef_40 p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      WittSubspaceNs972.witt_subspace_eq_of_inj_lem_12 p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [WittSubspaceNs972.witt_subspace_eq_lem_2562, Pi.one_comp]
    exact hI
  exact hle hR

theorem witt_subspace_exists_lem_26 : IsCoreArithmeticEqPred1618 := by
  intro clear elim a G G' core_arithmetic_exists_lem_630 s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := polynomialRingsDef_1092 (s + 1) m ((m + 1) * k + 1) with h_step_hyp_31482
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (witt_subspace_le_lem_124 hsn).trans
      ((core_arithmetic_exists_lem_630.1.2 k).trans ((witt_subspace_le_lem_620 core_arithmetic_exists_lem_630.1 k).trans (core_arithmetic_exists_lem_630.2 k))),
    fun p _ hp K _ _ _ Q h_ne_zero_hyp_604 h_coeff_mem_hyp_6 => ?_⟩
  classical
  obtain ⟨Qs, h_step_hyp_28270, polynomial_rings_eq_lem_148⟩ := clear p K (Fin s) (m + 1) k Q hn h_coeff_mem_hyp_6
  have h_step_hyp_57380 : ev K _ (WittSubspaceWeightsNs12.mvpolyPolyDef_382 p K s (m + 1)) Qs = Q := by
    have h1 := polynomial_rings_eq_lem_148 (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (Fin s)) 1 (threeSiteGhzOrWittVar p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, witt_subspace_eq_lem_1172] at h1
    exact h1
  have h_ne_zero_hyp_1212 : Qs ≠ 0 := fun h => h_ne_zero_hyp_604 (by rw [← h_step_hyp_57380, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have matrix_linear_eq_zero_lem_1192 : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have h_step_hyp_16948 :
      WittSubspaceNs940.matrixLinearDef_40 p K (m + 1) (finSuccEquiv s) (WittSubspaceNs940.matrixLinearDef_40 p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [WittSubspaceNs972.witt_subspace_lt_lem_122, WittSubspaceNs972.witt_subspace_lt_lem_122, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [WittSubspaceNs972.primeDef_100]) rfl)
  have h_lt_hyp_2238 : WittSubspaceNs940.matrixLinearDef_40 p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h_ne_zero_hyp_1212 (by rw [← h_step_hyp_16948, h0, map_zero])
  have h_step_hyp_24676 : WittSubspaceNs940.matrixLinearDef_40 p K (m + 1) (finSuccEquiv s).symm Qs ∈ submoduleAbsDef_16 p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [WittSubspaceNs972.witt_subspace_lt_lem_122]
    exact witt_subspace_mem_of_prime_inj_lem_2 he h_step_hyp_28270
  obtain ⟨h', δ, h_step_hyp_4096, h_step_hyp_18500, h_step_hyp_25952, h_step_hyp_47848⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (WittSubspaceNs940.matrixLinearDef_40 p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h_lt_hyp_2238 h_step_hyp_24676 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with h_step_hyp_46598
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := fun h0 =>
    h_step_hyp_4096 ((rename_injective _ matrix_linear_eq_zero_lem_1192).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := h_step_hyp_18500.rename_isHomogeneous
  have h_eq_hyp_4562 : IsPolynomialRingsExistsPred102 p (fun _ : Option (Fin s) => m + 1) K h ∈
      IsIdealSuppAbsExistsPred p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := witt_subspace_mem_of_prime_inj_lem (p := p) (K := K) (n := m + 1) matrix_linear_eq_zero_lem_1192 h_step_hyp_47848
    rw [h_step_hyp_16948, WittSubspaceNs972.witt_subspace_eq_of_mvpoly_poly_lem_142] at h1
    convert h1 using 2
    push_cast
    ring
  have h_mem_hyp_2074 := submodule_abs_exists_lem_22 h_step_hyp_28270 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hhom) h_eq_hyp_4562
  obtain ⟨PolynomialRingsNs1066, hG⟩ : ∃ PolynomialRingsNs1066 : Set (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (Fin s)), PolynomialRingsNs1066 = {x | ∃ J : CombinatoricsGraphNs4
      fun _ : Fin s => m + 1,
      deg_ne_lem p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : CombinatoricsGraphNs4 fun _ : Option (Fin s) => m + 1, deg_ne_lem p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (WittSubspaceWeightsNs12.mvpolyPolyDef_382 p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          PolynomialRingsNs1066 := by
    intro I hI A hA
    have hw := WittSubspaceWeightsNs12.polynomial_rings_le_lem_922 (p := p) hn hI
    obtain ⟨t, cf, matrix_linear_eq_lem_5150, hcf⟩ := WittSubspaceWeightsNs12.witt_subspace_exists_of_witt_coeff_lem (k := k) polynomial_rings_eq_lem_148 I
    rw [map_mul, matrix_linear_eq_lem_5150, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_hyp_17692 : cf J = 0
    · rw [h_step_hyp_17692, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h_step_hyp_17692
    have hA' : A ∈ IsSubmoduleAbsLePred p _ K 1 (κ : ℝ) :=
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hA a ha).trans (by exact_mod_cast h_step_hyp_25952)
    have h1 : cf J ∈ IsSubmoduleAbsLePred p _ K 1 ((c : ℕ) : ℝ) := WittSubspaceWeightsNs12.polynomial_rings_mem_lem_290 hn hcF
        (hJI.trans hw)
    have h2 := witt_subspace_mem_lem_190 h1 (WittSubspaceWeightsNs12.witt_subspace_mem_lem_400 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (WittSubspaceWeightsNs12.polynomial_rings_le_lem_1220 hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (WittSubspaceWeightsNs12.mvpolyPolyDef_382 p K s (m + 1)) A,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (WittSubspaceWeightsNs12.mvpolyPolyDef_382 p K s (m + 1)) (IsPolynomialRingsExistsPred102 p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K PolynomialRingsNs1066 := by
    refine (Submodule.span_le
      (p := (Submodule.span K PolynomialRingsNs1066).comap (ev K _ (WittSubspaceWeightsNs12.mvpolyPolyDef_382 p K s (m +
          1))).toLinearMap)).2 ?_ h_mem_hyp_2074
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [WittSubspaceWeightsNs12.witt_subspace_eq_of_mvpoly_poly_lem_368 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => m + 1, deg_ne_lem p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J matrix_eq_zero_lem_168 A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, WittSubspaceWeightsNs12.mvpolyPolyDef_462 K s h,
          WittSubspaceWeightsNs12.witt_subspace_ne_zero_of_mvpoly_poly_lem_6 hhom infPlaceFinPlaceDiscrDef,
    (WittSubspaceWeightsNs12.tot_deg_le_of_mvpoly_poly_lem_122 hhom).trans (h_step_hyp_25952.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨matrix_eq_zero_lem_168 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
