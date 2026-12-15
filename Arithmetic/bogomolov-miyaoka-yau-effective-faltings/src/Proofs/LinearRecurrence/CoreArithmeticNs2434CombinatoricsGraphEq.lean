import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticNs2430 CoreArithmeticEchelonNs2)
open LinearRecurrenceNs130 (MatrixLinearNs1476 shift)

private theorem combinatorics_graph_eq_of_coeff_lem_6 (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : value_2 p (c • y) = c * value_2 p y := by
  simp only [value_2, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem nat_deg_eq_lem_136 {k d : ℕ} (hk : 0 < k) (v : Plane k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : CoreArithmeticNs30 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : CoreArithmeticNs30 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [Plane.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem convex_measure_eq_lem_3224 {k d : ℕ} (κ : ℂ) (v : Plane k d) (T : ℂ) (hk : 0 < k) :
    (v.tensorLiouvilleDef_6 κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, nat_deg_eq_lem_136 hk]
  simp only [Plane.F, Plane.tensorLiouvilleDef_6, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have matrix_linear_eq_lem_5150 : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, matrix_linear_eq_lem_5150]
    ring
  · simp

private theorem separable_iff_lem_4 {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem linear_recurrence_iff_lem_58 {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : Plane k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.tensorLiouvilleDef_6 κ).polynomial_rings_mem_of_has_deriv_deriv_lem univ ↔ z ∈ v.polynomial_rings_mem_of_has_deriv_deriv_lem univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [convex_measure_eq_lem_3224 κ v _ hk, separable_iff_lem_4 hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem core_arithmetic_mem_lem_12 {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def IsCoreArithmeticExistsPred410 {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem linear_recurrence_eq_lem_762 {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ)
    (y : C.ring) : (IsCoreArithmeticExistsPred410 h y : ℂ⸨X⸩) = Φ y := rfl

theorem ArtinGaloisNs130 : IsWittSubspaceEqPred1508 := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have mvpoly_poly_supp_mem_lem_114 := e.matrixLinearDef_136 k d κ u.1 hκ hk
  have h_inj_hyp_18 : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have h_inj_hyp_12 : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (u.tensorLiouvilleDef_6 κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.tensorLiouvilleDef_6 κ).PolynomialRingsNs74 ∧ _ ↔ u.1.PolynomialRingsNs74 ∧ _
    rw [mvpoly_poly_supp_mem_lem_114.2.1, nat_deg_eq_of_mvpoly_poly_lem_12, (Function.Injective.prodMap h_inj_hyp_18 h_inj_hyp_12).of_comp_iff]
  · change (u.1.tensorLiouvilleDef_6 κ).CoreArithmeticNs3170 ∧ _ ↔ u.1.CoreArithmeticNs3170 ∧ _
    exact and_congr (and_congr mvpoly_poly_supp_mem_lem_114.2.1 mvpoly_poly_supp_mem_lem_114.1)
      (and_congr (forall_congr' fun i => linear_recurrence_iff_lem_58 hκ hk u.1 (u.2 i)) (h_inj_hyp_18.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have h_eq_hyp_4410 := e.val_fld_2524 g ℂ M.toCoreArithmeticNs2430 hM.1
    have h_eq_hyp_1332 := e.val_fld_2524 g ℂ M'.toCoreArithmeticNs2430 hM'.1
    have h_mem_hyp_2430 := fun i => ((e.points ℂ g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.toCoreArithmeticNs2430 _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', IsWittSubspacePropPred52 M'.toCoreArithmeticNs2430 p' → (∀ j, M.val i j = value_2 p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (h_mem_hyp_2430 i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have zmodDef_48 : ∀ i, ∀ y ∈ M.ring, value_2 (M.val i) y = value_2 (M'.val i) (Φ y) :=
      fun i => (h_mem_hyp_2430 i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (IsCoreArithmeticExistsPred410 hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun h_step_hyp_4078 h_step_hyp_25344 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have h_measurable_hyp_72 : CoreArithmeticEchelonNs2 k φ.1 := ((h_eq_hyp_4410.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : CoreArithmeticEchelonNs2 (k + 1) f.1 := ((h_eq_hyp_4410.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((h_eq_hyp_1332.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((h_eq_hyp_1332.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine mvpoly_poly_supp_mem_lem_114.2.2 _ _ (IsCoreArithmeticExistsPred410 hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ h_measurable_hyp_72 hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [linear_recurrence_eq_lem_762, hφ, h_step_hyp_4078, core_arithmetic_mem_lem_12]
      · rw [linear_recurrence_eq_lem_762, hf, h_step_hyp_25344, core_arithmetic_mem_lem_12]
    · have ha := ((h_eq_hyp_4410.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((h_eq_hyp_4410.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [zmodDef_48 i _ ha, zmodDef_48 i _ ha', h_step_hyp_4078, h_step_hyp_25344, combinatorics_graph_eq_of_coeff_lem_6, combinatorics_graph_eq_of_coeff_lem_6, hu.2 i]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
