import Proofs.MvPolynomial.MvpolyPolyLaurent5

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209 AuxNs2916)
open AuxNs5282 (AuxNs3650 shift)

private theorem aux_eq_lem_9193 (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : aux_sym_42 p (c • y) = c * aux_sym_42 p y := by
  simp only [aux_sym_42, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem poly_eq_of_complex_lem_6 {k d : ℕ} (hk : 0 < k) (v : AuxNs1909 k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [AuxNs1909.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem aux_sym_4900 {k d : ℕ} (κ : ℂ) (v : AuxNs1909 k d) (T : ℂ) (hk : 0 < k) :
    (v.aux_sym_226 κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, poly_eq_of_complex_lem_6 hk]
  simp only [AuxNs1909.F, AuxNs1909.aux_sym_226, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', aux_sym_7719⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have aux_sym_4200 : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, aux_sym_4200]
    ring
  · simp

private theorem iff_of_poly_complex_lem_4 {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem iff_of_complex_lem_58 {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : AuxNs1909 k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.aux_sym_226 κ).aux_sym_5632 univ ↔ z ∈ v.aux_sym_5632 univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [aux_sym_4900 κ v _ hk, iff_of_poly_complex_lem_4 hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem laurent_eq_of_subalgebra_lem {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def laurentAlgHomSubalgebraDef_3 {g : ℕ} {C C' : AuxStruct209 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.AuxNs199 C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem laurent_complex_eq_of_alg_hom_lem {g : ℕ} {C C' : AuxStruct209 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.AuxNs199 C' μ Φ)
    (y : C.ring) : (laurentAlgHomSubalgebraDef_3 h y : ℂ⸨X⸩) = Φ y := rfl

theorem AuxNs561 : auxDef_13376 := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have aux_sym_9897 := e.aux_sym_930 k d κ u.1 hκ hk
  have h_step_3465 : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have h_step_3273 : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have aux_sym_3318 : (u.aux_sym_226 κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.aux_sym_226 κ).AuxNs285 ∧ _ ↔ u.1.AuxNs285 ∧ _
    rw [aux_sym_9897.2.1, aux_sym_3318, (Function.Injective.prodMap h_step_3465 h_step_3273).of_comp_iff]
  · change (u.1.aux_sym_226 κ).aux_sym_8606 ∧ _ ↔ u.1.aux_sym_8606 ∧ _
    exact and_congr (and_congr aux_sym_9897.2.1 aux_sym_9897.1)
      (and_congr (forall_congr' fun i => iff_of_complex_lem_58 hκ hk u.1 (u.2 i)) (h_step_3465.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have h_step_25158 := e.fld_1119 g ℂ M.toAuxStruct209 hM.1
    have h_step_7716 := e.fld_1119 g ℂ M'.toAuxStruct209 hM'.1
    have h_step_31441 := fun i => ((e.points ℂ g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.toAuxStruct209 _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', aux_decl_954 M'.toAuxStruct209 p' → (∀ j, M.val i j = aux_sym_42 p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (h_step_31441 i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have aux_sym_1515 : ∀ i, ∀ y ∈ M.ring, aux_sym_42 (M.val i) y = aux_sym_42 (M'.val i) (Φ y) :=
      fun i => (h_step_31441 i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (laurentAlgHomSubalgebraDef_3 hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun h_step_3591 h_step_22413 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have h_step_32964 : AuxNs2916 k φ.1 := ((h_step_25158.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : AuxNs2916 (k + 1) f.1 := ((h_step_25158.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((h_step_7716.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((h_step_7716.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine aux_sym_9897.2.2 _ _ (laurentAlgHomSubalgebraDef_3 hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ h_step_32964 hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [laurent_complex_eq_of_alg_hom_lem, hφ, h_step_3591, laurent_eq_of_subalgebra_lem]
      · rw [laurent_complex_eq_of_alg_hom_lem, hf, h_step_22413, laurent_eq_of_subalgebra_lem]
    · have ha := ((h_step_25158.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((h_step_25158.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [aux_sym_1515 i _ ha, aux_sym_1515 i _ ha', h_step_3591, h_step_22413, aux_eq_lem_9193, aux_eq_lem_9193, hu.2 i]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
