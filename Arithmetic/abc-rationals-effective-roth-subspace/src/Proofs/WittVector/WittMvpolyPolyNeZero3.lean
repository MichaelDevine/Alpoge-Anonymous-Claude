import Proofs.WittVector.WittPolySubmoduleEqZero4
import Proofs.MvPolynomial.MvpolyPolyRingHom76

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem witt_mvpoly_ne_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ aux_sym_2598 F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F)) :
    ∃ α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p),
      MvPolynomial.map (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (aux_sym_1256.aux_sym_7932 p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (aux_sym_1256.aux_sym_7932 p) →+* aux_sym_1256.aux_sym_7932 p).comp
      (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) = Int.castRingHom (aux_sym_1256.aux_sym_7932 p) :=
    RingHom.ext_int _ _
  have hc : (mvpolyPolyAlgHomDef_28 ℤ F).coeff d = aux_sym_2598 F 1 0 := by
    rw [coeff_finsupp_eq_of_mvpoly_lem_31 hF le_rfl, aux_sym_2598, coeff_finsupp_eq_of_mvpoly_lem_17 hF]
    simp
  have hunit : Int.castRingHom (aux_sym_1256.aux_sym_7932 p) (aux_sym_2598 F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p]
    exact hp
  obtain ⟨aux_sym_3939, h_step_28281⟩ : ∃ g : Polynomial (aux_sym_1256.aux_sym_7932 p), g = (mvpolyPolyAlgHomDef_28 ℤ F).map
      (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) :=
    ⟨_, rfl⟩
  have h_step_34492 : (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F).IsHomogeneous d := hF.map _
  have h_step_40333 : mvpolyPolyAlgHomDef_28 (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F) =
      aux_sym_3939 := by
    rw [mvpoly_eq_of_ring_hom_lem, h_step_28281]
  have h_step_2579 : Squarefree aux_sym_3939 := by rw [← h_step_40333]; exact of_mvpoly_lem_81 h_step_34492 hsq
  have h_step_45264 : aux_sym_3939.coeff d ≠ 0 := by rw [h_step_28281, Polynomial.coeff_map, hc]; exact hunit
  have h_step_39180 : aux_sym_3939.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← h_step_40333]; exact poly_le_of_mvpoly_lem h_step_34492) h_step_45264
  have hsep : aux_sym_3939.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr h_step_2579
    | exact (PerfectField.separable_iff_squarefree (f := aux_sym_3939)).2 h_step_2579
  have hnd : aux_sym_3939.roots.Nodup := Polynomial.nodup_roots hsep
  have h_step_53352 : aux_sym_3939 ≠ 0 := fun h => h_step_45264 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card aux_sym_3939.roots = d := by
    rw [← h_step_39180]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits aux_sym_3939)
    | exact (Polynomial.h_step_8655 (IsAlgClosed.splits aux_sym_3939)).symm
  have h_step_31628 : aux_sym_3939.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, h_step_19755⟩ : ∃ r : Fin d → aux_sym_1256.aux_sym_7932 p,
      r = fun i => ((aux_sym_3939.roots.toFinset.equivFinOfCardEq h_step_31628).symm i : aux_sym_1256.aux_sym_7932 p) := ⟨_, rfl⟩
  have h_step_36697 : Function.Injective r := by
    intro i j h
    rw [h_step_19755] at h
    exact (aux_sym_3939.roots.toFinset.equivFinOfCardEq h_step_31628).symm.injective (Subtype.ext h)
  have h_step_38013 : ∀ i, aux_sym_3939.IsRoot (r i) := by
    intro i
    have hm := ((aux_sym_3939.roots.toFinset.equivFinOfCardEq h_step_31628).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_53352] at hm
    rw [h_step_19755]
    exact hm
  have h_step_36778 : ∀ i, aux_sym_3939.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (h_step_38013 i)
  obtain ⟨h_step_11895, h_step_55340⟩ : ∃ g : Polynomial (WittVector p (aux_sym_1256.aux_sym_7932 p)),
      g = (mvpolyPolyAlgHomDef_28 ℤ F).map (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) := ⟨_, rfl⟩
  have h_step_38260 : h_step_11895.map WittVector.constantCoeff = aux_sym_3939 := by
    rw [h_step_55340, Polynomial.map_map, hφc, h_step_28281]
  have h_step_37944 : h_step_11895.coeff d = Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p)) (aux_sym_2598 F 1 0) := by
    rw [h_step_55340, Polynomial.coeff_map, hc]
  have h_step_34088 : (h_step_11895.coeff d).coeff 0 = Int.castRingHom (aux_sym_1256.aux_sym_7932 p) (aux_sym_2598 F 1 0) := by
    rw [h_step_37944, ← hφ, ← RingHom.comp_apply, hφc]
  have h_step_32844 : IsUnit (h_step_11895.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := aux_sym_1256.aux_sym_7932 p) _ ?_
    rw [h_step_34088]
    exact hunit
  have h_step_48627 : h_step_11895.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [h_step_55340]; exact Polynomial.natDegree_map_le.trans (poly_le_of_mvpoly_lem hF))
          h_step_32844.ne_zero
  have h_step_3557 : h_step_11895.leadingCoeff = h_step_11895.coeff d := by rw [Polynomial.leadingCoeff, h_step_48627]
  have hlift : ∀ i, ∃ ρ : WittVector p (aux_sym_1256.aux_sym_7932 p), h_step_11895.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine AuxNs4770.witt_coeff_eq_zero_of_poly_lem_2 p h_step_11895 (by rw [h_step_3557]; exact h_step_32844)
        (r i) ?_ ?_
    · rw [h_step_38260]; exact h_step_38013 i
    · rw [h_step_38260]; exact h_step_36778 i
  choose ρ hρ hρr using hlift
  have h_step_25996 : Function.Injective ρ := fun i j h => h_step_36697 (by rw [← hρr i, ← hρr j, h])
  have h_step_25868 : h_step_11895 ≠ 0 := fun h => h_step_32844.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ h_step_11895.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map h_step_25996)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots h_step_25868).mpr (hρ i)
  have h_step_9238 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : h_step_11895.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [h_step_9238, ← h_step_48627]
    exact Polynomial.card_roots' h_step_11895
  have h_step_34820 : h_step_11895 = Polynomial.C (h_step_11895.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h_step_11895)
        (by rw [hroots, h_step_9238, h_step_48627])
    rw [hroots, Multiset.map_map, h_step_3557] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p),
      α = fun i => if i = ⟨0, hd⟩ then h_step_11895.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = h_step_11895.coeff d := by rw [hα]; exact if_pos hi
      rw [e, h_step_34088]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have h_step_17706 : ∏ i, α i = h_step_11895.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have aux_sym_8385 : ∀ i, mvpolyPolyAlgHomDef_28 (WittVector p (aux_sym_1256.aux_sym_7932 p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [mvpolyPolyAlgHomDef_28, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine eq_of_mvpoly_lem_84 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (aux_sym_1256.aux_sym_7932 p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [mvpoly_eq_of_ring_hom_lem, ← h_step_55340, map_prod]
      simp only [aux_sym_8385]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, h_step_17706]
      exact h_step_34820
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (h_step_36697.ne hij))

end aux_sym_4781.AuxNs6450
