module
public import Proofs.ArtinGalois.ArtinGaloisNs1152WittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial ArtinGaloisNs1152

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro G G' hGG' h_mem_hyp_2498 h_step_hyp_56674 h_step_hyp_33998 h_mem_hyp_258 hSA h_step_hyp_23118 E g γ ι _ _ c z x hc hz hx h_mem_hyp_2074
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, h_step_hyp_10364, h_subset_hyp_4, h_step_hyp_33224, h_lin_indep_hyp_66, h_step_hyp_47016⟩ := artin_galois_prop_lem_1962 E.y c
  have h_finite_hyp_96 : Y₂.Finite := (Set.finite_range E.y).subset h_step_hyp_10364
  have h_finite_hyp_138 : J.Finite := ((Set.finite_range c).union h_finite_hyp_96).subset h_subset_hyp_4
  let : Fintype Y₂ := h_finite_hyp_96.fintype
  let : Fintype J := h_finite_hyp_138.fintype
  let E' : ArtinGaloisNs758 := { K := E.K, τ := J, y := Subtype.val, indep := h_lin_indep_hyp_66 }
  have hsq := witt_subspace_le_lem_1242 hG g
  have val_fld_2938 := combinatorics_graph_le_lem_1332 hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have val_fld_4718 := combinatorics_graph_le_lem_1332 hG (G g)
  have h_card_le_hyp_250 : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_step_hyp_10364 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_step_hyp_31224 : Fintype.card J ≤ 2 * g := by
    have h_card_le_hyp_414 : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases h_subset_hyp_4 (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, AlgOfSize (G g) E.y (E.y i) := (h_mem_hyp_2498 E g x x hx hx).2.2.2.2.1
  have h_step_hyp_31544 : ∀ a : J, AlgOfSize (G g) E.y (a : E.K) := fun a => by
    rcases h_subset_hyp_4 a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact artin_galois_prop_lem_3028 val_fld_2938 (hc.2.2 i)
    · obtain ⟨i, hi⟩ := h_step_hyp_10364 h
      rw [← hi]
      exact hyi i
  have val_fld_1804 : ∀ v, AlgOfSize (G g) E.y v → AlgOfSize (G (G g)) E'.y v := fun v core_arithmetic_eq_lem_15176 =>
    h_step_hyp_33998 E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans val_fld_2938, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [core_arithmetic_eq_lem_15176, h_step_hyp_31544 _]⟩
      (artin_galois_eq_lem_3494 (by
        rw [Subtype.range_coe]
        exact h_step_hyp_47016 v (artin_galois_prop_lem_1890 E.indep core_arithmetic_eq_lem_15176)))
  have h_step_hyp_47216 : ∀ v, AlgOfSize g E.y v → AlgOfSize (G (G g)) E'.y v := fun v core_arithmetic_eq_lem_15176 =>
    val_fld_1804 v (artin_galois_prop_lem_3028 val_fld_2938 core_arithmetic_eq_lem_15176)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have h_step_hyp_40286 : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have h_step_hyp_57816 : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have h_mem_hyp_3164 : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases h_subset_hyp_4 i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact h_step_hyp_40286 (Sum.inr j)
    · exact h_step_hyp_40286 (Sum.inl ⟨_, h⟩)
  obtain ⟨B, h_step_hyp_42790, h_step_hyp_9478, h_step_hyp_14088⟩ := exists_linearIndependent (gen w) (Set.range z)
  have h_supp_finite_hyp_4 : B.Finite := (Set.finite_range z).subset h_step_hyp_42790
  let : Fintype B := h_supp_finite_hyp_4.fintype
  have h_card_le_hyp_118 : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_step_hyp_42790 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_step_hyp_60352 : ∀ b : B, AlgOfSize g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := h_step_hyp_42790 b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have h_step_hyp_9184 : ∀ k, AlgOfSize g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have h_submodule_mem_hyp_70 : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, h_step_hyp_9478]
    cases k
    · exact submodule_mem_lem_206 h_step_hyp_57816 h_mem_hyp_2074
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ h_sum_hyp_100 using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) h_mem_hyp_3164
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => h_step_hyp_47216 _ (h_step_hyp_60352 b)⟩
    (h_step_hyp_47216 _ (h_step_hyp_9184 k)) (h_submodule_mem_hyp_70 k)
  have val_fld_4290 := combinatorics_graph_le_lem_1332 hG (G (G g))
  have h_step_hyp_45446 : ∀ l, AlgOfSize (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := h_step_hyp_10364 a.2
      have ha : AlgOfSize (G g) E.y (a : E.K) := hi ▸ hyi i
      exact artin_galois_prop_lem_3028 val_fld_4290 (val_fld_1804 _ ha)
    | inr i => exact artin_galois_prop_lem_3028 val_fld_4290 (h_step_hyp_47216 _ (hc.2.2 i))
  choose P Q hP hQ h_ne_zero_hyp_604 hPQ using fun k b => h_step_hyp_23118 E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      h_step_hyp_45446⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := val_fld_2938.trans (val_fld_4718.trans (val_fld_4290.trans (combinatorics_graph_le_lem_1332 hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, Bounded2 (G e) (R k b) := fun k b => by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP k b) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := witt_subspace_le_lem_1242 hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h_ne_zero_hyp_604 k b
  have h_step_hyp_57016 : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (h_sum_hyp_100 (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := h_sum_hyp_100 none
    rw [h_step_hyp_57016]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp h_step_hyp_14088 (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp h_mem_hyp_2074
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have h_step_hyp_26470 := he.trans (combinatorics_graph_le_lem_1332 hG e)
  obtain ⟨a', h_le_hyp_6866, h_step_hyp_29342⟩ := artin_galois_prop_of_mvpoly_poly_lem_110 hG h_step_hyp_56674 h_mem_hyp_258 E c hc.2.2 h_step_hyp_26470
    (hz.2.1.trans h_step_hyp_26470) (Subtype.val : Y₂ → E.K) h_step_hyp_33224 R hR (fun j => a j) (fun j => (a j).2)
    ((matrix_linear_eq_of_mvpoly_poly_lem_444 _ fun j => h_step_hyp_57816 (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(h_le_hyp_6866 j).1, artin_galois_prop_lem_3028 ?_ (h_le_hyp_6866 j).2⟩,
    (matrix_linear_eq_of_mvpoly_poly_lem_444 a' fun j => h_step_hyp_57816 (h_le_hyp_6866 j).1).mpr h_step_hyp_29342⟩
  exact (polynomial_rings_le_lem_778 hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
