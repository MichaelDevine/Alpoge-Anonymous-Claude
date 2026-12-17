module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom12
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly67

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

private lemma mvpoly_lem_183 : aux_sym_388 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem aux_lem_9794 : mvpolyPolyAevalDef_17 := by
  intro G hG hT E g r t x h_step_14620 ht hx hxi M h_step_24035 hM
  classical
  obtain ⟨⟨⟨h_step_32240, h_step_50180, h_step_29959, -, h_step_20468, h_step_53547, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_step_32314⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have aux_sym_2349 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_sym_8606.aux_sym_3857 hG h le_rfl
  have aux_sym_1786 : ∀ k, g ≤ G^[k] g := fun k => aux_sym_8606.aux_sym_582 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := aux_sym_8606.aux_le_lem_2123 hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using h_step_14620.2.1
  have h_step_18516 : ∀ k, E.AuxStruct302 (G^[k] g) t := fun k => AuxNs1828.AuxStruct302.mono' h_step_14620 (aux_sym_1786 k)
  have hx' : ∀ k, aux_sym_9536 (G^[k] g) E.y x := fun k => aux_sym_10705 (aux_sym_1786 k) hx
  obtain ⟨N, P, aux_sym_6804, -, hP⟩ := mvpoly_poly_eq_zero_of_card_lem_2 hG hInt h_step_20468 E (G^[1] g) r t (h_step_18516 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (poly_le_of_mvpoly_aeval_lem t M x hM (P ()) (hP ()).1 N aux_sym_6804.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have aux_sym_5406 : ∀ j, j ≤ G^[10] g → aux_sym_9536 (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : aux_sym_388 (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      of_mvpoly_lem_82 (by rw [mul_one]; exact hj.trans (aux_sym_2349 (by norm_num)))
        (of_mvpoly_lem_17 mvpoly_lem_183 j)
    rw [← it]
    refine (h_step_50180 E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using mvpoly_lem_310 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have h_step_32633 : ∀ z : E.K, aux_sym_9536 (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      aux_sym_9536 (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine h_step_29959 E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(h_step_18516 12).1, ?_, ?_⟩
      (option_lem_9 hzi)
    · simpa using aux_sym_8606.aux_sym_266 hG (hr.trans (aux_sym_1786 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (h_step_18516 12).2.2 k
  let E' : AuxNs1828 := { K := E.K, τ := Fin r, y := t, indep := ht }
  have h_step_52943 : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (aux_sym_1786 13)
  have h_step_50535 : E'.AuxStruct302 (G^[13] g) E'.y :=
    ⟨h_step_52943, h_step_52943, fun k => aux_sym_10705 (pos 12) (aux_lem_13324 t k)⟩
  have h_step_11431 : E'.AuxStruct302 (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨h_step_50535.1, by simpa using hm.trans (aux_sym_2349 (i := 10) (j := 13) (by norm_num)), fun j =>
      h_step_32633 _ (aux_sym_5406 j (by have := j.2; omega)) (hxi.pow _)⟩
  have h_step_388 : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => submodule_mem_of_intermediate_field_lem t M h_step_24035 x h_step_388 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, h_step_3172⟩ := aux_lem_4483 hG h_step_53547 h_step_20468 E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) h_step_11431 h_step_50535 (h_step_32633 _ (aux_sym_5406 M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := eq_zero_of_sum_lem_5 t M h_step_24035 x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_step_3172 j).2.2.2.1)
      (fun j => by
        have h := (h_step_3172 j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, poly_coeff_eq_of_mvpoly_lem_12 t M h_step_24035 x h_step_388]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_step_22929 : ∀ j : Fin M.natDegree, aux_sym_388 (G^[16] g) (M.coeff j) := fun j => by
    have h1 : aux_sym_9536 (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (h_step_32240 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (h_step_3172 j).1)
        (by rw [← it]; exact (h_step_3172 j).1)).2.2.1
    rw [← it]
    refine h_step_32314 E' (G^[15] g) (M.coeff j) (h_step_52943.trans (aux_sym_2349 (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (aux_sym_2349 (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact of_mvpoly_lem_82 (aux_sym_2349 (by norm_num)) (h_step_22929 ⟨k, hk⟩)
  · rw [hk, h_step_24035.coeff_natDegree]
    exact mvpoly_lem_310 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803
