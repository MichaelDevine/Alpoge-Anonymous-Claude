import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.Valuation.ValuationMvpolyAlgHomEq2

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs779
open MvPolynomial AuxNs
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem of_mvpoly_lem_78 {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : AuxNs2186.Le k y g F G) (h' : AuxNs2186.Le k y g' G H) : AuxNs2186.Le k y (g + g') F H := by
  obtain ⟨φ, aux_sym_5027, h⟩ := h
  obtain ⟨ψ, aux_sym_2052, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero aux_sym_2052 aux_sym_5027, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (aux_sym_10007 O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem of_mvpoly_lem_16 (aux_sym_5818 : AuxNs2186.auxDef_7142) {F G : MvPolynomial τ K} (h : F ∣ G) (aux_sym_4746 : G ≠ 0) (g : ℕ) : AuxNs2186.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul aux_sym_4746)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [aux_sym_5818, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem aux_sym_8190 (aux_sym_9317 : aux_sym_3197.auxDef_9049) (sym : AuxNs2186.auxDef_3028) (aux_sym_9828 : AuxNs2186.auxDef_11408) (aux_sym_9785 : AuxNs2186.mvpolyAlgHomCoeffDef_2) (aux_sym_3175 : AuxNs2186.mvpolyDef_49) (aux_sym_5818 : AuxNs2186.auxDef_7142) : AuxNs2186.mvpolySumDef_29 := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', aux_sym_6589, hv', hw⟩
  have aux_sym_9828 := aux_sym_9828 k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : aux_sym_235 k y n F) : F ≠ 0 := (aux_sym_9785 k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := aux_sym_3175 k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := aux_sym_9317 k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have aux_sym_6514 (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let AuxStruct77 (w : aux_sym_9762 k E) (T : κ → k) : Prop := aux_sym_5849 w α' T ∧ aux_sym_235 k y δ (F T)
  have aux_sym_1573 (w) (t) (h : aux_sym_5849 w α t) : AuxStruct77 w (p t) := ⟨fun l => by
    convert aux_sym_9762.aux_sym_10637.aux_sym_39 (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], aux_sym_6514 t ▸ hX t (hw w t h)⟩
  have aux_sym_8494 : {w | ¬ ∃ T, AuxStruct77 w T}.Finite := (aux_lem_31828 α).subset fun w h ⟨t, ht⟩ => h ⟨_, aux_sym_1573 w t ht⟩
  have aux_sym_849 (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have aux_sym_8380 {w T} (h : AuxStruct77 w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : AuxStruct77 w T) (h' : t ≠ 0 ∧ ∃ e : E, aux_sym_5849 w (e • α') t) : aux_sym_235 k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := ne_of_alg_hom_lem_8 h.1 he (aux_sym_8380 h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, aux_sym_235 k y δ (G i)) : aux_sym_235 k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have aux_sym_1254 {G : MvPolynomial τ K} (h : aux_sym_235 k y δ G) (n : ℕ) : aux_sym_235 k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => aux_sym_8380 (aux_sym_1573 v x aux_sym_6589) (funext fun l => eq_of_alg_hom_lem_29 ((aux_sym_1573 v x aux_sym_6589).1 l) (by simp [e]))
  generalize aux_sym_3197.aux_sym_2928 k E = g at r1 r2
  have aux_sym_8482 {P S} (hP : AuxStruct77 P S) {Z : Finset (aux_sym_9762 k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : aux_sym_9762 k E → κ → k} (hT : ∀ w ∈ Z, AuxStruct77 w (T w)) :
      AuxNs2186.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_4076 (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 aux_sym_7858 using hR
    have aux_sym_755 (c : k) : aux_sym_43 (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (mvpoly_alg_hom_lem_16 β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have aux_sym_6595 (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_849 _ (aux_sym_7858 c i).1
    obtain ⟨m, B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_9828 _ fun c => aux_sym_755 c ▸ aux_sym_6595 c
    simp only [aux_sym_755] at aux_sym_6691 aux_sym_5404
    have fb (c) (i) : (u c i).aux_sym_10637 (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have aux_sym_9087 : ∀ᶠ c in cofinite, ∀ i, ∃ T, AuxStruct77 (u c i) T := by
      refine (aux_sym_8494.biUnion (t := fun w => {c | w.aux_sym_10637 (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => eq_of_alg_hom_lem_29 h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, aux_sym_7089, aux_sym_4226⟩ := (aux_sym_5404.and aux_sym_9087).exists
    have aux_sym_3940 := ((d2 _ _ _ aux_sym_7089).2 _ _ (dp Finset.univ _ fun i _ => (aux_sym_4226 i).elim fun _ h => (key h (aux_sym_7858 c i)).1) (of_mvpoly_lem_16 aux_sym_5818 dvd_rfl (aux_sym_6595 c) 0)).1
    have aux_sym_5270 (i) := key (aux_sym_10146 _ (fb 0 i) ▸ hP : AuxStruct77 (u 0 i) S) (aux_sym_7858 0 i)
    have h_step_40029 := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (aux_sym_5270 i).1)).2 _ _ aux_sym_8407 (aux_sym_6691 0)).2
    rw [Nat.sub_eq_zero_of_le aux_sym_3940] at h_step_40029
    choose j hj using fun w : Z => (e2 1).ge (aux_sym_10046 w w.2)
    have aux_sym_9285 : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : AuxStruct77 (u 1 (j w)) (T w)) (aux_sym_7858 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) aux_sym_9285.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (aux_sym_5270 i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact of_mvpoly_lem_78 (g := 0) (g' := 0) (of_mvpoly_lem_78 (g := 0) (g' := 0) (of_mvpoly_lem_78 (g := 0) (g' := 0) (of_mvpoly_lem_16 aux_sym_5818 v1 (aux_sym_6595 1) 0) (aux_sym_6691 1)) h_step_40029) (of_mvpoly_lem_16 aux_sym_5818 v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | aux_sym_9461
  · exact of_mvpoly_lem_16 aux_sym_5818 (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => aux_lem_3287 h.1.1
  obtain ⟨Z, aux_sym_7014, rfl⟩ := ((aux_sym_8494.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have aux_sym_619 (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, AuxStruct77 w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using aux_sym_7014 h
  choose! T hT using fun w h => (aux_sym_619 w h).2.2
  have ne := Finset.card_pos.1 aux_sym_9461
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := aux_sym_1573 v x aux_sym_6589
  have g2 := aux_sym_1573 v' x' hv'
  have l {P S} (h : AuxStruct77 P S) : AuxNs2186.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := of_mvpoly_lem_16 aux_sym_5818 (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← aux_sym_6514, ← aux_sym_6514]
  exact of_mvpoly_lem_78 (of_mvpoly_lem_78 (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (aux_sym_1254 g2.2 _) (aux_sym_8482 g2 ne (fun h => (aux_sym_619 _ h).1 rfl) hT)).2))
    (of_mvpoly_lem_78 (aux_sym_8482 g1 ne (fun h => (aux_sym_619 _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (aux_sym_1254 g1.2 _)).2 _ _ (aux_sym_1254 g1.2 _) (l g1)).2))

end AuxNs2186.AuxNs779
