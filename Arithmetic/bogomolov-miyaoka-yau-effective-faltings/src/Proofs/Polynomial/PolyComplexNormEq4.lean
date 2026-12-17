import Proofs.General.AuxDefs29

noncomputable section

open Set Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449

variable {k d n : ℕ}

private lemma coeff_eq_of_poly_complex_lem {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    aux_decl_332 (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [aux_decl_332, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma poly_eq_of_complex_lem_5 (b : Fin d → ℂ) : (aux_decl_332 b).Monic ∧ (aux_decl_332 b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [aux_decl_332, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma prod_eq_lem_98 (u : AuxNs3673 k d n) :
    aux_decl_332 (aux_sym_9001 (d + n) u) = aux_decl_332 u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := poly_eq_of_complex_lem_5 u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine coeff_eq_of_poly_complex_lem (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def AuxNs1081 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma AuxNs1081.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    AuxNs1081 (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma AuxNs1081.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : AuxNs1081 (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma AuxNs1081.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AuxNs1081 f) (hg : AuxNs1081 g) : AuxNs1081 (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma AuxNs1081.aux_sym_60 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AuxNs1081 f) (hg : AuxNs1081 g) : AuxNs1081 (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma AuxNs1081.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AuxNs1081 f) (hg : AuxNs1081 g) : AuxNs1081 (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma AuxNs1081.aux_sym_39 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, AuxNs1081 (f i)) : AuxNs1081 (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma AuxNs1081.aux_decl_100 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, AuxNs1081 (f i)) : AuxNs1081 (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs1081.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma complex_lem_55 (D : ℕ) : AnalyticOnNhd ℂ (aux_sym_9001 D : AuxNs3673 k d n → Fin D → ℂ) univ := by
  have hm : AuxNs1081 (fun u : AuxNs3673 k d n => aux_decl_332 u.1.2) := by
    unfold aux_decl_332
    refine (AuxNs1081.const _).add (AuxNs1081.aux_sym_39 _ fun i _ => ?_)
    refine (AuxNs1081.C ?_).mul (AuxNs1081.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : AuxNs1081 (fun u : AuxNs3673 k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine AuxNs1081.aux_decl_100 _ fun i _ => (AuxNs1081.const _).aux_sym_60 (AuxNs1081.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma prod_lem_93 (aux_sym_10737 : AuxNs5779.aux_decl_857) (hk : 0 < k) (u : AuxNs3673 k d n)
    (hu : u.aux_sym_8606) : (aux_decl_332 u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have h_step_42392 := (aux_sym_10737 k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, aux_sym_1068⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and h_step_42392).exists
  have h_step_5457 : (aux_decl_332 u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have aux_sym_5102 : ¬(aux_decl_332 u.1.2).IsRoot (u.2 i).1 := fun h =>
    (poly_eq_of_complex_lem_5 u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 h_step_5457 h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma prod_eq_of_complex_lem_7 {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : aux_decl_332 b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    aux_decl_332 (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [aux_decl_332, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have aux_sym_8385 : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have h_step_16576 : aux_decl_332 (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (aux_decl_332 b).comp q := by
      rw [aux_decl_332, aux_decl_332, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (aux_decl_332 b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [h_step_16576, aux_sym_8385, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem aux_lem_24000 : auxDef_10569 := by
  intro aux_sym_3265 k d n D hk hD
  subst hD
  refine ⟨complex_lem_55 _, fun u => ⟨prod_eq_lem_98 u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [prod_eq_lem_98]
    exact prod_lem_93 aux_sym_3265.aux_sym_10737 hk u hu
  · rw [prod_eq_lem_98] at hy ⊢
    have := prod_eq_of_complex_lem_7 rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [AuxNs3673.aux_sym_226, AuxNs1909.aux_sym_226, pow_mul] using this

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
