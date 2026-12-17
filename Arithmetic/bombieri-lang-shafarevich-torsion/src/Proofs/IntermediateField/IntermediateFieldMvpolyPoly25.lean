module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {n : ℕ}

private def mvpolyAlgHomFinsetDef_5 (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def mvpolyPolyRingHomDef_6 (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (mvpolyAlgHomFinsetDef_5 S).toRingHom (X (Fin.last n))

private theorem poly_of_mvpoly_finset_lem (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    mvpolyPolyRingHomDef_6 S (Polynomial.monomial k a) =
      mvpolyAlgHomFinsetDef_5 S a * X (Fin.last n) ^ k := by
  simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def mvpolyPolyAlgHomDef_12 (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem eq_zero_of_mvpoly_lem_43 {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra aux_sym_8036
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem finset_ne_of_mvpoly_lem (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (mvpolyAlgHomFinsetDef_5 S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v aux_sym_6589
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a aux_sym_6589)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem finset_ne_of_mvpoly_poly_lem (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyPolyRingHomDef_6 S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v aux_sym_6589 => (finset_ne_of_mvpoly_lem S _ v aux_sym_6589).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem poly_le_of_mvpoly_finset_lem (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (mvpolyPolyRingHomDef_6 S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [eq_zero_of_mvpoly_lem_43 fun h =>
    (finset_ne_of_mvpoly_lem S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem mvpoly_poly_of_finset_lem (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (mvpolyPolyRingHomDef_6 S p) =
      mvpolyPolyRingHomDef_6 S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (mvpolyAlgHomFinsetDef_5 S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (finset_ne_of_mvpoly_lem S a _ h).1 rfl
    simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem sum_eq_lem_57 (lam : Fin n → ℤ) :
    mvpolyAlgHomAevalDef_12 lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [mvpolyAlgHomAevalDef_12, aeval_X, Fin.lastCases_last]

private theorem aux_eq_lem_8748 (lam : Fin n → ℤ) (i : Fin n) :
    mvpolyAlgHomAevalDef_12 lam (X i.castSucc) = X i := by
  rw [mvpolyAlgHomAevalDef_12, aeval_X, Fin.lastCases_castSucc]

private theorem eq_of_mvpoly_finset_lem_2 (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    mvpolyAlgHomAevalDef_12 lam (mvpolyAlgHomFinsetDef_5 S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomFinsetDef_5, mvpolyAlgHomAevalDef_12]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, mvpolyAlgHomFinsetDef_5, rename_X, rename_X,
      aux_eq_lem_8748]

private theorem eval_sum_of_mvpoly_lem (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyAlgHomAevalDef_12 lam (mvpolyPolyRingHomDef_6 S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      eq_of_mvpoly_finset_lem_2, sum_eq_lem_57]

private theorem of_mvpoly_poly_lem_52 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyPolyAlgHomDef_12 n (mvpolyPolyRingHomDef_6 S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have h_step_31574 : ∀ a : MvPolynomial S ℤ, mvpolyPolyAlgHomDef_12 n (mvpolyAlgHomFinsetDef_5 S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [mvpolyAlgHomFinsetDef_5, mvpolyPolyAlgHomDef_12]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [mvpolyAlgHomFinsetDef_5, mvpolyPolyAlgHomDef_12]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [poly_of_mvpoly_finset_lem, map_mul, map_pow, h_step_31574, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mvpolyPolyAlgHomDef_12]

private theorem poly_le_of_mvpoly_lem_13 (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (mvpolyPolyAlgHomDef_12 n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : mvpolyPolyAlgHomDef_12 n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [mvpolyPolyAlgHomDef_12, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem poly_le_of_mvpoly_finset_lem_2 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (mvpolyPolyRingHomDef_6 S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (mvpolyPolyAlgHomDef_12 n (mvpolyPolyRingHomDef_6 S p)).natDegree := by
        rw [of_mvpoly_poly_lem_52]
    _ ≤ _ := poly_le_of_mvpoly_lem_13 _

private theorem eq_of_mvpoly_finset_lem_4 (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, mvpolyPolyRingHomDef_6 S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v aux_sym_6589 => hf v aux_sym_6589
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, aux_sym_6589, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [mvpolyPolyRingHomDef_6]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact aux_sym_6589 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [mvpolyPolyRingHomDef_6, mvpolyAlgHomFinsetDef_5]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [mvpolyPolyRingHomDef_6, mvpolyAlgHomFinsetDef_5]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem ne_zero_of_ring_hom_subfield_lem {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem poly_eval_ne_zero_of_ring_hom_lem_4 {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d aux_sym_6653 hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_6653 i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem exists_of_mvpoly_poly_lem_2 {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (h_step_41195 : g.eval₂ ι w = 0)
    (aux_sym_2099 : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (h_step_6070 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : AuxNs6050 n, s.AuxNs38 P := by
  subst hι hw
  have h_step_2030 : ∀ p, ψ (mvpolyAlgHomAevalDef_12 lam (mvpolyPolyRingHomDef_6 S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [eval_sum_of_mvpoly_lem, Polynomial.hom_eval₂]
  have aux_sym_8036 : ∀ a, a ≠ 0 → mvpolyAlgHomAevalDef_12 lam (mvpolyAlgHomFinsetDef_5 S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← eq_of_mvpoly_finset_lem_2 S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_step_12015 : mvpolyAlgHomFinsetDef_5 S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      mvpolyPolyRingHomDef_6 S g.eraseLead = mvpolyPolyRingHomDef_6 S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨AuxNs6050.mk lam (Finset.univ \ S) g.natDegree (mvpolyAlgHomFinsetDef_5 S g.leadingCoeff)
    (mvpolyPolyRingHomDef_6 S g.eraseLead) (mvpolyAlgHomFinsetDef_5 S δ)
    (fun i => mvpolyPolyRingHomDef_6 S (h i)) (mvpolyAlgHomFinsetDef_5 S D) (mvpolyPolyRingHomDef_6 S U)
    (mvpolyPolyRingHomDef_6 S B), ?_⟩
  unfold AuxNs6050.AuxNs38 AuxNs6050.AuxNs781 AuxNs6050.auxDef_5703
    AuxNs6050.mvpolyDef_168 AuxNs6050.auxDef_9500 AuxNs6050.auxDef_509
  dsimp only
  rw [h_step_12015]
  refine ⟨⟨hg, fun v aux_sym_6589 => finset_ne_of_mvpoly_lem S _ v aux_sym_6589,
    fun v aux_sym_6589 => mem_supported.mp (finset_ne_of_mvpoly_poly_lem S _) aux_sym_6589, ?_,
    fun v aux_sym_6589 => finset_ne_of_mvpoly_lem S _ v aux_sym_6589,
    fun x _ v aux_sym_6589 => mem_supported.mp (finset_ne_of_mvpoly_poly_lem S _) aux_sym_6589,
    fun v aux_sym_6589 => finset_ne_of_mvpoly_lem S _ v aux_sym_6589, ?_⟩, ?_, ?_,
    aux_sym_8036 _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), aux_sym_8036 _ hδ, aux_sym_8036 _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (poly_le_of_mvpoly_finset_lem S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [mvpoly_poly_of_finset_lem, ← map_mul, ← map_mul, ← map_add, h_step_6070]
    simp only [mvpolyPolyRingHomDef_6, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [h_step_2030]; exact h_step_41195)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, aux_eq_lem_8748, map_sub, map_mul, h_step_2030,
      eq_of_mvpoly_finset_lem_2, ← hh x]
    simp
  · intro f hf aux_sym_8921 hmem
    obtain ⟨r, rfl⟩ := eq_of_mvpoly_finset_lem_4 S f hf
    have hr : r.natDegree < g.natDegree :=
      (poly_le_of_mvpoly_finset_lem_2 S r).trans_lt aux_sym_8921
    rw [aux_sym_2099 r (by rw [← h_step_2030]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem exists_of_mvpoly_ideal_lem_4 {L : Type} [Field L] [CharZero L]
    (h_step_41498 : intermediateFieldFinsetSumDef) (h_step_46825 : polyAlgHomSubfieldDef)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : AuxNs6050 n, s.AuxNs38 P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have h_step_40989 : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := h_step_41498 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with h_step_29164
  have h_step_18950 : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, h_step_40989, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with h_step_21501
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have h_step_48042 : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, h_step_38512⟩ := halg
    obtain ⟨q, aux_sym_2439, hqw⟩ := poly_eval_ne_zero_of_ring_hom_lem_4 ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact h_step_38512)
      fun i => ne_zero_of_ring_hom_subfield_lem ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, aux_sym_2439, by rw [Polynomial.aeval_def]; exact hqw⟩
  have h_step_38448 : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, h_step_41195, h_step_42173, δ, h, hδ, hh, D, U, B, hD, h_step_6070⟩ :=
    h_step_46825 (MvPolynomial S ℤ) L h_step_18950 w h_step_48042 n x h_step_38448
  rw [Polynomial.aeval_def] at h_step_41195
  refine exists_of_mvpoly_poly_lem_2 P ψ hψ S lam ι rfl h_step_18950 w hw g hg h_step_41195
    (fun r hr hd => h_step_42173 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD h_step_6070
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem aux_lem_11799 : auxDef_1126 := by
  intro h_step_41498 h_step_46825 n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact exists_of_mvpoly_ideal_lem_4 h_step_41498 h_step_46825 P ψ hψ

end aux_sym_5167.aux_sym_6953
