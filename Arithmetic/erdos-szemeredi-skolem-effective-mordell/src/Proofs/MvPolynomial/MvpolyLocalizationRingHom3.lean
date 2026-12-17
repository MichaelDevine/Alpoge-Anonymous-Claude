module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

variable {σ : Type}

private theorem aux_lem_27466 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_eq_of_mvpoly_lem_51 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_sum_le_of_mvpoly_lem_29 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeff_sum_eq_of_mvpoly_lem_51 (support_sub σ P Q),
    ← coeff_sum_eq_of_mvpoly_lem_51 (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← coeff_sum_eq_of_mvpoly_lem_51 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem coeff_sum_mem_of_mvpoly_lem_8 {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem mvpoly_option_lem {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [coeff_sum_mem_of_mvpoly_lem_8 (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem mvpoly_option_ne_zero_lem_2 (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private def mvpolyLocalizationRingHomDef_5 (σ : Type) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (map (Int.castRingHom ℚ))

private theorem aux_injective_lem_244 : Function.Injective (mvpolyLocalizationRingHomDef_5 σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_eq_of_mvpoly_ring_hom_lem_33 {ι A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A}
    {_ : Algebra ℤ B} (φ : A →+* B) (w : ι → A) (H : MvPolynomial ι ℤ) :
    aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def mvpolyLocalizationRingHomDef_10 (σ : Type) [Fintype σ] : AuxNs1828 where
  K := FractionRing (MvPolynomial σ ℚ)
  τ := σ
  y i := mvpolyLocalizationRingHomDef_5 σ (X i)
  indep := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ) :=
      { algebraMap (MvPolynomial σ ℚ) _ with
        commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
          ((algebraMap (MvPolynomial σ ℚ) _).comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }
    have hinj : Function.Injective e := IsFractionRing.injective (MvPolynomial σ ℚ) _
    convert (algebraicIndependent_X σ ℚ).map' hinj
    simp only [mvpolyLocalizationRingHomDef_5, RingHom.comp_apply, map_X]
    rfl

private theorem aeval_of_mvpoly_lem_77 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) : aux_sym_9536 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, mvpoly_option_ne_zero_lem_2 P, mvpoly_option_lem hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ (b + 2) := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
    _ ≤ G b := hG.2 b

theorem aux_lem_16133 : auxDef_2145 := by
  intro G G' hGG' h_step_22293 g ι _ f hcard hf
  have hz : (mvpolyLocalizationRingHomDef_10 ι).AuxStruct302 (g + 1) fun o => mvpolyLocalizationRingHomDef_5 ι (f o) := by
    refine ⟨hcard.trans (Nat.le_succ g), by simpa using hcard, fun o => ?_⟩
    have h : aeval (mvpolyLocalizationRingHomDef_10 ι).y (f o) = mvpolyLocalizationRingHomDef_5 ι (f o) :=
      (aeval_eq_of_mvpoly_ring_hom_lem_33 (mvpolyLocalizationRingHomDef_5 ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))
    change aux_sym_9536 (g + 1) _ (mvpolyLocalizationRingHomDef_5 ι (f o))
    exact h ▸ aeval_of_mvpoly_lem_77 (mvpolyLocalizationRingHomDef_10 ι).y (hf o)
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h_step_22293 _ (g + 1) _ _ hz
    ((Fintype.card_congr' rfl : Fintype.card (mvpolyLocalizationRingHomDef_10 ι).τ = Fintype.card ι).trans_lt
      (by simp))
  refine ⟨H, h_step_8519, aux_lem_27466 ?_ h_step_53716, aux_injective_lem_244 ?_⟩
  · have hG := hGG'.1
    calc G (g + 1) ≤ G^[2] g := hG.1 ((Nat.lt_succ_self _).trans_le
        ((Nat.le_self_pow (by omega) _).trans (hG.2 g))).le
      _ ≤ G^[99] g := Function.monotone_iterate_of_id_le (aux_sym_5016 hG) (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  · rw [map_zero]
    exact (aeval_eq_of_mvpoly_ring_hom_lem_33 _ f H).symm.trans hH

end AuxNs32
end aux_sym_5167.V.aux_sym_7037
