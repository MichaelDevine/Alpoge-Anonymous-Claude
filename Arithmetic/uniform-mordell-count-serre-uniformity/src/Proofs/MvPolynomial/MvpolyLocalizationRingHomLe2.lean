module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private theorem coeff_sum_le_of_mvpoly_lem_32 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem mvpoly_option_lem {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : aux_sym_388 g p) :
    aux_sym_388 (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (coeff_sum_le_of_mvpoly_lem_32 _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have aux_sym_8526 : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (aux_sym_8526 b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (aux_sym_8526 g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def auxDef_4397 (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (auxDef_4397 ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def mvpolyLocalizationRingHomDef_6 (ι : Type) : MvPolynomial ι ℚ →+* auxDef_4397 ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem aux_injective_lem_191 (ι : Type) : Function.Injective (mvpolyLocalizationRingHomDef_6 ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (auxDef_4397 ι) := charZero_of_injective_ringHom (aux_injective_lem_191 ι)

private def auxDef_9137 (ι : Type) : MvPolynomial ι ℤ →+* auxDef_4397 ι :=
  (mvpolyLocalizationRingHomDef_6 ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem aux_injective_lem_101 (ι : Type) : Function.Injective (auxDef_9137 ι) :=
  (aux_injective_lem_191 ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev auxDef_13284 (ι : Type) [Fintype ι] : AuxNs1828 where
  K := auxDef_4397 ι
  τ := ι
  y := auxDef_9137 ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (mvpolyLocalizationRingHomDef_6 ι).toRatAlgHom) (aux_injective_lem_191 ι)
    convert this using 1
    funext i
    simp [auxDef_9137]

private theorem mvpoly_option_ne_zero_lem_2 {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem aux_lem_16133 : auxDef_2145 := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have aux_sym_9871 : (auxDef_13284 ι).AuxStruct302 (g + 1) (fun o => auxDef_9137 ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), mvpoly_option_ne_zero_lem_2 _, mvpoly_option_lem (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (auxDef_9137 ι (f o)) (auxDef_9137 ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((aeval_eq_of_mvpoly_ring_hom_lem_9 (auxDef_9137 ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := hC (auxDef_13284 ι) (g + 1) (Option ι) _ aux_sym_9871 (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, h_step_8519, aux_sym_6714 h_step_53716 ((aux_le_lem_8254 hL.1 g).trans (hL.2 g)), ?_⟩
  apply aux_injective_lem_101 ι
  rw [map_zero]
  exact (aeval_eq_of_mvpoly_ring_hom_lem_9 (auxDef_9137 ι) f H).symm.trans h_step_21811

end aux_sym_5167.V.aux_sym_7037.AuxNs32
