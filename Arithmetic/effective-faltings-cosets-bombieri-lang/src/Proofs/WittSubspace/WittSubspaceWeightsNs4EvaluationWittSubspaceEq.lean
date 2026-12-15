module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

section Evaluation
variable {γ ι : Type}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_22 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (mvpolyPolyDef_454 c x P) = mvpolyPolyDef_454 c (k ∘ x) P := by
  simp only [mvpolyPolyDef_454, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem witt_subspace_eq_of_mvpoly_poly_lem_356 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (zmodDef_250 c x Θ a) = zmodDef_250 c (k ∘ x) (k Θ) a := by
  simp only [zmodDef_250]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => witt_subspace_eq_of_mvpoly_poly_lem_22 k c x P

theorem mvpoly_poly_eq_lem_560 {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) P) = mvpolyPolyDef_454 c y P := by
  have h := witt_subspace_eq_of_mvpoly_poly_lem_22 (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem mvpoly_poly_deriv_eq_lem_32 (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) P) = mvpolyPolyDef_454 c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) (X v)) = mvpolyPolyDef_454 c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [mvpolyPolyDef_454, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [mvpolyPolyDef_454, pderiv_X]
      · simp [mvpolyPolyDef_454, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_454, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem mvpoly_poly_tot_deg_le_lem_108 (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [mvpolyPolyDef_454, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (c : γ → ℤ)

abbrev mvpolyPolyDef_1326 : MvPolynomial (Fin s) ℤ := mvpolyPolyDef_454 c X 𝓜.dl

abbrev MvpolyPolyStruct44 : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp (mvpolyPolyDef_454 c X)))

def mvpolyPolyDef_1206 (i : Fin s) : MvpolyPolyStruct44 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c)) (X i))

def mvpolyPolyDef_820 (f : Φ) : MvpolyPolyStruct44 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (mvpolyPolyDef_1326 𝓜 c)) * zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem mvpoly_poly_eq_lem_678 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c)) (mvpolyPolyDef_454 c X P)) :=
  (witt_subspace_eq_of_mvpoly_poly_lem_22 ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c)))) c X P).symm

theorem mvpoly_poly_eq_zero_lem_134 : zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp (mvpolyPolyDef_454 c X)) :=
    RingHom.ext fun P => mvpoly_poly_eq_lem_678 𝓜 c P
  rw [zmodDef_250, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem witt_subspace_eq_lem_2514 : IsUnit (mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) 𝓜.dl) := by
  rw [mvpoly_poly_eq_lem_678]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem witt_subspace_eq_lem_2356 (f : Φ) :
    mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) 𝓜.dl * mvpolyPolyDef_820 𝓜 c f = zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [mvpoly_poly_eq_lem_678, mvpolyPolyDef_820, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def polyCoeffNatDegDef [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem poly_coeff_prop_of_sum_lem (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) 𝓜.dl * mvpolyPolyDef_820 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [witt_subspace_eq_lem_2356]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (zmodDef_250 c (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _)) hr
    have h_prod_ne_zero_hyp_6 : Polynomial.eval₂ (mvpolyPolyDef_454 c (mvpolyPolyDef_1206 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := mvpoly_poly_eq_zero_lem_134 𝓜 c
    simp only [zmodDef_250, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, h_prod_ne_zero_hyp_6, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, zmodDef_250, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem witt_subspace_eq_lem_2718 {A : Type} [CommRing A] (h_step_hyp_10986 φp a a' b b' w u u' : A) (hph : h_step_hyp_10986 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : h_step_hyp_10986 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (h_step_hyp_10986 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem witt_subspace_eq_lem_2352 : WittPrimeNatDegStruct2 := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨polyCoeffNatDegDef 𝓜, by unfold polyCoeffNatDegDef; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_38746, core_arithmetic_exists_lem_630⟩ := hc (MvpolyPolyStruct44 𝓜 c) (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) (mvpolyPolyDef_820 𝓜 c)
    (witt_subspace_eq_lem_2514 𝓜 c) (mvpoly_poly_eq_zero_lem_134 𝓜 c) (witt_subspace_eq_lem_2356 𝓜 c)
  have hT : (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.fr 𝓜.root i)) = mvpolyPolyDef_1206 𝓜 c := funext witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_8506 : ∀ β, 𝓜.arg (mvpolyPolyDef_820 𝓜 c) β =
      fun o : Option (Fin s) => mvpolyPolyDef_820 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have supp_coeff_le_of_mvpoly_poly_lem_80 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < polyCoeffNatDegDef 𝓜 := by
    unfold polyCoeffNatDegDef; omega
  letI : Algebra ℤ (MvpolyPolyStruct44 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨MvpolyPolyStruct44 𝓜 c, inferInstance,
    { gen := mvpolyPolyDef_820 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      finrank_le_lem_280 := 𝓜.finrank_le_lem_280
      nat_deg_prop_of_poly_coeff_lem_2 := 𝓜.nat_deg_prop_of_poly_coeff_lem_2
      step := 𝓜.step
      P := fun β => mvpolyPolyDef_454 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (mvpoly_poly_tot_deg_le_lem_108 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := core_arithmetic_exists_lem_630 β hβ
        rw [h_step_hyp_8506] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [mvpoly_poly_eq_lem_560]; exact h1
        · rw [mvpoly_poly_deriv_eq_lem_32, mvpoly_poly_eq_lem_560]; exact h2
        · rw [mvpoly_poly_deriv_eq_lem_32, mvpoly_poly_eq_lem_560]; exact h3
      jac := fun β => mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))
      prod_eq_lem_36 := by
        show mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 𝓜.root) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_step_hyp_38746, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]; exact (hinv _).1
      prod_eq_lem_146 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := core_arithmetic_exists_lem_630 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * (∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) * mvpolyPolyDef_820 𝓜 c (𝓜.u' β) =
          -(mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 (𝓜.par β)) * (∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * mvpolyPolyDef_820 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact witt_subspace_eq_lem_2718 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := mvpolyPolyDef_1326 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      prop_fld_1652 := by simp
      tot_deg_le_fld_4 := ⟨by rw [hT, mvpoly_poly_eq_lem_560]; exact witt_subspace_eq_lem_2514 𝓜 c,
        (mvpoly_poly_tot_deg_le_lem_108 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => mvpolyPolyDef_454 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (mvpoly_poly_tot_deg_le_lem_108 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [mvpolyPolyDef_1326, mvpoly_poly_eq_lem_560]; exact poly_coeff_prop_of_sum_lem 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_prod_ne_zero_hyp_6 => ?_⟩
  · show (mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.fr β i) =
      mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyPolyDef_454 c X P) = mvpolyPolyDef_454 c T P := fun P =>
      (witt_subspace_eq_of_mvpoly_poly_lem_22 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => mvpolyPolyDef_454 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyPolyDef_1326 𝓜 c)) := by
      rw [mvpolyPolyDef_1326, hφ]; exact hdl
    obtain ⟨h_mvpoly_poly_hyp_26, hφ1⟩ : ∃ h_mvpoly_poly_hyp_26 : Localization.Away (mvpolyPolyDef_1326 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, h_mvpoly_poly_hyp_26 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (mvpolyPolyDef_1326 𝓜 c)) (mvpolyPolyDef_1326 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (mvpolyPolyDef_1326 𝓜 c) hu P⟩
    have h_step_hyp_61292 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp
        (mvpolyPolyDef_454 c X))).eval₂ h_mvpoly_poly_hyp_26 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show h_mvpoly_poly_hyp_26.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp (mvpolyPolyDef_454 c X)) =
          mvpolyPolyDef_454 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_prod_ne_zero_hyp_6
    obtain ⟨χ, hχ, h_step_hyp_45468⟩ : ∃ χ : MvpolyPolyStruct44 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = h_mvpoly_poly_hyp_26 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift h_mvpoly_poly_hyp_26 Θ h_step_hyp_61292, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_mem_hyp_2666 : χ ∘ mvpolyPolyDef_1206 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, mvpolyPolyDef_1206, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (mvpolyPolyDef_820 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138 i]; exact congrFun h_mem_hyp_2666 i
    · show mvpolyPolyDef_454 c T 𝓜.dl * χ (mvpolyPolyDef_820 𝓜 c f) = zmodDef_250 c T Θ (𝓜.el f)
      rw [← h_mem_hyp_2666, ← h_step_hyp_45468, ← witt_subspace_eq_of_mvpoly_poly_lem_22, ← witt_subspace_eq_of_mvpoly_poly_lem_356, ← map_mul, witt_subspace_eq_lem_2356]

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
