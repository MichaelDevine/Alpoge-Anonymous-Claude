module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core

section Evaluation
variable {γ ι : Type}

private theorem eq_of_mvpoly_ring_hom_lem_2 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (aux_sym_3563 c x P) = aux_sym_3563 c (k ∘ x) P := by
  simp only [aux_sym_3563, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem eq_of_mvpoly_poly_lem_47 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (aux_sym_7206 c x Θ a) = aux_sym_7206 c (k ∘ x) (k Θ) a := by
  simp only [aux_sym_7206]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => eq_of_mvpoly_ring_hom_lem_2 k c x P

theorem mvpoly_aeval_eq_lem_30 {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) P) = aux_sym_3563 c y P := by
  have h := eq_of_mvpoly_ring_hom_lem_2 (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem mvpoly_eq_lem_29 (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) P) = aux_sym_3563 c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) (X v)) = aux_sym_3563 c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [aux_sym_3563, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [aux_sym_3563, pderiv_X]
      · simp [aux_sym_3563, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_3563, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem mvpoly_le_lem_148 (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aux_sym_3563, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (c : γ → ℤ)

abbrev mvpolyDef_324 : MvPolynomial (Fin s) ℤ := aux_sym_3563 c X 𝓜.dl

abbrev mvpolyLocalizationAlgHomDef : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp (aux_sym_3563 c X)))

def mvpolyLocalizationAlgHomDef_5 (i : Fin s) : mvpolyLocalizationAlgHomDef 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c)) (X i))

def aux_sym_6132 (f : Φ) : mvpolyLocalizationAlgHomDef 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (mvpolyDef_324 𝓜 c)) * aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem mvpoly_localization_lem_4 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c)) (aux_sym_3563 c X P)) :=
  (eq_of_mvpoly_ring_hom_lem_2 ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c)))) c X P).symm

theorem aux_eq_zero_lem_841 : aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp (aux_sym_3563 c X)) :=
    RingHom.ext fun P => mvpoly_localization_lem_4 𝓜 c P
  rw [aux_sym_7206, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem aux_lem_23359 : IsUnit (aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) 𝓜.dl) := by
  rw [mvpoly_localization_lem_4]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem aux_eq_lem_10931 (f : Φ) :
    aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) 𝓜.dl * aux_sym_6132 𝓜 c f = aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [mvpoly_localization_lem_4, aux_sym_6132, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def mvpolyPolyFinsetDef_10 [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem poly_coeff_lem_9 (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) 𝓜.dl * aux_sym_6132 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [aux_eq_lem_10931]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (aux_sym_7206 c (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _)) hr
    have h_step_30850 : Polynomial.eval₂ (aux_sym_3563 c (mvpolyLocalizationAlgHomDef_5 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := aux_eq_zero_lem_841 𝓜 c
    simp only [aux_sym_7206, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, h_step_30850, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, aux_sym_7206, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem aux_eq_lem_12658 {A : Type} [CommRing A] (h_step_9650 φp a a' b b' w u u' : A) (hph : h_step_9650 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : h_step_9650 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (h_step_9650 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem aux_lem_21928 : polyRingHomPrimeDef := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨mvpolyPolyFinsetDef_10 𝓜, by unfold mvpolyPolyFinsetDef_10; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, aux_sym_5102, h_step_34235, aux_sym_5024⟩ := hc (mvpolyLocalizationAlgHomDef 𝓜 c) (mvpolyLocalizationAlgHomDef_5 𝓜 c) (AdjoinRoot.root _) (aux_sym_6132 𝓜 c)
    (aux_lem_23359 𝓜 c) (aux_eq_zero_lem_841 𝓜 c) (aux_eq_lem_10931 𝓜 c)
  have hT : (fun i => aux_sym_6132 𝓜 c (𝓜.fr 𝓜.root i)) = mvpolyLocalizationAlgHomDef_5 𝓜 c := funext aux_sym_5102
  have h_step_7497 : ∀ β, 𝓜.arg (aux_sym_6132 𝓜 c) β =
      fun o : Option (Fin s) => aux_sym_6132 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have aux_sym_7917 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < mvpolyPolyFinsetDef_10 𝓜 := by
    unfold mvpolyPolyFinsetDef_10; omega
  letI : Algebra ℤ (mvpolyLocalizationAlgHomDef 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨mvpolyLocalizationAlgHomDef 𝓜 c, inferInstance,
    { gen := aux_sym_6132 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      aux_sym_8621 := 𝓜.aux_sym_8621
      aux_sym_10494 := 𝓜.aux_sym_10494
      step := 𝓜.step
      P := fun β => aux_sym_3563 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (mvpoly_le_lem_148 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := aux_sym_5024 β hβ
        rw [h_step_7497] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [mvpoly_aeval_eq_lem_30]; exact h1
        · rw [mvpoly_eq_lem_29, mvpoly_aeval_eq_lem_30]; exact h2
        · rw [mvpoly_eq_lem_29, mvpoly_aeval_eq_lem_30]; exact h3
      jac := fun β => aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))
      aux_sym_1200 := by
        show aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 𝓜.root) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_step_34235, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← aux_sym_5102 i]; exact (hinv _).1
      aux_sym_3320 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := aux_sym_5024 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * (∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) * aux_sym_6132 𝓜 c (𝓜.u' β) =
          -(aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 (𝓜.par β)) * (∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * aux_sym_6132 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact aux_eq_lem_12658 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := mvpolyDef_324 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      fld_2087 := by simp
      mvpoly_aeval_fld := ⟨by rw [hT, mvpoly_aeval_eq_lem_30]; exact aux_lem_23359 𝓜 c,
        (mvpoly_le_lem_148 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => aux_sym_3563 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (mvpoly_le_lem_148 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [mvpolyDef_324, mvpoly_aeval_eq_lem_30]; exact poly_coeff_lem_9 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_step_30850 => ?_⟩
  · show (aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β) * ∏ i, aux_sym_6132 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, aux_sym_6132 𝓜 c (𝓜.fr β i) =
      aux_sym_6132 𝓜 c (𝓜.aux_sym_4184 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (aux_sym_3563 c X P) = aux_sym_3563 c T P := fun P =>
      (eq_of_mvpoly_ring_hom_lem_2 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => aux_sym_3563 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyDef_324 𝓜 c)) := by
      rw [mvpolyDef_324, hφ]; exact hdl
    obtain ⟨h_step_7997, hφ1⟩ : ∃ h_step_7997 : Localization.Away (mvpolyDef_324 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, h_step_7997 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (mvpolyDef_324 𝓜 c)) (mvpolyDef_324 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (mvpolyDef_324 𝓜 c) hu P⟩
    have h_step_54229 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp
        (aux_sym_3563 c X))).eval₂ h_step_7997 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show h_step_7997.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyDef_324 𝓜 c))).comp (aux_sym_3563 c X)) =
          aux_sym_3563 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_step_30850
    obtain ⟨χ, hχ, h_step_40132⟩ : ∃ χ : mvpolyLocalizationAlgHomDef 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = h_step_7997 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift h_step_7997 Θ h_step_54229, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_step_34301 : χ ∘ mvpolyLocalizationAlgHomDef_5 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, mvpolyLocalizationAlgHomDef_5, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (aux_sym_6132 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [aux_sym_5102 i]; exact congrFun h_step_34301 i
    · show aux_sym_3563 c T 𝓜.dl * χ (aux_sym_6132 𝓜 c f) = aux_sym_7206 c T Θ (𝓜.el f)
      rw [← h_step_34301, ← h_step_40132, ← eq_of_mvpoly_ring_hom_lem_2, ← eq_of_mvpoly_poly_lem_47, ← map_mul, aux_eq_lem_10931]

end aux_sym_5167.aux_sym_10678.AuxNs5246
