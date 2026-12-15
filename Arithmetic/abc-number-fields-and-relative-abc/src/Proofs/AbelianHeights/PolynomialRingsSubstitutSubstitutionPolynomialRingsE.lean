import Proofs.WittSubspace.WittSubspaceNs60HomogenizeSpecialize

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_414 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_600 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_540 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_414]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_98 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section PolynomialRingsNs2322
variable {γ α β σ μ R : Type} [CommRing R]

def mvpolyPolyAbsDef_70 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename
                           (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X
                          (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1220 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (mvpolyPolyAbsDef_70 den num e u a E mon q) =
      mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : MvpolyPolyAbsStruct α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have matrix_linear_le_lem_250 : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (P : MvPolynomial (γ ⊕ MvpolyPolyAbsStruct α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, hmul, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · cases b <;> simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, hmul, deriv_coeff_nat_deg_le_lem_6, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ MvpolyPolyAbsStruct α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      polynomial_rings_eq_of_mvpoly_poly_lem_98]
    simp

end PolynomialRingsNs2322

end Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceWeightNs6

section Height
variable {F : Type} [Field F] [NumberField F]

theorem finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem finrank_eq_zero_lem_10 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_zero_lem_10] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := log_height_le_lem_132 x y⁻¹
  rwa [log_height_eq_lem_14] at h

end Height

theorem deg_tot_deg_le_of_mvpoly_poly_lem_8 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S}
    {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem supp_coeff_mem_of_mvpoly_poly_lem_76 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i,
        (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : a.degree ≤ D := (deg_tot_deg_le_of_mvpoly_poly_lem_8 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel IsPolyCoeffNatDegLePred6]]
  ring

theorem abelian_heights_eq_of_mvpoly_poly_lem_82 {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (abelianHeightsDef_36 c x P) = abelianHeightsDef_36 (fun g => algebraMap (𝓞 F) F (c g))
        (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold abelianHeightsDef_36
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem abelian_heights_prop_lem_234 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4)
    {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : CoreArithmeticNs596 κ r P) : IsMvpolyPolyExistsPred246 κ r t := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_46282, h_ne_zero_hyp_124, h_step_hyp_12052⟩ := h
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun coeff_ne_zero_of_val_lem => (mem_support_iff.mp ha) (h_step_hyp_46282.coeff_eq_zero coeff_ne_zero_of_val_lem)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [IsPolyCoeffNatDegLePred6 a ha, hab] at h1
      rw [IsPolyCoeffNatDegLePred6 b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support,
      monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_lt_hyp_1960
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b =
      algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [h_lt_hyp_1960, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha coeff_ne_zero_of_val_lem => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => coeff_ne_zero_of_val_lem (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp h_ne_zero_hyp_280
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (H.coeff a0) 0).2.2.2.1).trans (h_ne_zero_hyp_124 a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [h_lt_hyp_1960, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha coeff_ne_zero_of_val_lem => ?_, coeff_monomial,
        ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => coeff_ne_zero_of_val_lem (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← IsPolyCoeffNatDegLePred6 a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, WittSubspaceWeightNs6.mvpoly_poly_sum_ne_zero_lem_2]; exact hr
    · rw [h]; exact (((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (h_ne_zero_hyp_124 a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_lt_hyp_1960, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
          Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← IsPolyCoeffNatDegLePred6 a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [h_step_hyp_12052, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
        fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem sum_prod_eq_lem_186 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : WittSubspaceNs64 ι φ → F) (D : F)
    (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    wittSubspaceDef_682 A x D B j s = (∏ f, B f) * ∑ f,
        x (.inr (.inl (f, j))) * x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) ^ A / (B f / D) := by
  classical
  unfold wittSubspaceDef_682
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end WittSubspaceWeightNs6

end Arithmetic2.V.WittSubspaceNs60

end

end
