module
public import Proofs.Valuation.ValuationMvpolySubmoduleNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs1386
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem alg_hom_finset_eq_of_mvpoly_lem {T : AuxNs3260 ρ} (hT : ∀ j, T.AuxStruct170 j) {t : ℕ} (E : AuxNs3328 T t) {r' : ℕ}
    {ι' : Type} {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : AuxNs3260 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.aux_sym_3628 R ≃+ T'.aux_sym_3628 R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.aux_sym_3628 R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ P : E.aux_sym_3628 L, ∃ (Q : E.aux_sym_3628 L) (u : Fin t → Lˣ),
        P = Q + E.aux_sym_2624 (.ofMul u) ∧ ∃ j z, T'.AuxStruct170 j ∧ T'.aux_sym_6738 (φ L Q) j z ∧ ∀ l, z l ∈ O := by
  classical
  let I : Fin (r + 1) → Ideal (MvPolynomial (Fin (r + 1)) k) := fun b => Ideal.span (insert (X b - 1) (Set.range ρ))
  have hU : ∀ b, ∃ U : T.aux_sym_3628 (MvPolynomial (Fin (r + 1)) k ⧸ I b),
      T.aux_sym_6738 U b fun l => Ideal.Quotient.mkₐ k (I b) (X l) := fun b => by
    refine T.aux_sym_4273 (hT b) ?_ fun i => ?_
    · rw [← map_one (Ideal.Quotient.mkₐ k (I b)), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have h := DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k (I b))) (ρ i)
      refine h.symm.trans ?_
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  choose U hU using hU
  have hfin : ∀ b, ∃ (n : ℕ) (c g : Fin n → MvPolynomial (Fin (r + 1)) k ⧸ I b), ∑ i, c i * g i = 1 ∧
      ∀ i, ∃ Q : E.aux_sym_3628 (Localization.Away (g i)),
        E.proj Q = T.map (IsScalarTower.toAlgHom k _ (Localization.Away (g i))) (U b) := fun b => by
    obtain ⟨s, hs, hQ⟩ := E.lift (U b)
    have h1 : (1 : MvPolynomial (Fin (r + 1)) k ⧸ I b) ∈ Ideal.span s := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.mp h1
    exact ⟨n, c, fun i => g i, by simpa [smul_eq_mul] using hcg, fun i => hQ _ (g i).2⟩
  choose n c g hcg Q hQ using hfin
  choose F hF using fun b i => alg_hom_finset_mem_lem_2 T' (φ _ (Q b i))
  choose a ha using fun b i (w : Localization.Away (g b i)) => aux_lem_4706 (g b i) w
  choose T₀ hT₀ using fun b => alg_hom_finset_mem_of_mvpoly_lem (Ideal.Quotient.mkₐ k (I b))
    (Ideal.Quotient.mkₐ_surjective k (I b))
    (Finset.univ.image (c b) ∪ Finset.univ.image (g b) ∪ Finset.univ.biUnion fun i => (F b i).image (a b i))
  refine ⟨Finset.univ.biUnion T₀, fun L _ _ O hO P => ?_⟩
  obtain ⟨j, x, hx⟩ := T.cover (E.proj P)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxj : x j = 1 := (T.aux_sym_4737 hx).1
  have hxb : x b ≠ 0 := by
    intro h0
    have h1 := hb j (Finset.mem_univ _)
    rw [h0, hxj, map_zero, map_one] at h1
    exact not_le.2 zero_lt_one h1
  set x' : Fin (r + 1) → L := (x b)⁻¹ • x with h_step_35762
  have hx' : T.aux_sym_6738 (E.proj P) b x' := T.smul (hT b) hx (inv_mul_cancel₀ hxb)
  have h_step_31649 : ∀ l, x' l ∈ O := fun l => by
    rw [← O.valuation_le_one_iff, h_step_35762, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, mul_comm]
    calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
          mul_le_mul_left (hb l (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)
  have aux_sym_5181 : I b ≤ RingHom.ker (aeval x') := Ideal.span_le.2 fun q hq => by
    rcases hq with rfl | ⟨i, rfl⟩
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one, (T.aux_sym_4737 hx').1, sub_self]
    · exact RingHom.mem_ker.2 ((T.aux_sym_4737 hx').2 i)
  let ψ : (MvPolynomial (Fin (r + 1)) k ⧸ I b) →ₐ[k] L := Ideal.Quotient.liftₐ (I b) (aeval x') fun q hq => aux_sym_5181 hq
  have hψ : ∀ l, ψ (Ideal.Quotient.mkₐ k (I b) (X l)) = x' l := fun l => by
    change aeval x' (X l) = x' l
    exact aeval_X x' l
  have hmem := hT₀ b L O (fun c' hc' => hO c' (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hc'⟩)) ψ
    fun l => by rw [hψ]; exact h_step_31649 l
  have h_step_29086 : ∀ i, ψ (c b i) ∈ O := fun i =>
    hmem _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_54261 : ∀ i, ψ (g b i) ∈ O := fun i =>
    hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_step_15612 : ∀ i w, w ∈ F b i → ψ (a b i w) ∈ O := fun i w hw =>
    hmem _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩))
  obtain ⟨i, aux_sym_8999, h_step_9622⟩ := ne_zero_of_sum_lem_2 O h_step_29086 h_step_54261 (by simpa using congrArg ψ (hcg b))
  let ψ' : Localization.Away (g b i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (g b i)) (g b i) (f := ψ) (isUnit_iff_ne_zero.2 aux_sym_8999)
  have hcomp : ∀ e, ψ' (algebraMap _ (Localization.Away (g b i)) e) = ψ e := fun e => by
    simp [ψ', IsLocalization.Away.lift_eq]
  obtain ⟨j', z, hj', hz, h_step_27609⟩ := hF b i L O ψ' fun w hw =>
    ha b i w L O ψ'.toRingHom (by simpa [hcomp] using h_step_15612 i w hw) (by simpa [hcomp] using h_step_9622)
  have h2 : T.aux_sym_6738 (T.map ψ (U b)) b x' := by
    have h := T.aux_sym_8828 ψ (hU b)
    simp only [hψ] at h
    exact h
  have h_step_23906 : E.proj (E.map ψ' (Q b i)) = E.proj P := by
    rw [E.proj_map, hQ b i, T.map_map, show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (g b i))) = ψ from
      AlgHom.ext fun e => hcomp e]
    exact T.ext h2 hx'
  obtain ⟨u, hu⟩ := (E.exact (P - E.map ψ' (Q b i))).1 (by rw [map_sub, h_step_23906, sub_self])
  refine ⟨E.map ψ' (Q b i), Additive.toMul u, ?_, j', z, hj', by rw [hφ]; exact hz, h_step_27609⟩
  rw [ofMul_toMul, hu]
  abel

theorem alg_hom_finset_mem_of_mvpoly_lem_3 {T : AuxNs3260 ρ} {t : ℕ} (E : AuxNs3328 T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : AuxNs3260 ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.aux_sym_3628 R ≃+ T'.aux_sym_3628 R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.aux_sym_3628 R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ u : Fin t → Lˣ, (∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O) →
        ∃ j z, T'.AuxStruct170 j ∧ T'.aux_sym_6738 (φ L (E.aux_sym_2624 (.ofMul u))) j z ∧ ∀ l, z l ∈ O := by
  classical
  have hunit : ∀ i, IsUnit (algebraMap (MvPolynomial (Fin t) k) (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k))
      (X i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨F, hF⟩ := alg_hom_finset_mem_lem_2 T' (φ _ (E.aux_sym_2624 (.ofMul fun i => (hunit i).unit)))
  choose a ha using fun w : Localization.Away (∏ i, X i : MvPolynomial (Fin t) k) => aux_lem_4706 (∏ i, X i : MvPolynomial (Fin t) k) w
  obtain ⟨T₀, hT₀⟩ := alg_hom_finset_mem_of_mvpoly_lem (AlgHom.id k (MvPolynomial (Fin t) k)) Function.surjective_id
    (F.image a)
  refine ⟨T₀, fun L _ _ O hO u hu => ?_⟩
  let h_step_36782 : MvPolynomial (Fin t) k →ₐ[k] L := aeval fun i => (u i : L)
  have hp : h_step_36782 (∏ i, X i : MvPolynomial (Fin t) k) = ∏ i, (u i : L) := by simp [h_step_36782]
  have hp0 : IsUnit (h_step_36782 (∏ i, X i : MvPolynomial (Fin t) k)) := by
    rw [hp]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (u i).ne_zero)
  let ψ : Localization.Away (∏ i, X i : MvPolynomial (Fin t) k) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (∏ i, X i : MvPolynomial (Fin t) k))
      (∏ i, X i : MvPolynomial (Fin t) k) (f := h_step_36782) hp0
  have hcomp : ∀ e, ψ (algebraMap _ (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k)) e) = h_step_36782 e := fun e => by
    simp [ψ, IsLocalization.Away.lift_eq]
  have hmem := hT₀ L O hO h_step_36782 fun i => by simpa [h_step_36782] using (hu i).1
  have h_step_20477 : (ψ (algebraMap _ (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k)) (∏ i, X i : MvPolynomial (Fin t) k)))⁻¹ ∈ O := by
    rw [hcomp, hp, ← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => (hu i).2
  obtain ⟨j, z, hj, hz, h_step_27609⟩ := hF L O ψ fun w hw =>
    ha w L O ψ.toRingHom (by simpa [hcomp] using hmem _ (Finset.mem_image_of_mem _ hw)) (by simpa using h_step_20477)
  have h_step_44887 : E.map ψ (E.aux_sym_2624 (.ofMul fun i => (hunit i).unit)) = E.aux_sym_2624 (.ofMul u) := by
    rw [E.alg_hom_fld_16]
    congr 2
    funext i
    apply Units.ext
    simp [hcomp, h_step_36782]
  refine ⟨j, z, hj, ?_, h_step_27609⟩
  rw [← h_step_44887, hφ]
  exact hz

end AuxNs1386
end AuxNs3019.AuxNs3294
