import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq3
import Proofs.Weierstrass.WeierstrassNumberFieldIdealEq
import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField3
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq3
import Proofs.Weierstrass.WeierstrassPolyAlgHomNeZero
import Proofs.General.AuxLemmas176
import Proofs.General.AuxLemmas606
import Proofs.NumberField.NumberFieldValuationFinrankEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs5033

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def AuxNs118 {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (aux_sym_3129 : Fin 5 → E) (aux_sym_7954 p : ℕ) : Prop :=
  τ (aux_sym_3129 0) ≠ ι (aux_sym_3129 0) ∧ ∃ aux_sym_6643 : HeightOneSpectrum (𝓞 (AuxStruct24 ι τ)), (p : 𝓞 (AuxStruct24 ι τ)) ∈ aux_sym_6643.asIdeal ∧
    Real.log p ≤ Real.log (Core.numberFieldDef_19 aux_sym_6643 (AuxStruct24.right ι τ (aux_sym_3129 0) - AuxStruct24.left ι τ (aux_sym_3129 0)))⁻¹ ∧
    ∀ k ≤ aux_sym_7954, Core.AuxNs272 aux_sym_6643 (fun i => AuxStruct24.left ι τ (aux_sym_3129 i)) (fun i => AuxStruct24.right ι τ (aux_sym_3129 i)) k

theorem mem_of_subfield_lem_2 {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (S : Subfield aux_sym_1797) (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) (hl : l ∈ S) (hsx : aux_sym_10903 l C ∈ S) (aux_sym_799 : aux_decl_162 l C ∈ S)
    (aux_sym_4050 : aux_decl_177 l C ∈ S) (i : Fin 5) : aux_sym_2737 l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : aux_sym_1797) ∈ S := fun n => natCast_mem S n
  have aux_sym_2090 : aux_decl_67 l ∈ S := by unfold aux_decl_67; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem aux_sym_2090 (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem aux_sym_2090 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) aux_sym_799)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : aux_sym_1797) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : aux_sym_1797) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : aux_sym_1797) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : aux_sym_1797) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : aux_sym_1797) ∈ S := by exact_mod_cast hn 7
    have h_step_19903 : (27 : aux_sym_1797) ∈ S := by exact_mod_cast hn 27
    have h_step_20083 : l - 5 * aux_decl_162 l C ∈ S := sub_mem hl (mul_mem h5 aux_sym_799)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem aux_sym_2090 3)) h_step_19903)
      (div_mem (mul_mem aux_sym_2090 h_step_20083) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) aux_sym_2090) aux_sym_799) (mul_mem h7 aux_sym_4050)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem aux_lem_26650 (h_step_48495 : Core.Core) (aux_sym_7299 : aux_sym_8266.L.aux_sym_6390) (h_step_49761 : G.AuxNs632) : weierstrassNumberFieldFinrankDef_20 := by
  intro K _ _ W _ N T hS aux_sym_5204 fr aux_sym_5781 h_step_15953
  by_cases h1 : aux_decl_372 fr.lam ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.aux_sym_2850 aux_sym_5781 : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, h_step_50758, hsub, hfr⟩ := aux_sym_8266.F.aux_lem_11077 K W N T hS fr
  obtain ⟨hl, aux_sym_2321, h_step_296, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (aux_sym_10258 fr T) := hNF
  have _ : IsGalois ℚ (aux_sym_10258 fr T) := h_step_50758
  let ι : aux_sym_7328 W →+* aux_sym_10258 fr T :=
    (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)).codRestrict (aux_sym_10258 fr T) (fun x => hsub x x.2)
  let φ : aux_sym_10258 fr T →+* AlgebraicClosure K := algebraMap (aux_sym_10258 fr T) (AlgebraicClosure K)
  have aux_sym_1264 : ∀ P Q : aux_sym_3628 W, fr.aux_sym_283 (P + Q) = fr.aux_sym_283 P + fr.aux_sym_283 Q := (aux_sym_8266.C.aux_lem_33484 K W fr).2.1
  let h_step_8031 : aux_sym_3628 W →+ (aux_sym_7379 fr.lam).toAffine.Point := AddMonoidHom.mk' fr.aux_sym_283 aux_sym_1264
  have h_step_4382 : Function.Injective fr.aux_sym_283 := (aux_sym_8266.C.aux_lem_33484 K W fr).2.2.1
  have h_step_46626 : addOrderOf (fr.aux_sym_283 T) = N := by
    have := addOrderOf_injective h_step_8031 h_step_4382 T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := aux_sym_8266.C.aux_lem_3361 (aux_sym_10258 fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have h_step_25893 : m aux_sym_2321 = fr.aux_sym_283 T := by
    have h_step_12423 : addOrderOf (m aux_sym_2321) = N := by rw [addOrderOf_injective m hm aux_sym_2321, h_step_296]
    revert hx hy h_step_12423
    rcases aux_sym_2321 with _ | ⟨x, y, hxy⟩
    · intro _ _ h_step_12423
      change addOrderOf (m 0) = N at h_step_12423
      change m 0 = fr.aux_sym_283 T
      rw [map_zero] at h_step_12423 ⊢
      have hN1 : N = 1 := by rw [← h_step_12423, addOrderOf_zero]
      rw [hN1] at h_step_46626
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_step_46626).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_step_46626
      rcases fr.aux_sym_283 T with _ | ⟨x', y', hxy'⟩
      · intro h_step_46626 _ _
        exfalso
        change addOrderOf (0 : (aux_sym_7379 fr.lam).toAffine.Point) = N at h_step_46626
        rw [addOrderOf_zero] at h_step_46626
        rw [← h_step_46626] at h_step_296
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_step_296)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases aux_sym_2321 with _ | ⟨x1, aux_sym_2778, h⟩
  · exfalso
    change addOrderOf (0 : (aux_sym_7379 (⟨fr.lam, hl⟩ : aux_sym_10258 fr T)).toAffine.Point) = N at h_step_296
    rw [addOrderOf_zero] at h_step_296
    omega
  let lL : aux_sym_10258 fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 aux_sym_2778 h)
  have h_step_35666 : Nat.card C = N := by rw [Nat.card_zmultiples, h_step_296]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have h_step_17229 : lL ≠ 0 := fun h0 => (aux_sym_8266.C.aux_lem_4835 K W fr).1 (congrArg Subtype.val h0)
  have aux_sym_2961 : lL ≠ 1 := fun h0 => (aux_sym_8266.C.aux_lem_4835 K W fr).2 (congrArg Subtype.val h0)
  have h_step_48668 : ∀ i, φ (aux_sym_2737 lL C i) = aux_sym_2737 fr.lam (fr.aux_sym_10149 N T N) i := by
    intro i
    have := (aux_sym_8266.F.aux_lem_2381 (aux_sym_10258 fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, h_step_25893] at this
    rw [← this]
    show _ = aux_sym_2737 fr.lam (AddSubgroup.zmultiples (fr.aux_sym_283 ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have h_step_36023 : ∀ aux_sym_6713 : (aux_sym_7328 W)[X], ∀ i, (aux_sym_6713.map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K))).coeff i ∈ aux_sym_7328 W :=
    fun aux_sym_6713 i => by rw [Polynomial.coeff_map]; exact (aux_sym_6713.coeff i).2
  have hf : f fr.lam = (f fr.aux_sym_5451).map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := aux_sym_8266.F.aux_lem_23692 K W N T hS fr N dvd_rfl
  have hsx : aux_sym_10903 fr.lam (fr.aux_sym_10149 N T N) ∈ aux_sym_7328 W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (aux_sym_7328 W)[X]).map (algebraMap _ _) by simp]
      exact h_step_36023 _ i)
    simpa [aux_sym_10903] using this
  have aux_sym_799 : aux_decl_162 fr.lam (fr.aux_sym_10149 N T N) ∈ aux_sym_7328 W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact h_step_36023 _ i)
    simpa [aux_decl_162] using this
  have aux_sym_4050 : aux_decl_177 fr.lam (fr.aux_sym_10149 N T N) ∈ aux_sym_7328 W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.aux_sym_5451).map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.aux_sym_5451)).map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)))) =
          (2 * f fr.aux_sym_5451 + X * derivative (f fr.aux_sym_5451)).map (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact h_step_36023 _ i)
    simpa [aux_decl_177] using this
  have h_step_28830 : ∀ i, aux_sym_2737 fr.lam (fr.aux_sym_10149 N T N) i ∈ aux_sym_7328 W := fun i =>
    mem_of_subfield_lem_2 (aux_sym_7328 W).toSubfield fr.lam _ fr.aux_sym_5451.2 hsx aux_sym_799 aux_sym_4050 i
  let aux_sym_3129 : Fin 5 → aux_sym_7328 W := fun i => ⟨aux_sym_2737 fr.lam (fr.aux_sym_10149 N T N) i, h_step_28830 i⟩
  have hy0 : ∀ i, ι (aux_sym_3129 i) = aux_sym_2737 lL C i := fun i => Subtype.ext (h_step_48668 i).symm
  have h_step_39166 : aux_sym_3129 0 = fr.aux_sym_5451 := Subtype.ext rfl
  have h_step_30474 : ι fr.aux_sym_5451 = lL := Subtype.ext rfl

  have hyv : (fun i => ι (aux_sym_3129 i)) = aux_sym_2737 lL C := funext hy0
  have h_step_52168 : aux_sym_8606 aux_sym_3129 := (aux_sym_8266.G.aux_lem_29779 (aux_sym_7328 W) (aux_sym_10258 fr T) ι aux_sym_3129 0).1.mp (by
    rw [hyv]; exact aux_sym_8266.V.aux_lem_4416 _ lL h_step_17229 aux_sym_2961 C)
  have h_step_9743 : ¬ aux_decl_372 (aux_sym_3129 0) ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ) := by
    rw [h_step_39166, AuxNs2877.aux_eq_lem_4127]; exact h1
  have h_step_38439 : ¬ Core.AuxNs3273 aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781) := by
    intro hL
    have hL' := (aux_sym_8266.G.aux_lem_29779 (aux_sym_7328 W) (aux_sym_10258 fr T) ι aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781)).2.mpr hL
    rw [hyv] at hL'
    have := aux_sym_7299 (aux_sym_10258 fr T) N (Core.aux_sym_2850 aux_sym_5781) lL x1 aux_sym_2778 h h_step_17229 aux_sym_2961 aux_sym_5204 h_step_296 hL'
    exact h2 (by exact_mod_cast this)
  have h_step_946 : aux_decl_372 lL = aux_decl_372 fr.lam := (aux_sym_8266.G.aux_lem_33105 (aux_sym_10258 fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.aux_sym_3975 aux_sym_3129) / (Module.finrank ℚ (aux_sym_7328 W) : ℝ) ≤
      5 * aux_decl_372 fr.lam + 25 * Real.log (6 * N) := by
    have h3 := aux_sym_8266.G.aux_lem_7585 (aux_sym_7328 W) (aux_sym_10258 fr T) ι (Fin 6) (G.aux_sym_3975 aux_sym_3129) (aux_ne_zero_lem_517 aux_sym_3129)
    rw [eq_of_ring_hom_lem_289, hyv, aux_eq_lem_5834] at h3
    rw [← h3]
    have aux_sym_10106 := aux_sym_8266.V.aux_lem_25142 (aux_sym_10258 fr T) lL h_step_17229 aux_sym_2961 C
    have h_step_26621 : aux_sym_61 lL C = N := h_step_35666
    rw [h_step_26621, h_step_946] at aux_sym_10106
    exact aux_sym_10106
  have key : ∀ p ∈ Ps, ∃ τ : aux_sym_7328 W →+* aux_sym_10258 fr T, AuxNs118 ι τ aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781) p := by
    intro p hp
    obtain ⟨hpp, hMp, h_step_15161, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact h_step_15161 ⟨3 * N, by ring⟩
    rcases aux_sym_8266.F.aux_sym_2566 (aux_sym_7328 W) fr.aux_sym_5451 (aux_sym_10258 fr T) ι p hpp hp2 hpd with
      ⟨v, h_step_40064, h_step_21078⟩ | ⟨s, hs, w, h_step_38512, hcong, aux_sym_7472⟩
    · exfalso
      obtain ⟨aux_sym_6643, c, hc, hwc⟩ := h_step_49761 (aux_sym_7328 W) (aux_sym_10258 fr T) ι v
      have hmem := mem_of_number_field_ring_hom_lem ι v aux_sym_6643 c hc hwc p h_step_40064
      obtain ⟨hu1, hu2⟩ := hunit aux_sym_6643 hmem
      obtain ⟨hA1, -⟩ := aux_sym_8266.G.aux_lem_30495 (aux_sym_7328 W) aux_sym_6643
      have e1 : Core.numberFieldDef_19 v (ι fr.aux_sym_5451) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.numberFieldDef_19 v (1 - ι fr.aux_sym_5451) = 1 := by
        rw [show (1 : aux_sym_10258 fr T) - ι fr.aux_sym_5451 = ι (1 - fr.aux_sym_5451) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases h_step_21078 with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [h_step_30474] at hs hcong
      obtain ⟨aux_sym_6643, h_step_25672, h_step_1978, h_step_28244⟩ := ring_hom_log_le_of_number_field_lem h_step_49761 ι aux_sym_3129 lL x1 aux_sym_2778 h N aux_sym_5204 h_step_296 hy0 p hpp h_step_15161
        (Core.aux_sym_2850 aux_sym_5781) hMp s hs w h_step_38512 hcong aux_sym_7472
      refine ⟨(s : aux_sym_10258 fr T →+* aux_sym_10258 fr T).comp ι, ?_, aux_sym_6643, h_step_25672, h_step_1978, h_step_28244⟩
      rw [h_step_39166]
      show s (ι fr.aux_sym_5451) ≠ ι fr.aux_sym_5451
      rw [h_step_30474]
      exact hs
  classical
  let h_step_14413 : ℕ → (aux_sym_7328 W →+* aux_sym_10258 fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have h_step_30769 : ∀ p (hp : p ∈ Ps), AuxNs118 ι (h_step_14413 p) aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781) p := by
    intro p hp
    have : h_step_14413 p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have h_step_8519 : 0 ≤ aux_decl_372 fr.lam := IntermediateFieldNumberFieldNs21.aux_le_lem_7207 _
  have h_step_46413 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < aux_sym_5781 := by exact_mod_cast (show (0 : ℕ) < aux_sym_5781 by omega)
  have h_step_54353 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image h_step_14413).card ≤ Module.finrank ℚ (aux_sym_7328 W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image h_step_14413)
      (t := (Finset.univ : Finset (aux_sym_7328 W →+* AlgebraicClosure (aux_sym_10258 fr T))))
      (fun τ => (algebraMap (aux_sym_10258 fr T) (AlgebraicClosure (aux_sym_10258 fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (aux_sym_10258 fr T) (AlgebraicClosure (aux_sym_10258 fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := sum_le_of_finset_lem_77 Ps h_step_14413 (Module.finrank ℚ (aux_sym_7328 W)) hcard
    ((Module.finrank ℚ (aux_sym_7328 W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, h_step_34404⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => h_step_14413 p = τ), AuxNs118 ι τ aux_sym_3129 (Core.aux_sym_2850 aux_sym_5781) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := h_step_30769 p hp
        rw [hpτ] at this
        exact this
      have h_step_17305 : p0 ∈ Ps.filter (fun p => h_step_14413 p = τ) := Finset.mem_filter.mpr ⟨hp0, h_step_34404⟩
      let h_step_114 : ℕ → HeightOneSpectrum (𝓞 (AuxStruct24 ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => h_step_14413 p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 h_step_17305).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => h_step_14413 p = τ)),
          (p : 𝓞 (AuxStruct24 ι τ)) ∈ (h_step_114 p).asIdeal ∧
          Real.log p ≤ Real.log (Core.numberFieldDef_19 (h_step_114 p) (AuxStruct24.right ι τ (aux_sym_3129 0) - AuxStruct24.left ι τ (aux_sym_3129 0)))⁻¹ ∧
          ∀ k ≤ Core.aux_sym_2850 aux_sym_5781, Core.AuxNs272 (h_step_114 p) (fun i => AuxStruct24.left ι τ (aux_sym_3129 i))
            (fun i => AuxStruct24.right ι τ (aux_sym_3129 i)) k := by
        intro p hpf
        have : h_step_114 p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn h_step_114 (Ps.filter (fun p => h_step_14413 p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, aux_sym_4132, -⟩ := aux_sym_8266.G.aux_lem_30495 (AuxStruct24 ι τ) (h_step_114 b)
        have := ((aux_sym_4132 b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := aux_le_lem_9020 h_step_48495 aux_sym_8266.G.aux_lem_12837 aux_sym_8266.G.aux_lem_29779 ι τ aux_sym_3129 h_step_52168 (hspec p0 h_step_17305).1 aux_sym_5781
        h_step_15953 h_step_9743 h_step_38439 _ hB _ h_step_114 hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have aux_sym_8921 : (Module.finrank ℚ (AuxStruct24 ι τ) : ℝ) ≤ (Module.finrank ℚ (aux_sym_7328 W) : ℝ) ^ 2 := by
        exact_mod_cast finrank_le_of_number_field_ring_hom_lem_7 ι τ
      have h2B : 2 * (5 * aux_decl_372 fr.lam + 25 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ) := by
        have : 2 * (5 * aux_decl_372 fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (AuxStruct24 ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (Core.aux_sym_2850 aux_sym_5781 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_8921 h_step_54353)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end aux_sym_8266.F.AuxNs5033

namespace aux_sym_8266.F

theorem aux_lem_23445 (h_step_48495 : Core.Core) (aux_sym_7299 : aux_sym_8266.L.aux_sym_6390) : weierstrassNumberFieldFinrankDef_20 :=
  AuxNs5033.aux_lem_26650 h_step_48495 aux_sym_7299 aux_sym_8266.G.aux_lem_29042

end aux_sym_8266.F
