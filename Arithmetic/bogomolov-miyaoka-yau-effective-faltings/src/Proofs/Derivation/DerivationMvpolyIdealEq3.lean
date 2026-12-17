import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs5614

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_sym_226 {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem mvpoly_ideal_mem_lem_4 {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def auxDef_3873 (V : AuxNs400 L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.aux_sym_7565 b :=
  aeval fun a => ⟨V.x a / V.x b, aux_mem_lem_2109 V b a⟩

theorem aeval_eq_of_mvpoly_lem_205 (V : AuxNs400 L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (auxDef_3873 V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, auxDef_3873, comp_aeval]
  rfl

theorem aux_eq_lem_15596 (V : AuxNs400 L K) (b : Fin (V.M + 1)) (c : V.aux_sym_7565 b) : ∃ P, auxDef_3873 V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [aeval_eq_of_mvpoly_lem_205]; exact hP)⟩

section ev

variable {V : AuxNs400 L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def auxDef_12628 (c : V.aux_sym_7565 b) : L := aeval (fun a => y a / y b) (aux_eq_lem_15596 V b c).choose

include hcp in
theorem aeval_eq_of_mvpoly_lem_102 (P : MvPolynomial (Fin (V.M + 1)) L) :
    auxDef_12628 y (auxDef_3873 V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (aux_eq_lem_15596 V b (auxDef_3873 V b P)).choose_spec
  have h := hcp ((aux_eq_lem_15596 V b (auxDef_3873 V b P)).choose - P) (by
    rw [map_sub, ← aeval_eq_of_mvpoly_lem_205, ← aeval_eq_of_mvpoly_lem_205, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def aux_decl_984 : V.aux_sym_7565 b →ₐ[L] L where
  toFun := auxDef_12628 y
  map_one' := by rw [← map_one (auxDef_3873 V b), aeval_eq_of_mvpoly_lem_102 hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := aux_eq_lem_15596 V b c
    obtain ⟨Q, rfl⟩ := aux_eq_lem_15596 V b d
    rw [← map_mul, aeval_eq_of_mvpoly_lem_102 hcp, aeval_eq_of_mvpoly_lem_102 hcp, aeval_eq_of_mvpoly_lem_102 hcp, map_mul]
  map_zero' := by rw [← map_zero (auxDef_3873 V b), aeval_eq_of_mvpoly_lem_102 hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := aux_eq_lem_15596 V b c
    obtain ⟨Q, rfl⟩ := aux_eq_lem_15596 V b d
    rw [← map_add, aeval_eq_of_mvpoly_lem_102 hcp, aeval_eq_of_mvpoly_lem_102 hcp, aeval_eq_of_mvpoly_lem_102 hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (auxDef_3873 V b) r, aeval_eq_of_mvpoly_lem_102 hcp, AlgHom.commutes]

theorem aeval_eq_of_mvpoly_lem_92 (P : MvPolynomial (Fin (V.M + 1)) L) :
    aux_decl_984 hcp (auxDef_3873 V b P) = aeval (fun a => y a / y b) P :=
  aeval_eq_of_mvpoly_lem_102 hcp P

def aux_sym_154 : PrimeSpectrum (V.aux_sym_7565 b) := ⟨RingHom.ker (aux_decl_984 hcp), RingHom.ker_isPrime _⟩

theorem aux_iff_lem_492 (c : V.aux_sym_7565 b) : c ∈ (aux_sym_154 hcp).asIdeal ↔ aux_decl_984 hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : AuxNs400 L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.aux_sym_7565 b))

theorem aux_sym_2419 : V.aux_sym_7565 b ≤ aux_decl_367 q := fun _ h => aux_mem_lem_2205 q h

def subalgebraDef_5 : Algebra (V.aux_sym_7565 b) (aux_decl_367 q) := (Subalgebra.inclusion (aux_sym_2419 q)).toRingHom.toAlgebra

attribute [local instance] subalgebraDef_5

theorem aux_sym_8097 : IsScalarTower L (V.aux_sym_7565 b) (aux_decl_367 q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem localization_lem_3 : IsLocalization q.asIdeal.primeCompl (aux_decl_367 q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.aux_sym_7565 b) : K)⁻¹, aux_mem_lem_290 s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (aux_ne_zero_lem_578 s.2))⟩
  · obtain ⟨s, hs, h⟩ := aux_lem_30767.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : aux_decl_367 q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] subalgebraDef_5

theorem aux_decl_21 (h_step_46992 : AuxNs5668) (h_step_10666 : derivationIdealRingHomDef_3) (h_step_5293 : auxDef_2388) : mvpolyRingHomSubringDef_2 := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => h_step_5293 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := aux_sym_154 hcp with hq
  have := localization_lem_3 q
  have := aux_sym_8097 q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (aux_decl_984 hcp (s : V.aux_sym_7565 b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((aux_iff_lem_492 hcp _).2 h)
  let aux_sym_10716 : aux_decl_367 q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have h_step_36172 : ∀ c, aux_sym_10716 (algebraMap (V.aux_sym_7565 b) (aux_decl_367 q) c) = aux_decl_984 hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : aux_decl_367 q) (s c : V.aux_sym_7565 b), (s : K) * r = c → aux_sym_10716 r * aux_decl_984 hcp s = aux_decl_984 hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (aux_decl_367 q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← h_step_36172, ← h_step_36172, ← map_mul, h']
  let h_step_53711 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] aux_decl_367 q :=
    (IsScalarTower.toAlgHom L (V.aux_sym_7565 b) (aux_decl_367 q)).comp (auxDef_3873 V b)
  have h_step_2279 : ∀ P, (h_step_53711 P : K) = aeval f P := fun P => aeval_eq_of_mvpoly_lem_205 V b P
  have h_step_52803 : ∀ P, aux_sym_10716 (h_step_53711 P) = aeval g P := fun P => (h_step_36172 _).trans (aeval_eq_of_mvpoly_lem_92 hcp P)
  have hunit : ∀ r : aux_decl_367 q, aux_sym_10716 r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := aux_lem_30767.1 r.2
    have hs' : aux_decl_984 hcp s ≠ 0 := fun h' => hs ((aux_iff_lem_492 hcp _).2 h')
    have hc : aux_decl_984 hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have h_step_9736 : (⟨_, hsr⟩ : V.aux_sym_7565 b) ∉ q.asIdeal := fun h' => hc ((aux_iff_lem_492 hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => aux_ne_zero_lem_578 h_step_9736 (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, aux_lem_30767.2 ⟨⟨_, hsr⟩, h_step_9736, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.aux_sym_7565 b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → aux_decl_367 q := fun j => h_step_53711 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have h_step_16738 : ∀ r : aux_decl_367 q, aux_sym_10716 r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := aux_lem_30767.1 r.2
      obtain ⟨P, hP⟩ := aux_eq_lem_15596 V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, aeval_eq_of_mvpoly_lem_92] at h1
        exact h1.symm
      have h_step_7877 := mvpoly_ideal_mem_lem_4 g P
      rw [hPz, map_zero, sub_zero] at h_step_7877
      have h1 : h_step_53711 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem h_step_53711 h_step_7877
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨aux_sym_8803, h_step_10668, hsP, h_step_49645⟩ := hrel i
        have hQ : h_step_53711 (aux_sym_8803 * (X i - C (y i / y b)) - ∑ j, h_step_10668 j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [h_step_2279]; exact h_step_49645)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (h_step_53711 aux_sym_8803) (by rw [h_step_52803]; exact hsP)).exists_left_inv
        have h3 : h_step_53711 (X i - C (g i)) = w * ∑ j, h_step_53711 (h_step_10668 j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (aux_decl_367 q) s = h_step_53711 P := Subtype.ext (by
        rw [h_step_2279, ← aeval_eq_of_mvpoly_lem_205, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (aux_decl_367 q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = h_step_53711 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker aux_sym_10716 := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, h_step_52803]
      exact hle h
  have aux_sym_6647 : ∀ r : aux_decl_367 q, (r : K) ∈ aux_decl_313 V b q ↔ aux_sym_10716 r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(aux_iff_lem_492 hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((aux_iff_lem_492 hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := aux_lem_30767.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (aux_iff_lem_492 hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have h_step_26873 : aux_decl_369 (V.aux_sym_5398 b q) z = aux_decl_313 V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → aux_decl_367 q := fun i => ⟨c i, aux_lem_30767.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : aux_decl_367 q) : K) := by
        simp [cr, z]
      rw [h1, aux_sym_6647]
      exact (h_step_16738 _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have h_step_25227 : w ∈ aux_decl_367 q := aux_subset_lem_78 q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((h_step_16738 ⟨w, h_step_25227⟩).1 ((aux_sym_6647 ⟨w, h_step_25227⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (aux_decl_984 hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, h_step_35907, hpres⟩ := h_step_46992 L K V n b q z hn hmax h_step_26873
  let aux_sym_10287 : Fin n → Derivation L (aux_decl_367 q) (aux_decl_367 q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, aux_lem_30767.2 (hpres q le_rfl i r (aux_lem_30767.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have h_step_21353 : ∀ a i, aux_sym_10287 a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : aux_decl_367 q) else 0 : aux_decl_367 q) : K)
    rw [h_step_35907.1 a i]
    split_ifs <;> rfl
  have h_step_16721 : IsNoetherianRing (V.aux_sym_7565 b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (aux_decl_367 q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (aux_decl_367 q) h_step_16721
  obtain ⟨-, hK⟩ := h_step_10666 n L (aux_decl_367 q) aux_sym_10716 t aux_sym_10287 hunit h_step_16738 h_step_21353
  have : IsFractionRing (aux_decl_367 q) K := IsFractionRing.of_field (R := aux_decl_367 q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := aux_lem_33464 V b w
    exact ⟨⟨a, aux_sym_2419 q ha⟩, ⟨s, aux_sym_2419 q hs⟩, rfl⟩
  obtain ⟨A, φ, aux_sym_1515, aux_sym_398⟩ := hK K
  refine ⟨A, φ, aux_sym_1515, fun G H e hG hH h_step_26561 => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have h_step_48548 : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact aux_sym_226 hG _ _
  have h_step_39941 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact aux_sym_226 hH _ _
  have h_step_17485 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact aux_sym_226 hG _ _
  have h_step_26563 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact aux_sym_226 hH _ _
  have h_step_44158 : aeval g H ≠ 0 := by
    rw [h_step_26563] at h_step_26561
    exact right_ne_zero_of_mul h_step_26561
  obtain ⟨v, aux_sym_6589⟩ := (hunit (h_step_53711 H) (by rw [h_step_52803]; exact h_step_44158)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← h_step_2279]
    exact congrArg Subtype.val aux_sym_6589
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have h_step_6579 : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((h_step_53711 G * v : aux_decl_367 q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, h_step_2279, h_step_6579, h_step_48548, h_step_39941]
    field_simp [pow_ne_zero e hxb]
  have h_step_43194 : aux_sym_10716 (h_step_53711 H) * aux_sym_10716 v = 1 := by rw [← map_mul, aux_sym_6589, map_one]
  rw [h_step_52803] at h_step_43194
  have h_step_41428 : aux_sym_10716 (h_step_53711 G * v) = aeval y G / aeval y H := by
    rw [map_mul, h_step_52803, eq_inv_of_mul_eq_one_right h_step_43194, h_step_17485, h_step_26563]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := aux_sym_398 (h_step_53711 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans h_step_41428⟩

end AuxNs5614

theorem AuxNs5614 : auxDef_3167 := fun h_step_46992 h_step_10666 h_step_5293 =>
  AuxNs5614.aux_decl_21 h_step_46992 h_step_10666 h_step_5293

end aux_sym_5167.AuxNs4562
