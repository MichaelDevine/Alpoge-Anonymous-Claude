import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs3381

theorem power_series_laurent_eq_zero_lem {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have aux_sym_8036 : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists aux_sym_8036).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def laurentAlgHomDef_2 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem power_series_laurent_eq_of_poly_lem {k : Type} [Field k] (p : k[X]) :
    laurentAlgHomDef_2 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (laurentAlgHomDef_2 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [laurentAlgHomDef_2, LaurentSeries.algebraMap_apply]
    · simp [laurentAlgHomDef_2]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (laurentAlgHomDef_2 k).comp (Polynomial.aeval (X + C a))

theorem aux_eq_lem_2573 {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, power_series_laurent_eq_of_poly_lem, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem aeval_lem_10 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← aux_eq_lem_2573, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, power_series_laurent_eq_of_poly_lem]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact power_series_laurent_eq_zero_lem _ (by rw [h0]; exact hp)

theorem finrank_alg_hom_eq_lem_8 {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have aux_sym_5060 : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq aux_sym_5060)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem aeval_eq_of_ring_hom_lem {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem poly_eq_lem_115 {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem poly_eq_lem_195 {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((aux_decl_107 n).map (Int.castRingHom k)).natDegree = n := by
  have : ((aux_decl_107 n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [aux_decl_107, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem aux_lem_31919 {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (h_step_32314 : evalDef_15) (h_step_51255 : AuxNs285) (h_step_868 : AuxNs2013) (h_step_50413 : auxDef_6867)
    (h_step_25891 : laurentAlgHomCoeffDef) (h_step_50314 : AuxNs2513) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * aux_decl_107 n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : AuxNs1564 ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (aux_decl_107 n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      AuxNs1254.finrankAlgHomDef_2 2 (aeval x (aux_decl_107 n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (aux_decl_107 n) ∧
      auxDef_1945 j (algebraMap E K' x) (algebraMap E K' y) a b ∧ auxDef_1945 j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ auxDef_11259 k K' (n + 1) := by
  obtain ⟨h_step_42554, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => h_step_42554 (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (aux_decl_107 n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have h_step_53182 : G.natDegree = 3 := poly_eq_lem_115
  have h_step_22732 : 0 < H.natDegree := by rw [hH, poly_eq_lem_195 n hn]; exact hn
  have h_step_39941 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (aux_decl_107 n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_step_48548 : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have h_step_50015 : AuxNs5030 2 (aeval x (aux_decl_107 n)) := by
    rw [← h_step_39941]; exact (h_step_50314 k E E G H x y inferInstance h2 hGH h_step_53182 h_step_22732 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := h_step_50413 E 2 (aeval x (aux_decl_107 n)) two_pos h_step_50015
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_51548 : 0 < G.natDegree := by rw [h_step_53182]; norm_num
  obtain ⟨j, hj⟩ := h_step_32314 k E G x y h2 hGH.of_mul_left h_step_51548 hxy a b hb (by rw [hab, hG]; simp)
  have h_step_35348 : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, h_step_39941, hac]
  obtain ⟨h_step_26621, h_step_36023⟩ := aeval_lem_10 j x a hj.1 H (by rw [h_step_35348]; exact pow_ne_zero 2 hc)
  rw [h_step_39941] at h_step_26621 h_step_36023
  obtain ⟨j', h_step_4799, h_step_42691, h_step_54715⟩ := h_step_25891 k E K' 2 (aeval x (aux_decl_107 n)) w j c
    (by exact_mod_cast h2) hw hc h_step_26621 (by rw [h_step_36023, h_step_35348])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [finrank_alg_hom_eq_lem_8, (h_step_51255 k E G x y h2 hGH.of_mul_left h_step_51548 hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, h_step_4799, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := h_step_868 k K' (algebraMap E K' x) j' hfd hunif
  have hwH : AuxNs1254.finrankAlgHomDef_2 2 (aeval x H) w := by rw [h_step_39941]; exact hw
  have hgn := (h_step_50314 k E K' G H x y inferInstance h2 hGH h_step_53182 h_step_22732 hxy).2 w g hwH hg
  rw [hH, poly_eq_lem_195 n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, h_step_48548, map_sub, map_pow, map_ofNat]
  have aux_sym_5848 : w ^ 2 = aeval (algebraMap E K' x) (aux_decl_107 n) := by
    rw [hw.1, aeval_eq_of_ring_hom_lem]
  have h_step_10852 : auxDef_1945 j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [h_step_4799]; exact hj.1, by rw [h_step_4799]; exact hj.2.1, by rw [h_step_4799]; exact hj.2.2.1, hb⟩
  have h_step_29787 : auxDef_1945 j' (algebraMap E K' x) w a c := ⟨by rw [h_step_4799]; exact hj.1, h_step_42691, h_step_54715, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, aux_sym_5848,
    h_step_10852, h_step_29787, hfin, hgn ▸ hg⟩

end AuxNs3381

theorem AuxNs3381 : auxDef_4311 := by
  intro hB h_step_868 h_step_50413 h_step_25891 h_step_9471 h_step_1595 h_step_10420 h_step_50314 n hn
  obtain ⟨N, aux_sym_6804, hN⟩ := h_step_10420 n hn
  refine ⟨N, aux_sym_6804, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.fld_1591 F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast aux_sym_6804
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, aux_sym_5848, h_step_10852, h_step_29787, hfin, hgen⟩ :=
    AuxNs3381.aux_lem_31919 hB.fld_596 hB.normal h_step_868 h_step_50413 h_step_25891 h_step_50314 n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, aux_sym_5848,
    h_step_10852, h_step_29787, hfin, hgen, ?_⟩
  intro v aux_sym_6589
  have h_step_28198 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨h_step_42554, hsep⟩ := hN κ hκ
    refine ⟨fun h => h_step_42554 (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [AuxNs3381.poly_eq_lem_115]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, h_step_44687, h_step_20780, h_step_23599, h_step_35776⟩ :=
    h_step_9471 F E (X ^ 3 - 2) N x y v h_step_28198 aux_sym_6589 hxy
  obtain ⟨h_step_42554, -⟩ := hN κ h_step_20780
  have h5 : (5 : κ) ≠ 0 := fun h => h_step_42554 (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (aux_decl_107 n) := by
    rw [aux_decl_107, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', aux_sym_3336, hw', -, -, -, -, -, h_step_43275⟩ :=
    AuxNs3381.aux_lem_31919 hB.fld_596 hB.normal h_step_868 h_step_50413 h_step_25891 h_step_50314 n hn N hN h_step_20780
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) h_step_35776 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (aux_decl_107 n)
  have hf : (f : E) = aeval x (aux_decl_107 n) := AuxNs3381.aeval_eq_of_ring_hom_lem V.subtype _ _
  have h_step_7135 : ρ f = aeval (ρ ⟨x, hx⟩) (aux_decl_107 n) := AuxNs3381.aeval_eq_of_ring_hom_lem ρ _ _
  exact h_step_1595 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos h_step_23599 (hf ▸ hw)
    (h_step_7135 ▸ hw') h_step_43275

end aux_sym_5167.aux_sym_7962.AuxNs1254
