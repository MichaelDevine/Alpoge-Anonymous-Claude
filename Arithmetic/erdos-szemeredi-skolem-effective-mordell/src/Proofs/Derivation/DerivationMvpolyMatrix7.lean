module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.Derivation.DerivationMvpolyMatrix42
public import Proofs.MvPolynomial.MvpolyPolyMatrix39
public import Proofs.Derivation.DerivationMatrixDet4
public import Proofs.MvPolynomial.MvpolyMatrixIdeal8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial TrivSqZeroExt Complex aux_sym_5167.AuxStruct51

namespace AuxNs6889

variable {g M : ℕ}

def aux_sym_5765 (p : aux_sym_1936 g) (t : optionDef_95 g → ℂ) : aux_sym_765 g →+* DualNumber ℂ where
  toFun F := inl (AuxNs6910.aux_sym_42 p F) + inr (AuxNs6910.aux_sym_42 p (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem eq_of_complex_lem_1084 (p : aux_sym_1936 g) (t : optionDef_95 g → ℂ) (F : aux_sym_765 g) :
    (aux_sym_5765 p t F).fst = AuxNs6910.aux_sym_42 p F := by
  simp [aux_sym_5765]

theorem eq_of_complex_lem_16 (p : aux_sym_1936 g) (t : optionDef_95 g → ℂ) (F : aux_sym_765 g) :
    (aux_sym_5765 p t F).snd = AuxNs6910.aux_sym_42 p (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) t F) := by
  simp [aux_sym_5765]

theorem aux_lem_10000 (p : aux_sym_1936 g) (c : aux_sym_10374 g M) (t : optionDef_95 g) :
    AuxNs6910.aux_sym_42 p (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M c)) =
      t.elim (matrixComplexDef_138 M (matrixDef_67 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * matrixComplexMultisetDef_6 {q.1.1, q.1.2} M (matrixDef_67 p.1) 0 c := by
  rw [aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599]
  cases t with
  | none =>
    rw [eq_zero_of_multiset_lem_3, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show matrixComplexMultisetDef_6 0 M (matrixDef_67 p.1) 0 c = matrixComplexDef_138 M (matrixDef_67 p.1) c
    rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196]
  | some q =>
    rw [complex_of_multiset_lem, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * matrixComplexMultisetDef_6 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_67 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * matrixComplexMultisetDef_6 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixDef_67 p.1) 0 c
    ring

end AuxNs6889

open AuxNs6889 in
public theorem aux_lem_19055 : AuxNs6889 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, h_step_35869⟩
  obtain ⟨p₀, h_step_8981, h_step_41882⟩ := eq_of_matrix_complex_lem_290 hτ κ
  have hθ : ∀ c, AuxNs6910.aux_sym_42 p₀ (aux_sym_3115 M c) = κ * matrixComplexDef_138 M τ c := fun c => by
    rw [← h_step_8981, ← h_step_41882]
    exact aux_eq_lem_710 M c p₀
  obtain ⟨h_step_47980, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, h_step_50513⟩ := T.aux_sym_2615 τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.fld_2583 α₀
  have h_step_36527 : aeval (T.cone.aux_decl_682 T.aux_sym_7857 T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.fld_132 k
  have aux_sym_6778 : ∀ σ, ((prodDef_72 M σ).1 : aux_sym_765 g) = ∏ s, aux_sym_3115 M (σ s) := fun σ => by
    simp [prodDef_72]
  obtain ⟨aux_sym_3755, h_step_44635⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.aux_sym_7857.symm (σ s))) := ⟨_, rfl⟩
  have h_step_14535 : T.ρ aux_sym_3755 = T.ρ (T.ch k) := by
    rw [hn, h_step_44635, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, aux_sym_6778, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.alg_hom_fld_23, Equiv.apply_symm_apply]
  have h_step_38230 : T.ch k - aux_sym_3755 ∈ T.cone.I := by
    rw [← T.ring_hom_fld_2, RingHom.mem_ker, map_sub, h_step_14535, sub_self]
  have h_step_13890 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.aux_sym_7857.symm (σ s))) := by
    intro y hy
    have h := hy _ h_step_38230
    rw [map_sub, sub_eq_zero] at h
    rw [h, h_step_44635]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, matrixComplexDef_138 M τ (σ s)) ≠ 0 := by
    rw [h_step_13890 _ h_step_47980] at h_step_36527
    simpa [Cone.aux_decl_682, Cone.matrixComplexDef_16] using h_step_36527
  obtain ⟨h, h_step_41166⟩ : ∃ h : aux_sym_765 g, h = ∑ σ, (n σ : aux_sym_765 g) * ∏ s, aux_sym_3115 M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (aux_sym_765 g) (aux_sym_10545 g) h = T.ρ (T.ch k) := by
    rw [hn, h_step_41166, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, aux_sym_6778]
  have h_step_41484 : AuxNs6910.aux_sym_42 p₀ h =
      κ ^ Fintype.card (aux_sym_10374 g 2) * ∑ σ, (n σ : ℂ) * ∏ s, matrixComplexDef_138 M τ (σ s) := by
    rw [h_step_41166, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have h_step_22073 : AuxNs6910.aux_sym_42 p₀ h ≠ 0 := by
    rw [h_step_41484]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : aux_sym_765 g), T.ρ G * algebraMap (aux_sym_765 g) (aux_sym_10545 g) h ^ m =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.aux_sym_9397 G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, h_step_53276⟩ := mvpoly_ring_hom_eq_lem_16 T.ρ h hρ (AuxNs6910.aux_sym_42 p₀).toRingHom
    (isUnit_iff_ne_zero.2 h_step_22073)
  have h_step_24817 : ∀ G F, T.ρ G = algebraMap (aux_sym_765 g) (aux_sym_10545 g) F → Φ₀ G = AuxNs6910.aux_sym_42 p₀ F := by
    intro G F hG
    simpa using h_step_53276 G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have h_step_51427 : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [h_step_51427])
    exact RingHom.congr_fun h1 G
  have h_step_22640 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.ring_hom_fld_2]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, h_step_24817 G 0 (by rw [h_step_22640 G hG, map_zero]), map_zero]
  have h_step_15263 : ∀ a, x (Sum.inl a) = κ * matrixComplexDef_138 M τ (T.aux_sym_7857 a) := fun a => by
    rw [h_step_51427, h_step_24817 _ _ (T.alg_hom_fld_23 a), hθ]
  have h_step_29343 : aeval x T.root = auxDef_11426 M := by
    rw [hx, h_step_24817 _ (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M))
      (by rw [T.alg_hom_complex_fld_2, IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ auxDef_4242 g * auxDef_8630 M τ (T.aux_sym_3847 f) := by
    intro f
    rw [hx, h_step_24817 _ ((T.c : aux_sym_765 g) * auxDef_10476 M (T.aux_sym_3847 f)) (by rw [T.alg_hom_fld_18, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show AuxNs6910.aux_sym_42 p₀ (auxDef_10476 M (T.aux_sym_3847 f)) =
        p₀.1 none ^ auxDef_4242 g * auxDef_8630 M (matrixDef_67 p₀.1) (T.aux_sym_3847 f) from
      aux_eq_lem_10688 M (T.aux_sym_3847 f) p₀, h_step_8981, h_step_41882]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDetComplexDef_47 M τ E := by
    intro E
    rw [hx, h_step_24817 _ ((T.c : aux_sym_765 g) * matrixDetDef_33 M E) (by rw [T.alg_hom_fld_6, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show AuxNs6910.aux_sym_42 p₀ (matrixDetDef_33 M E) =
        p₀.1 none ^ (g + 2) * matrixDetComplexDef_47 M (matrixDef_67 p₀.1) E from aux_eq_lem_9482 M E p₀,
      h_step_8981, h_step_41882]
    ring
  have hJ₀ : auxDef_8630 M τ (T.aux_sym_3847 f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [h_step_50513 f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.aux_sym_5219.ne'
  have h_step_44149 : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have h_step_19176 : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) h_step_35869
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, h_step_24817 _ h hh.symm]
    exact h_step_22073
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.fld_1744.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.aux_sym_3634 k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN h_step_19176) h_step_44149) (by simpa only [map_mul] using h1)
  have h_step_35907 : ∀ t : optionDef_95 g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, aux_sym_3661.AuxNs410 T.cone x V ∧
      ∀ a, V (Sum.inl a) = AuxNs6910.aux_sym_42 p₀
        (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (T.aux_sym_7857 a))) := by
    intro t
    have hu : IsUnit (aux_sym_5765 p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, eq_of_complex_lem_1084]
      exact isUnit_iff_ne_zero.2 h_step_22073
    obtain ⟨Φ, hΦ⟩ := mvpoly_ring_hom_eq_lem_16 T.ρ h hρ (aux_sym_5765 p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := h_step_53276 G m F hF
      rw [fst_mul, fst_pow, eq_of_complex_lem_1084, eq_of_complex_lem_1084] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m h_step_22073) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have h_step_4861 : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← mvpoly_aeval_lem_47]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [h_step_51427, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [h_step_22640 G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, h_step_4861] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.alg_hom_fld_23 a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, eq_of_complex_lem_16]
  choose V h_step_28709 h_step_34871 using h_step_35907
  let φ : Option (auxDef_8359 g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f₀ s))
  let A : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = AuxNs6910.aux_sym_42 p₀ (AuxNs6910.aux_sym_343 fun s => aux_sym_3115 M (T.aux_sym_3847 f₀ s)) := by
      rw [AuxNs6910.aux_sym_343, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, h_step_34871]
    have h2 := aux_eq_lem_10688 M (T.aux_sym_3847 f₀) p₀
    change AuxNs6910.aux_sym_42 p₀ (auxDef_10476 M (T.aux_sym_3847 f₀)) = _ at h2
    rw [h_step_8981, h_step_41882, auxDef_10476, cardDef_99, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have h_step_39144 : T.cone.W f₀ ∉ T.cone.I := fun hmem => h_step_44149 (hxI _ hmem)
  let aux_sym_2504 := T.aux_sym_9004 T.N₀ dvd_rfl k f₀ h_step_39144
  refine ⟨x, hxI, h_step_15263, h_step_29343, hxW, hxD, hΔ, fun v aux_sym_6589 => ?_⟩
  let y : Option (auxDef_8359 g) → ℂ := fun s => v (φ s)
  let cf : Option (auxDef_8359 g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : aux_sym_3661.AuxNs410 T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, aux_sym_6589 G hG]
    simp [h_step_28709 _ G hG]
  have h_step_30459 : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have h_step_37626 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun h_step_30459 s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := eq_zero_of_mvpoly_alg_hom_lem_5 x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN h_step_44149 φ aux_sym_2504 h_step_37626
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • matrixComplexDef_129 q,
    sum_of_complex_lem_32 _, fun a => ?_⟩
  have hsum := sum_eq_of_complex_lem_46 (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => matrixComplexMultisetDef_6 {j, k} M τ 0 (T.aux_sym_7857 a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, h_step_15263]
  simp only [h_step_34871, aux_lem_10000, Option.elim_none, Option.elim_some, h_step_8981, h_step_41882]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656
