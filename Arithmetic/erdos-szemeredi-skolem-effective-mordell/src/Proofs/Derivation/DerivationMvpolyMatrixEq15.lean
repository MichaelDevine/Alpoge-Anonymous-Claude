module
public import Proofs.Derivation.DerivationMvpolyMatrix6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix TrivSqZeroExt

section Laws
variable {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {S S' : Type} [CommRing S] [CommRing S']

theorem aeval_eq_of_mvpoly_lem_4 {σ : Type} (h : S →+* S') (x : σ → S) (P : MvPolynomial σ ℤ) :
    aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem eq_of_ring_hom_lem_206 (h : S →+* S') (x v : 𝒞.θ ⊕ 𝒞.η → S) (a e e') :
    𝓗.aux_sym_71 (h ∘ x) a (h ∘ v) e e' = h (𝓗.aux_sym_71 x a v e e') := by
  simp [aux_sym_3661.aux_sym_71, aeval_eq_of_mvpoly_lem_4, map_sum]

theorem eq_of_ring_hom_lem_247 (h : S →+* S') (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ e j) :
    𝓗.aux_sym_167 (h ∘ x) E₀ e j = h (𝓗.aux_sym_167 x E₀ e j) := aeval_eq_of_mvpoly_lem_4 h x _

theorem sum_eq_lem_419 {ι : Type} (s : Finset ι) (x : 𝒞.θ ⊕ 𝒞.η → S) (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (a e e') : 𝓗.aux_sym_71 x a (fun l => ∑ i ∈ s, c i * w i l) e e' = ∑ i ∈ s, c i * 𝓗.aux_sym_71 x a (w i) e e' := by
  simp only [aux_sym_3661.aux_sym_71, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_eq_lem_5355 (x v : 𝒞.θ ⊕ 𝒞.η → S) (r : S) (a e e') :
    𝓗.aux_sym_71 x a (fun l => r * v l) e e' = r * 𝓗.aux_sym_71 x a v e e' := by
  simp only [aux_sym_3661.aux_sym_71, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem of_ring_hom_lem_95 (h : S →+* S') {x v : 𝒞.θ ⊕ 𝒞.η → S} (H : 𝓗.aevalSumDef_2 x v) :
    𝓗.aevalSumDef_2 (h ∘ x) (h ∘ v) := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨by rw [eq_of_ring_hom_lem_206, eq_of_ring_hom_lem_206, h₁], fun b => ?_, fun E₀ => ?_⟩
  · simp only [eq_of_ring_hom_lem_206, Function.comp_apply]
    simpa only [map_mul, map_pow] using congrArg h (h₂ b)
  · simp only [eq_of_ring_hom_lem_206, eq_of_ring_hom_lem_247, aeval_eq_of_mvpoly_lem_4]
    simpa only [map_mul, map_sum] using congrArg h (h₃ E₀)

theorem of_ring_hom_lem_188 (h : S →+* S') (hh : Function.Injective h) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (H : 𝓗.aevalSumDef_2 (h ∘ x) (h ∘ v)) : 𝓗.aevalSumDef_2 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  refine ⟨hh (by rwa [eq_of_ring_hom_lem_206, eq_of_ring_hom_lem_206] at h₁), fun b => hh ?_, fun E₀ => hh ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    simpa only [eq_of_ring_hom_lem_206, Function.comp_apply] using h₂ b
  · rw [map_mul, map_sum]
    simp only [map_mul]
    simpa only [eq_of_ring_hom_lem_206, eq_of_ring_hom_lem_247, aeval_eq_of_mvpoly_lem_4] using h₃ E₀

theorem sum_mem_of_finset_lem_7 {ι : Type} (s : Finset ι) {x : 𝒞.θ ⊕ 𝒞.η → S} (c : ι → S) (w : ι → 𝒞.θ ⊕ 𝒞.η → S)
    (H : ∀ i ∈ s, 𝓗.aevalSumDef_2 x (w i)) : 𝓗.aevalSumDef_2 x fun l => ∑ i ∈ s, c i * w i l := by
  intro a e e'
  simp only [sum_eq_lem_419]
  refine ⟨Finset.sum_congr rfl fun i hi => by rw [(H i hi a e e').1], fun b => ?_, fun E₀ => ?_⟩
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by linear_combination c i * (H i hi a e e').2.1 b
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (H i hi a e e').2.2 E₀
    calc aeval x (𝓗.D E₀) * (c i * 𝓗.aux_sym_71 x a (w i) e e')
        = c i * (aeval x (𝓗.D E₀) * 𝓗.aux_sym_71 x a (w i) e e') := by ring
      _ = ∑ j, c i * (𝓗.aux_sym_167 x E₀ e j * 𝓗.aux_sym_71 x a (w i) (E₀ j) e') := by rw [h, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by ring

theorem aux_lem_25440 {F : Type} [Field F] {x v : 𝒞.θ ⊕ 𝒞.η → F} {r : F} (hr : r ≠ 0)
    (H : 𝓗.aevalSumDef_2 x fun l => r * v l) : 𝓗.aevalSumDef_2 x v := by
  intro a e e'
  obtain ⟨h₁, h₂, h₃⟩ := H a e e'
  simp only [aux_eq_lem_5355] at h₁ h₂ h₃
  refine ⟨mul_left_cancel₀ hr h₁, fun b => mul_left_cancel₀ hr ?_, fun E₀ => mul_left_cancel₀ hr ?_⟩
  · linear_combination h₂ b
  · rw [Finset.mul_sum]
    have hs : ∑ j, r * (𝓗.aux_sym_167 x E₀ e j * 𝓗.aux_sym_71 x a v (E₀ j) e') =
        ∑ j, 𝓗.aux_sym_167 x E₀ e j * (r * 𝓗.aux_sym_71 x a v (E₀ j) e') :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    linear_combination h₃ E₀

end Laws

section Dual
variable {σ S B L : Type} [CommRing S] [CommRing B] [CommRing L]

def mvpolyRingHomAlgHomDef_11 (x v : σ → S) : MvPolynomial σ ℤ →+* TrivSqZeroExt S S :=
  (aeval fun l => inl (x l) + inr (v l) : MvPolynomial σ ℤ →ₐ[ℤ] TrivSqZeroExt S S).toRingHom

theorem aeval_eq_of_mvpoly_lem_101 (x v : σ → S) (P : MvPolynomial σ ℤ) : (mvpolyRingHomAlgHomDef_11 x v P).fst = aeval x P := by
  have h : (fstHom ℤ S S).comp (aeval fun l => inl (x l) + inr (v l)) = aeval x :=
    MvPolynomial.algHom_ext fun l => by simp
  exact DFunLike.congr_fun h P

theorem mvpoly_aeval_eq_lem_99 [Fintype σ] [DecidableEq σ] (x v : σ → S) (P : MvPolynomial σ ℤ) :
    (mvpolyRingHomAlgHomDef_11 x v P).snd = ∑ l, v l * aeval x (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [mvpolyRingHomAlgHomDef_11]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    have h₁ : (mvpolyRingHomAlgHomDef_11 x v (X l)).fst = x l := by simp [mvpolyRingHomAlgHomDef_11]
    have h₂ : (mvpolyRingHomAlgHomDef_11 x v (X l)).snd = v l := by simp [mvpolyRingHomAlgHomDef_11]
    rw [map_mul, snd_mul, hp, h₁, h₂, aeval_eq_of_mvpoly_lem_101]
    have hs : ∀ m, v m * aeval x (pderiv m (p * X l)) =
        v m * aeval x (pderiv m p) * x l + if m = l then v l * aeval x p else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : m = l
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      smul_eq_mul, op_smul_eq_mul]
    ring

def aux_decl_1000 {R : Type} [CommRing R] [Algebra R L] (h : B →+* L) (d : Derivation R L L) :
    B →+* TrivSqZeroExt L L where
  toFun b := inl (h b) + inr (d (h b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul, op_smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

theorem sum_eq_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] [inst : Algebra ℤ B] {f : ι → B} {W : B}
    (aux_sym_2504 : AuxNs60.AuxNs1260 ℤ f W) (ψ : B →+* TrivSqZeroExt L L) (b : B) :
    (ψ W).fst * (ψ b).snd = ∑ i, (ψ (aux_sym_2504.part i b)).fst * (ψ (f i)).snd := by
  obtain rfl : inst = Ring.toIntAlgebra B := Subsingleton.elim _ _
  letI : Algebra B L := ((fstHom ℤ L L).toRingHom.comp ψ).toAlgebra
  let δ : B →+ L := { toFun := fun b => (ψ b).snd, map_zero' := by simp, map_add' := fun a b => by simp }
  let D : Derivation ℤ B L := Derivation.mk' δ.toIntLinearMap fun a b => by
    simp [δ, snd_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, op_smul_eq_mul]
    ring
  have key := congrArg D.liftKaehlerDifferential (aux_sym_2504.expand b)
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra] at key
  simpa [D, δ] using key

end Dual

theorem aux_lem_26231 : AuxNs5808 := by
  intro g M s T R U _ _ _ hU hgen F _ _ x hx v aux_sym_6589
  obtain ⟨α, hα⟩ := hx.2
  obtain ⟨n, b, hn, hΔ⟩ := (hU α).2
  have h_step_13860 : aeval x (T.cone.Δ α) ≠ 0 := by
    rw [hΔ, map_nsmul, nsmul_eq_mul]
    refine mul_ne_zero ?_ hα.ne_zero
    exact_mod_cast (Nat.pos_of_dvd_of_pos hn (pow_pos (Nat.factorial_pos s) b)).ne'
  obtain ⟨k, f, E, h_step_40416, -, q, hq⟩ := T.fld_2583 α
  have h_step_55191 : aeval x (T.ch k) ≠ 0 := fun h => h_step_13860 (by rw [hq]; simp [h])
  have hWx : aeval x (T.cone.W f) ≠ 0 := fun h => h_step_13860 (by rw [hq]; simp [h])
  set u : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ := C (T.N₀ : ℤ) * T.ch k with hu
  have h_step_54074 : aeval x u ≠ 0 := by
    have hC : aeval x (C (T.N₀ : ℤ) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) = (T.N₀ : F) := by simp
    rw [hu, map_mul, hC]
    exact mul_ne_zero (by exact_mod_cast T.fld_1744.ne') h_step_55191
  let ι := algebraMap T.cone.auxDef_10237 (T.cone.auxDef_11 u)
  let aux_sym_2504 : AuxNs60.AuxNs1260 ℤ (fun s => ι (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f s))))))
      (ι (T.cone.aux_sym_4193 (T.cone.W f))) := T.aux_sym_9004 T.N₀ dvd_rfl k f h_step_40416
  have hI : ∀ G ∈ T.cone.I, mvpolyRingHomAlgHomDef_11 x v G = 0 := fun G hG => by
    ext
    · rw [aeval_eq_of_mvpoly_lem_101, hx.1 G hG]
      rfl
    · rw [mvpoly_aeval_eq_lem_99]
      exact aux_sym_6589 G hG
  let h_step_36782 : T.cone.auxDef_10237 →+* TrivSqZeroExt F F := Ideal.Quotient.lift T.cone.I (mvpolyRingHomAlgHomDef_11 x v) hI
  have h_step_23711 : IsUnit (h_step_36782 (T.cone.aux_sym_4193 u)) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    simpa [h_step_36782, aeval_eq_of_mvpoly_lem_101] using h_step_54074
  let ψ : T.cone.auxDef_11 u →+* TrivSqZeroExt F F := IsLocalization.Away.lift (T.cone.aux_sym_4193 u) h_step_23711
  have hψ : ∀ P, ψ (ι (T.cone.aux_sym_4193 P)) = mvpolyRingHomAlgHomDef_11 x v P := fun P => by
    simp [ψ, h_step_36782, ι, IsLocalization.Away.lift_eq]
  let φ : T.cone.auxDef_11 u →+* F := (fstHom ℤ F F).toRingHom.comp ψ
  have hφ : ∀ P, φ (ι (T.cone.aux_sym_4193 P)) = aeval x P := fun P => by
    simp [φ, hψ, aeval_eq_of_mvpoly_lem_101]
  have h_step_46568 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.ring_hom_fld_2]
    exact hG
  let ρ₀ : T.cone.auxDef_10237 →+* aux_sym_10545 g := Ideal.Quotient.lift T.cone.I T.ρ h_step_46568
  have h_step_8417 : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← T.ring_hom_fld_2]
    exact ha
  have h_step_45238 : IsUnit (ρ₀ (T.cone.aux_sym_4193 u)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hmem : u ∈ T.cone.I := (Ideal.Quotient.eq_zero_iff_mem).mp (h_step_8417 (h.trans (map_zero ρ₀).symm))
    have hch : T.ρ (T.ch k) ≠ 0 := fun h' => T.fld_2481 k (by rw [← T.ring_hom_fld_2]; exact h')
    have hN : (T.N₀ : aux_sym_10545 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (aux_sym_10545 g))]
      exact (map_ne_zero _).mpr (by exact_mod_cast T.fld_1744.ne')
    have h_step_17605 := h_step_46568 u hmem
    rw [hu, map_mul, show T.ρ (C (T.N₀ : ℤ)) = (T.N₀ : aux_sym_10545 g) by simp] at h_step_17605
    exact mul_ne_zero hN hch h_step_17605
  let ρ₁ : T.cone.auxDef_11 u →+* aux_sym_10545 g := IsLocalization.Away.lift (T.cone.aux_sym_4193 u) h_step_45238
  have h_step_44265 : ∀ P, ρ₁ (ι (T.cone.aux_sym_4193 P)) = T.ρ P := fun P => by
    simp [ρ₁, ρ₀, ι, IsLocalization.Away.lift_eq]
  have h_step_47509 : ∀ a, ρ₁ (ι a) = ρ₀ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hinj : Function.Injective ρ₁ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := T.cone.auxDef_11 u) (Submonoid.powers (T.cone.aux_sym_4193 u)) y
    dsimp only at hy ⊢
    have h := congrArg ρ₁ (IsLocalization.mk'_spec (T.cone.auxDef_11 u) a s)
    rw [map_mul, hy, zero_mul, h_step_47509, eq_comm, ← map_zero ρ₀] at h
    rw [h_step_8417 h, IsLocalization.mk'_zero]
  let h_step_35037 : optionDef_95 g → T.cone.θ ⊕ T.cone.η := fun i => .inl (T.aux_sym_7857.symm (T.aux_sym_3847 f i))
  let wt : optionDef_95 g → T.cone.θ ⊕ T.cone.η → aux_sym_10545 g := fun i l => ρ₁ (aux_sym_2504.part i (ι (T.cone.aux_sym_4193 (X l))))
  let aux_sym_10534 : optionDef_95 g → T.cone.θ ⊕ T.cone.η → aux_sym_10545 g := fun t l => derivationComplexDef_8 g t (T.ρ (X l))
  let aux_sym_5531 : Matrix (optionDef_95 g) (optionDef_95 g) (aux_sym_10545 g) := Matrix.of fun i t => aux_sym_10534 t (h_step_35037 i)
  have hgexp : ∀ t l, T.ρ (T.cone.W f) * aux_sym_10534 t l = ∑ i, wt i l * aux_sym_5531 i t := by
    intro t l
    have h := sum_eq_lem_2 aux_sym_2504 (aux_decl_1000 ρ₁ (derivationComplexDef_8 g t)) (ι (T.cone.aux_sym_4193 (X l)))
    simp only [aux_decl_1000, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, snd_add, fst_inl, fst_inr,
      snd_inl, snd_inr, add_zero, zero_add, h_step_44265] at h
    exact h
  have aux_sym_5952 : aux_sym_5531.det ≠ 0 := by
    intro h0
    have h_step_4656 : aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_343 (fun s => aux_sym_3115 M (T.aux_sym_3847 f s)) = 0 := by
      apply IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
      rw [map_zero, ← h0, aux_sym_5167.AuxStruct51.AuxNs6910.aux_sym_343, RingHom.map_det]
      congr 1
      ext i t
      simp [aux_sym_5531, aux_sym_10534, h_step_35037, derivationComplexDef_8, T.alg_hom_fld_23, aux_sym_5167.AuxStruct51.Derivation.derivation_alg_hom_eq_lem_6]
    apply h_step_40416
    rw [← T.ring_hom_fld_2, RingHom.mem_ker, T.alg_hom_fld_18, auxDef_10476, cardDef_99, h_step_4656]
    simp
  have hwt : ∀ i, wt i = fun l => ∑ t, (T.ρ (T.cone.W f) * aux_sym_5531⁻¹ t i) * aux_sym_10534 t l := by
    intro i
    funext l
    have hinv : aux_sym_5531 * aux_sym_5531⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr aux_sym_5952)
    calc wt i l = ∑ j, wt j l * (aux_sym_5531 * aux_sym_5531⁻¹) j i := by simp [hinv, Matrix.one_apply]
      _ = ∑ t, (∑ j, wt j l * aux_sym_5531 j t) * aux_sym_5531⁻¹ t i := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [← hgexp t l]; ring
  have hB : ∀ i, (mvpolyOptionAevalDef_4 T R U).aevalSumDef_2 (fun l => ι (T.cone.aux_sym_4193 (X l)))
      fun l => aux_sym_2504.part i (ι (T.cone.aux_sym_4193 (X l))) := by
    intro i
    refine of_ring_hom_lem_188 _ ρ₁ hinj ?_
    have e₁ : (ρ₁ ∘ fun l => ι (T.cone.aux_sym_4193 (X l))) = fun l => T.ρ (X l) := funext fun l => h_step_44265 _
    have e₂ : (ρ₁ ∘ fun l => aux_sym_2504.part i (ι (T.cone.aux_sym_4193 (X l)))) = wt i := rfl
    rw [e₁, e₂, hwt i]
    exact sum_mem_of_finset_lem_7 _ _ _ _ fun t _ => hgen t
  have hx' : (φ ∘ fun l => ι (T.cone.aux_sym_4193 (X l))) = x := funext fun l => by simp [hφ]
  have aux_sym_4200 : (fun l => aeval x (T.cone.W f) * v l) =
      fun l => ∑ i, v (h_step_35037 i) * φ (aux_sym_2504.part i (ι (T.cone.aux_sym_4193 (X l)))) := by
    funext l
    have h := sum_eq_lem_2 aux_sym_2504 ψ (ι (T.cone.aux_sym_4193 (X l)))
    have h₂ : ∀ l, (mvpolyRingHomAlgHomDef_11 x v (X l)).snd = v l := fun l => by simp [mvpolyRingHomAlgHomDef_11]
    simp only [hψ, aeval_eq_of_mvpoly_lem_101, h₂] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine aux_lem_25440 _ hWx ?_
  rw [aux_sym_4200]
  refine sum_mem_of_finset_lem_7 _ _ _ _ fun i _ => ?_
  have := of_ring_hom_lem_95 _ φ (hB i)
  rwa [hx'] at this

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
