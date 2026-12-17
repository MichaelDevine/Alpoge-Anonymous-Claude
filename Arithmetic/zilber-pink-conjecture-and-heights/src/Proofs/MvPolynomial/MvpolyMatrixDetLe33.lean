import Proofs.General.AuxDefs65
import Proofs.MvPolynomial.MvpolyPolyMatrixLe31
import Proofs.Matrix.MatrixMod40

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8572 aux_le_lem_1446)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing MvPolynomial
theorem _root_.aux_sym_4729.aux_sym_5566.aux_le_lem_7278 {n l : ℕ} (H : AuxNs4060 n l) (σ : Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ aux_sym_6157 R₀ 5, 0 < c ∧ ∀ _ : AuxStruct24 l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 3) ∧ ∀ (k : Type) [Field k], AuxNs149 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : aux_sym_3583 _ k,
    AuxStruct67 H y → AuxStruct67 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := aux_lem_19178 hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := aux_le_lem_1446 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := aux_le_lem_8572 σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : aux_sym_3583 n k, ∃ t, aux_sym_96 H y t := fun k _ _ u y =>
    let ⟨γ, δ, aux_sym_5923⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.subring_mem_lem_3 δ (aux_sym_5923 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_step_18614 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_step_18614.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((aux_eq_lem_8367 _ _ _).trans (ht.aux_lem_361 h_step_18614 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := aux_eq_lem_8367 (integralClosure A K).val.toRingHom (σ.aux_lem_12791 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact aux_eq_lem_3225 j t ▸ e ▸ ht.int _ h_step_18614.toAuxStruct77 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : aux_sym_3583 n k) s, aux_sym_96 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, aux_sym_8407, aux_sym_6691⟩ := aux_sym_10618 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := localization_ring_hom_eq_lem (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (aux_sym_8407 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using aux_sym_6691 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := aux_sym_96.val δ (y := β' ∘ X) (by
      have := ht.map e h_step_18614.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have aux_sym_9222 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at aux_sym_9222
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (aux_sym_3475 (σ.aux_lem_12791 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, aux_eq_lem_8367, aux_eq_lem_8367, t1]), aux_eq_lem_8367, aux_eq_lem_8367]
    exact (hs.map lam (h2 k u).1.two).aux_lem_361 (γ.map (residue O)) aux_sym_9222
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, aux_sym_4729.aux_sym_5566.mvpoly_coeff_le_of_complex_lem σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (aux_sym_6413 φ γ.two ((aux_sym_8422 γ.two).le hg)), by
      rwa [← mulVec_mulVec, aux_eq_lem_724]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.aux_eq_lem_10311 (y := y) a
  obtain ⟨s', hs'⟩ := σ.aux_eq_lem_10311 (y := y') a'
  obtain ⟨ω, aux_sym_9003, aux_sym_6212⟩ := eq_of_finset_lem_347 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.subring_eq_lem_2 (Λ := ⊤) (by simpa using aux_sym_9003)
  obtain ⟨g', -, aux_sym_8244, -⟩ := γ.aux_lem_3476 g1
  refine ⟨g, γ.aux_mem_lem_1633 ⟨g1, w, g2, by simpa using aux_sym_9003⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [aux_sym_6328, (γ.aux_le_lem_5300 g1).1.aux_eq_lem_13733 aux_sym_8244, hs, hs', show g * aux_sym_92 H s = aux_sym_92 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, aux_sym_8244, mul_one, sub_self]
  rw [aux_sym_92, aux_sym_92, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (aux_sym_6212 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_7961
open Matrix
open AuxNs6498 (aux_decl_38)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_5443 {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : aux_sym_4729.aux_sym_5566.Sc R₀ H.L) : ∃ c ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ ψ : aux_sym_5046 N k, Lie.AuxNs120 H.L ψ → (∀ y, aux_sym_5566.AuxStruct67 H y → ψ *ᵥ y = y) → ψ ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := aux_sym_4729.aux_sym_5566.aux_le_lem_8572 hs sz (aux_sym_4729.aux_sym_5566.aux_le_lem_8616 hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.aux_decl_305
  refine aux_sym_5566.aux_lem_7219 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.aux_sym_4729.aux_sym_5566.subring_le_lem_3 {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : aux_sym_4729.aux_sym_5566.Sc R₀ H.L) :
    ∃ c ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 3, ∀ (k : Type) [Field k], aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : aux_sym_5046 N k),
      g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) → auxDef_13741 H μ g → g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 3, -, hc1⟩ := aux_sym_4729.aux_sym_5566.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 3, -, aux_sym_514⟩ := aux_sym_4729.aux_sym_5566.aux_sym_7269 N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ h_step_6258 μ g hg hgr => ?_⟩
  have aux_sym_7427 := of_subring_lem_12 (le_max_left _ _) h_step_6258
  have h_step_52206 := of_subring_lem_12 (le_max_right _ _) h_step_6258
  obtain ⟨-, aux_sym_4939, hx1⟩ := hc1 ⊤ k ⊤ aux_sym_7427
  obtain ⟨-, h_step_7652, -⟩ := hc1 (aux_sym_5566.aux_sym_1389 ⊤ μ) k ⊤ aux_sym_7427
  obtain ⟨h_step_42889, -, g', -, hgg'⟩ := aux_sym_4939 g hg
  have aux_sym_6395 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_step_31969⟩ := (aux_sym_514 ⊤ k h_step_52206 μ g h_step_42889).2 inferInstance hg (of_det_lem_13 μ g hgr aux_sym_6395)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, aux_sym_5566.x H i a * aux_sym_5566.x H i b = aux_sym_5566.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, aux_sym_6589, h_step_23203⟩ := eq_of_subring_lem_9 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_step_23203
  obtain ⟨-, -, m', hm', hmm'⟩ := h_step_7652 m hm
  have h_step_38891 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_step_8234 : auxDef_13741 H μ m' := (ne_zero_of_subring_lem ⊤ m' hm').2
  have h_step_32599 : auxDef_10213 H (-μ) (u - 1) := of_subring_lem_14 ⊤ ⊤ (-μ) u hu
  have h_step_22719 : auxDef_10213 H μ (v - 1) := of_subring_lem_14 ⊤ ⊤ μ v aux_sym_6589
  have h_step_53755 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_step_31969]; simp only [mul_assoc]
  have h_step_31703 : auxDef_10213 H μ (g * (v - 1) * m') := aux_lem_12935 (aux_lem_1234 hgr h_step_22719) h_step_8234
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_step_53755]; noncomm_ring
  have hg' : auxDef_13741 H μ (g * m') := aux_lem_9080 hgr h_step_8234
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_step_32599 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_step_31703 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_step_38891, mul_one]
  rw [this]; exact hm
theorem _root_.aux_sym_4729.aux_sym_5566.aux_lem_1106 {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : aux_sym_4729.aux_sym_5566.Sc R₀ H.L) :
    ∃ c ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ aux_sym_4729.aux_sym_5566.aux_sym_4191 R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ g : aux_sym_5046 N k,
        (g ∈ aux_sym_5566.G H ⊤ ⊤ ↔ Lie.AuxNs120 H.L g ∧ ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 3, -, hc1⟩ := aux_sym_4729.aux_sym_5566.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 7, -, aux_sym_514⟩ := aux_sym_4729.aux_sym_5566.aux_decl_416 N l H hs R₀ hR sz
  obtain ⟨aux_sym_10146, _, -, hc3⟩ := aux_sym_4729.aux_sym_5566.aux_le_lem_7278 H hs hR sz
  obtain ⟨aux_sym_10046, _ : aux_sym_10046 ≤ aux_sym_4729.aux_sym_5566.aux_sym_6157 R₀ 4, -, h_step_8279⟩ := aux_sym_4729.aux_sym_5566.aux_sym_10505 N l H hs R₀ hR sz
  obtain ⟨aux_sym_4544, _, h_step_21260⟩ := aux_sym_4729.aux_sym_5566.aux_sym_5443 H hs hR sz
  obtain ⟨𝒟, h_step_11014, h_step_24746⟩ := aux_sym_514 ⊤
  obtain ⟨𝒬, h_step_43944, aux_sym_4563⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max aux_sym_10146 aux_sym_10046)) aux_sym_4544, by have := aux_sym_4729.aux_sym_5566.aux_lem_19178 hR sz; omega, 𝒬, h_step_43944, fun k _ _ h_step_6258 g => ?_⟩
  have aux_sym_7427 : aux_sym_5566.AuxNs149 c1 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_52206 : aux_sym_5566.AuxNs149 c2 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_48555 : aux_sym_5566.AuxNs149 aux_sym_10146 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_27938 : aux_sym_5566.AuxNs149 aux_sym_10046 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have aux_sym_9483 : aux_sym_5566.AuxNs149 aux_sym_4544 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ aux_sym_7427
  obtain ⟨h_step_21179, h_step_17581⟩ := aux_sym_4563 k h_step_48555
  have h_step_10104 : ∀ h ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_step_21179 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (mvpoly_aeval_iff_lem_10 g Q).mpr (h_step_10104 g hg Q hQ)⟩
  rintro ⟨h_step_42889, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (mvpoly_aeval_iff_lem_10 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, aux_sym_2730, h_step_3248, e⟩, -⟩ := (h_step_24746 k h_step_52206 g).mp h_step_42889
  rw [hKG] at h_step_3248
  obtain ⟨-, -, h_step_25357, hkk', h_step_34427⟩ := hG aux_sym_2730 h_step_3248
  have h_step_9388 : h_step_25357 * aux_sym_2730 = 1 := mul_eq_one_comm.mp h_step_34427
  set φ := g * h_step_25357 with hφ
  have hφg : φ * aux_sym_2730 = g := by rw [hφ, mul_assoc, h_step_9388, mul_one]
  have h_step_48399 : Lie.AuxNs120 H.L φ := aux_lem_4062 h_step_42889 (hG h_step_25357 hkk').1
  have h_step_55423 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_step_30683 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_step_30683, h_step_10104 h_step_25357 hkk' Q h_step_30683]
  obtain ⟨b, -, hb⟩ := h_step_52206
  have h_step_44662 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_step_34427, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_step_39335 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_step_44662] at hij
    refine h_step_11014 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_step_4116, h_step_34408⟩ := (h_step_8279 ⊤ k h_step_27938).2.2
  have aux_sym_2202 : ∀ y, aux_sym_5566.AuxStruct67 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_step_35341, hw⟩ := h_step_17581 y (φ *ᵥ y) hy (aux_lem_13698 hs φ h_step_39335 y hy) fun P hP => (h_step_55423 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_step_34408 w h_step_35341
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, eq_of_subring_lem_4 ⊤ t ht y hy]⟩
  set P : aux_sym_5046 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, aux_sym_5566.AuxStruct67 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_step_33559 : ∀ y, aux_sym_5566.AuxStruct67 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_step_49072⟩ : ∃ w ∈ 𝒩, ∀ y, aux_sym_5566.AuxStruct67 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_step_48803⟩ := aux_sym_8036 w.1 w.2
      apply h_step_48803
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_step_33559 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := aux_sym_2202 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_step_28197 : w₀ ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) := (h_step_4116 hw₀).1
  obtain ⟨h_step_6891, -, w₀', h_step_32066, h_step_10640⟩ := hG w₀ h_step_28197
  have h_step_20679 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_step_10640
  have hψ : w₀' * φ ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) := by
    refine h_step_21260 k aux_sym_9483 (w₀' * φ) (aux_lem_4062 (hG w₀' h_step_32066).1 h_step_48399) fun y hy => ?_
    rw [← mulVec_mulVec, h_step_49072 y hy, mulVec_mulVec, h_step_20679, one_mulVec]
  have : g = w₀ * (w₀' * φ) * aux_sym_2730 := by rw [← mul_assoc, h_step_10640, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_step_28197 hψ) h_step_3248
end aux_sym_6671.aux_sym_7961
