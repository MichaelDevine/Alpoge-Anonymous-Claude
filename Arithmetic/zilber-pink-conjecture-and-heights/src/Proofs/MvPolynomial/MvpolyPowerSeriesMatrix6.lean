import Proofs.Matrix.MatrixDetLe2
import Proofs.General.AuxLemmas1499

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_6671.aux_sym_5566.MatrixDetNs54
theorem _root_.aux_sym_4729.aux_sym_5566.aux_decl_305 : aux_sym_10849 (aux_sym_6157 · 4) auxDef_9754 rfl := by
  intro n l H σ R₀ hR sz
  have hT := aux_lem_19178 hR sz
  obtain ⟨c₀, _, hc₀⟩ := aux_le_lem_7984 σ sz hT.1
  choose op aux_sym_9255 h_step_53081 using σ.aux_sym_2786
  have h_step_42868 : ∀ i, aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) ≠ 0 := fun i h => h_step_53081 i (by
    have : aux_sym_6671.aux_sym_9261 H.L ℝ i (op i) = ((aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [aux_sym_6671.aux_sym_9261]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ aux_sym_6157 R₀ 3, ∀ i : Fin n, (aux_sym_6671.aux_sym_9261 H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.aux_sym_9261 _ _).aux_sym_8248 hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : AuxNs1249 H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (aux_sym_6671.aux_sym_9261 H.L O i (op i)) := fun i _ => by
    have : aux_sym_6671.aux_sym_9261 H.L O i (op i) = ((aux_sym_6671.aux_sym_9261 H.L ℤ i (op i) : ℤ) : O) := by simp [aux_sym_6671.aux_sym_9261]
    rw [this]
    exact aux_sym_9398 hu (h_step_42868 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => subring_eq_lem_10 γ aux_sym_9255 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact subring_mem_of_ideal_lem I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing PowerSeries
theorem _root_.aux_sym_4729.aux_sym_5566.aux_le_lem_1446 {n l : ℕ} {H : AuxNs4060 n l} (σ : Std H) {R₀ : ℕ} (hR : aux_sym_4729.aux_sym_6058 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ aux_sym_6157 R₀ 3 + aux_sym_6157 R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    aux_sym_8465 H k ∧ AuxNs1249 H k ∧ ∀ Λ, powerSeriesIdealSubringDef H k Λ :=
  let ⟨c, p, a, b⟩ := aux_le_lem_8572 σ sz (aux_sym_4729.aux_sym_5566.aux_le_lem_8616 hR); let ⟨d, q, _, e⟩ := aux_sym_4729.aux_sym_5566.aux_decl_305 n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (aux_sym_10.subring_lem (aux_sym_10.aux_lem_14268 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open aux_sym_4729.aux_sym_5566 (aux_le_lem_1446)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_9323 : aux_sym_10849 (aux_sym_6157 · 5) aux_sym_8373 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c, _, c0, hc⟩ := aux_le_lem_1446 σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, aux_sym_5923⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.aux_sym_1344 δ (aux_sym_5923 Λ), fun y h => aux_sym_8422 γ.two ▸ γ.aux_sym_756 δ (aux_sym_5923 Λ) h,
    fun t a t' b h c e => (γ.aux_eq_lem_2974 δ a b c e).imp fun s f => ⟨γ.aux_mem_lem_1633 f.1, f.2⟩⟩
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open aux_sym_4729.aux_sym_5566 (aux_le_lem_1446)
open IsLocalRing MvPolynomial
theorem _root_.aux_sym_4729.aux_sym_5566.aux_decl_130 : aux_sym_10849 (aux_sym_6157 · 5) auxDef_10987 rfl := fun n l H σ R₀ hR sz => by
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
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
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
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open aux_sym_4729.aux_sym_5566 (aux_le_lem_1446)
open IsLocalRing
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_939 : aux_sym_10849 (aux_sym_6157 · 5) auxDef_3080 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c1, _, c0, h1⟩ := aux_le_lem_1446 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := aux_le_lem_8572 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok aux_sym_538 pr aux_sym_7014 t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', aux_sym_5923⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have aux_sym_9222 : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ aux_sym_538.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← aux_eq_lem_14612] at hn
  obtain ⟨h, a1, _, a2, u, a3, aux_sym_6438, aux_sym_6135⟩ := γ'.aux_sym_1344 δ' (aux_sym_5923 Λ) (aux_sym_6413 _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 a2
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := γ'.aux_eq_lem_4591 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, aux_sym_225 (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [aux_sym_225, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow aux_sym_6135, ← (γ'.aux_lem_22736 a1).1.mul_left_inj, ← (SemiconjBy.pow_right aux_sym_6438 e).eq, ← q, ← eq_of_ring_hom_lem_119 aux_sym_9222, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (aux_eq_zero_lem_1022 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.aux_sym_2245.1 a3).2 fun j ih => by
    have := aux_sym_5843 (aux_lem_5778 (aux_sym_10.aux_mem_lem_19 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.aux_sym_2245.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, aux_sym_6691, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [aux_sym_10.aux_sym_2003, diagonal_pow, f, aux_sym_10.aux_eq_lem_6988] using congrFun₂ aux_sym_8407 b b)
  replace a1 := aux_lem_1765 _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have aux_sym_619 : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← aux_sym_9222, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, aux_sym_7014]; simp)))))
  obtain ⟨d, d1, d2, d3, aux_sym_5663⟩ : ∃ d, d = H.aux_sym_9569 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _), by rw [aux_sym_10593, aux_sym_619], by rw [aux_lem_31648, aux_sym_7014, aux_lem_29525]⟩
  obtain ⟨d', aux_sym_6133, aux_sym_7310, -⟩ := γ.aux_lem_3476 d2
  obtain ⟨k, aux_sym_5336, -, aux_sym_5555⟩ := γ.aux_sym_8473 δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.aux_le_lem_5300 d2).1 aux_sym_7310
    (fun _ a => aux_sym_3569 (γ.aux_le_lem_5300 d2).2 a (aux_sym_10.aux_mem_lem_19 Λ)) (mul_mem hg aux_sym_6133) (fun A _ _ J ρ sj r1 _ aux_sym_1252 aux_sym_8663 y aux_sym_2778 p p' p1 p2 => by
      have h_step_33093 := γ.map (algebraMap O A)
      have s2 := aux_sym_6413 (algebraMap O A) γ.two d2
      have aux_sym_7098 := congrArg (algebraMap O A).mapMatrix d3
      have aux_sym_9858 := congrArg (algebraMap O A).mapMatrix aux_sym_5663
      have aux_sym_4813 := eq_of_ring_hom_lem_38 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← eq_of_ring_hom_lem_119 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at aux_sym_4813
      rw [aux_decl_370, ← r1, ← aux_decl_370] at aux_sym_7098
      rw [map_pow, map_one] at aux_sym_9858
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → aux_sym_3583 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ submoduleDef_129 H Λ J ∧ aux_sym_225 ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [aux_sym_225, S, aux_eq_zero_lem_1359]⟩ fun m ih =>
          have a := mem_of_ring_hom_lem_30 ρ aux_sym_8663 (fun _ a => aux_sym_3569 (h_step_33093.aux_le_lem_5300 s2).2 a (aux_sym_10.aux_mem_lem_19 Λ)) ih.1
          ⟨add_mem aux_sym_2778 a, by
            rw [aux_sym_225, ih.2, map_mul, map_pow, aux_sym_7098, map_add, map_one, aux_eq_lem_10227, mul_assoc, ← mul_assoc D, mul_add, (h_step_33093.aux_le_lem_5300 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, aux_lem_8164 aux_sym_1252 aux_sym_2778 a, mul_assoc, pow_succ']⟩
      have aux_sym_7370 : S e = 0 := h_step_33093.inj (add_eq_left.1 (((S1 e).2.trans (by rw [aux_sym_9858, mul_one])).symm.trans (aux_sym_4813.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ aux_sym_538.map (algebraMap O A)).exists_left_inv
      have aux_sym_9301 := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [aux_sym_7370, show S 0 = 0 from rfl, add_zero, add_zero] at aux_sym_9301
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, aux_sym_9301]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (aux_iff_lem_1830.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, aux_sym_6438, mul_one, aux_decl_370, ← aux_sym_9222, d1, aux_sym_10593, aux_sym_10.aux_eq_lem_8453]
        exact congrArg (aux_sym_10.aux_sym_2003 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, aux_sym_5336, _, d1 ▸ aux_sym_5555⟩
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing MvPolynomial aux_sym_6671.E.MvpolyPolyNs84
theorem _root_.aux_sym_4729.aux_sym_5566.aux_lem_338 : aux_sym_10849 (aux_sym_6157 · 4) auxDef_4223 rfl := fun n l H σ R₀ hR sz => by
  have hT := aux_lem_19178 hR sz
  obtain ⟨c1, _, c0, h1⟩ := aux_le_lem_8572 σ sz hT.1
  obtain ⟨c2, _, h2⟩ := aux_le_lem_9093 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut aux_sym_3452 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have aux_sym_4428 : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ aux_sym_7328 H A Λ ∧ φ.mapMatrix θ ∈ aux_sym_7328 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨aux_iff_lem_2092.2 fun a b p q => (congrArg φ (by_contra fun z => p ((aux_sym_3452 a b z).2 q))).trans (map_zero φ),
      aux_iff_lem_2092.2 fun a b p q => (congrArg φ (by_contra fun z => q ((aux_sym_3452 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : aux_sym_5046 n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.aux_decl_50 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := aux_lem_17006 γ'.aux_lem_3476 (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.aux_decl_184 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := aux_lem_1765 (residue O) γ.two residue_surjective b
      exact γ'.aux_mem_lem_2243 (δ.map (residue O)) μ (of_ring_hom_lem_175 (residue O) aut.2) e1 (aux_sym_4428 (residue O)).1 (aux_sym_4428 (residue O)).2
        (by rw [fr]; exact aux_sym_6413 _ γ.two (aux_sym_6413 τ γ.two c))) (aux_sym_6413 (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := aux_lem_1765 (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.aux_sym_8473 δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (aux_sym_4428 (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ aux_sym_9858 y aux_sym_2778 _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (submoduleDef_129 H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (submoduleDef_129 H Λ J).restrictScalars O →+ (submoduleDef_129 H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, mem_of_ring_hom_lem_30 ρ aux_sym_9858 (aux_sym_4428 (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, aux_sym_6589⟩ := eq_of_local_ring_lem_9 f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, aux_sym_2778⟩
      exact ⟨v, v.2, (congrArg Subtype.val aux_sym_6589).trans (hf v)⟩) a3 (aux_iff_lem_1830.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end aux_sym_6671.aux_sym_5566
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_4729.aux_sym_5566 (aux_sym_10849 aux_sym_6157 Sc aux_lem_19178 aux_le_lem_8838 aux_le_lem_8572 aux_le_lem_7984 aux_le_lem_9093 aux_eq_lem_13728 mem_of_subring_lem_11)
open aux_sym_7836 (AuxNs4060)
theorem _root_.aux_sym_4729.aux_sym_5566.aux_sym_209 : aux_sym_10849 (aux_sym_6157 · 3) subringISupDef rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := aux_lem_19178 hR sz; omega : 1 ≤ aux_sym_6157 _ 3), one_pos, (aux_lem_11731 n l H σ).choose_spec.2⟩
end aux_sym_6671.aux_sym_5566
