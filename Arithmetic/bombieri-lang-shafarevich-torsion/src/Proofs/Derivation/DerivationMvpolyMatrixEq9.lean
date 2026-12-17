import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace aux_sym_7646
namespace DerivationMvpolyNs14

theorem mvpoly_matrix_eq_of_ring_hom_lem {N c : ℕ} {A J k : Type} [CommRing A] [CommRing k] (G : J → aux_sym_123 N A) (ι : Fin c → J)
    (κ : Fin c → Fin N) (φ : A →+* k) (x : Fin N → k) :
    eval₂ φ x (aux_sym_14 G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det :=
  (eval₂Hom φ x).map_det _

theorem eval_eq_zero_of_ring_hom_lem_4 {N c : ℕ} {A J k : Type} [CommRing A] [Field k] (G : J → aux_sym_123 N A) (hG : ringHomEvalDef_3 c G)
    (φ : A →+* k) (x : Fin N → k) (hx : aux_sym_7508 (gen G) φ x) (ι : Fin (c + 1) → J) (κ : Fin (c + 1) → Fin N) :
    eval₂ φ x (aux_sym_14 G ι κ) = 0 := by
  obtain ⟨ι₀, aux_sym_6518, h, hh, aux_sym_8036⟩ := hG k φ x hx
  have h0 : eval₂ φ x h ≠ 0 := by
    intro z
    apply aux_sym_8036
    rw [eval₂_mul, z, zero_mul]
  have hz : ∀ j, eval₂ φ x (G j) = 0 := fun j => hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  choose q hq using fun j => Ideal.mem_span_range_iff_exists_fun.1 (hh j)
  rw [mvpoly_matrix_eq_of_ring_hom_lem]
  have key : (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))) =
      (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t)) *
        (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t)))) := by
    ext i j
    have e := congrArg (fun f => eval₂Hom φ x (pderiv (κ j) f)) (hq (ι i))
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Function.comp, coe_eval₂Hom, hz,
      zero_mul, add_zero] at e
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_assoc]
    rw [← Finset.mul_sum, e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  by_contra hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hd)
  have hr := Matrix.rank_of_isUnit _ hu
  rw [key] at hr
  have h1 := (Matrix.rank_mul_le_left
    (Matrix.of fun (i : Fin (c + 1)) (t : Fin c) => (eval₂ φ x h)⁻¹ * eval₂ φ x (q (ι i) t))
    (Matrix.of fun (t : Fin c) (j : Fin (c + 1)) => eval₂ φ x (pderiv (κ j) (G (ι₀ t))))).trans
    (Matrix.rank_le_width _)
  rw [hr, Fintype.card_fin] at h1
  omega

theorem aux_iff_lem_478 {N : ℕ} {A B J k : Type} [CommRing A] [CommRing B] [Fintype J] [Field k] (gb : mvpolyRingHomEvalDef_6) (G : J → aux_sym_123 N A)
    (ψ : A →+* B) (φ : B →+* k) (x : Fin N → k) :
    aux_sym_7508 (gen (aux_sym_10091 ψ G)) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (φ.comp ψ) x (G j) = 0 := by
  rw [((gb N B J (aux_sym_10091 ψ G)).1 k φ x).1]
  simp only [aux_sym_10091, eval₂_map]

theorem of_ring_hom_lem_168 {N c d : ℕ} {A E L J : Type} [CommRing A] [Field E] [Field L] [Fintype J] (gb : mvpolyRingHomEvalDef_6)
    (nz : auxDef_4815) (G : J → aux_sym_123 N A) (hG : ∀ j, (G j).IsHomogeneous d) (ε : A →+* E) (hε : Function.Injective ε)
    (φ : A →+* L) (hs : ringHomEvalDef_3 c (aux_sym_10091 φ G)) : AuxNs257 c (aux_sym_10091 ε G) := by
  classical
  let H : J ⊕ ((Fin c → J) × (Fin c → Fin N)) → aux_sym_123 N A := Sum.elim G fun p => aux_sym_14 G p.1 p.2
  obtain ⟨u, e, hu, hl⟩ := nz N A _ L H (Sum.elim (fun _ => d) fun _ => c * (d - 1)) φ
    (by
      rintro (j | p)
      · exact hG j
      · exact (gb N A J G).2.2.1 d c hG p.1 p.2)
    (by
      intro k _ ψ x hx
      rw [((gb N A _ H).1 k (ψ.comp φ) x).1] at hx
      obtain ⟨ι, κ, h, -, aux_sym_8036⟩ := hs k ψ x ((aux_iff_lem_478 gb G φ ψ x).2 ⟨hx.1, fun j => hx.2 (Sum.inl j)⟩)
      apply aux_sym_8036
      have := hx.2 (Sum.inr (ι, κ))
      rw [eval₂_mul, ((gb N A J G).2.2.2 L φ).2.1, eval₂_map]
      exact mul_eq_zero_of_right _ this)
  intro k _ ψ x hx
  by_contra hn
  rw [aux_iff_lem_478 gb] at hx
  have hon : aux_sym_7508 (gen H) (ψ.comp ε) x := by
    rw [((gb N A _ H).1 k (ψ.comp ε) x).1]
    refine ⟨hx.1, ?_⟩
    rintro (j | p)
    · exact hx.2 j
    · by_contra hp
      refine hn ⟨p.1, p.2, ?_⟩
      rw [((gb N A J G).2.2.2 E ε).2.1, eval₂_map]
      exact hp
  apply hx.1
  funext l
  have h1 := hon.2 _ (hl l)
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    apply hu
    have : u = 0 := (ψ.injective.comp hε) (by simpa using h2)
    rw [this, map_zero]
  · exact eq_zero_of_pow_eq_zero h2

end DerivationMvpolyNs14

open DerivationMvpolyNs14 in
theorem aux_lem_6719 : mvpolyRingHomEvalDef_6 → AuxNs320 → AuxNs48 → auxDef_4815 → sumDef_155 → aux_sym_8954 → auxDef_5801 := by
  intro gb aux_sym_5026 ge nz aux_sym_4919 aux_sym_5923 N c d A E J _ _ _ _ _ _ _ G hG
  classical
  have hε : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  haveI : CharZero E := charZero_of_injective_ringHom hε
  obtain ⟨e₀, u₁, hu₁, h₁⟩ := aux_sym_5923 N A J G (fun _ => d) hG
  obtain ⟨q, z, hz, aux_sym_2424, hu₂, h₂⟩ := aux_sym_4919 N A J Unit ((Fin (c + 1) → J) × (Fin (c + 1) → Fin N) × Fin N) G (fun _ => d)
    (fun p _ => X p.2.2 ^ e₀ * aux_sym_14 G p.1 p.2.1) (fun _ => 0) hG
  refine ⟨u₁ * aux_sym_2424, mul_ne_zero hu₁ hu₂, fun L _ φ hφ hs => ?_⟩
  rw [map_mul] at hφ
  refine ge N c E J _ (of_ring_hom_lem_168 gb nz G hG _ hε φ hs) fun ι κ l => ⟨e₀, ?_⟩
  obtain ⟨a, ha⟩ := h₂ L φ (right_ne_zero_of_mul hφ) (fun _ => 1) (fun _ => isHomogeneous_one _ _) (by
    rintro ⟨ι, κ, l⟩
    have h_step_32556 := aux_sym_5026 N c L J (aux_sym_10091 φ G) hs (aux_sym_14 (aux_sym_10091 φ G) ι κ) (AlgebraicClosure L) (algebraMap _ _)
      fun x hx => eval_eq_zero_of_ring_hom_lem_4 _ hs _ x hx ι κ
    have hh : (aux_sym_14 (aux_sym_10091 φ G) ι κ).IsHomogeneous ((c + 1) * (d - 1)) :=
      (gb N L J (aux_sym_10091 φ G)).2.2.1 d (c + 1) (fun j => (hG j).map φ) ι κ
    have hm := (h₁ L φ (left_ne_zero_of_mul hφ) (e₀ + (c + 1) * (d - 1)) (Nat.le_add_right _ _)).1
      (X l ^ e₀ * aux_sym_14 (aux_sym_10091 φ G) ι κ) ((isHomogeneous_X_pow l e₀).mul hh)
      ((aux_decl_279 (gen (aux_sym_10091 φ G))).mul_mem_left _ h_step_32556)
    simpa only [Finset.univ_unique, Finset.sum_singleton, mul_one, map_mul, map_pow, map_X,
      ((gb N A J G).2.2.2 L φ).2.1] using hm)
  have hex : ∃ t, z t () ≠ 0 := by
    by_contra hn
    push Not at hn
    have := ha ()
    simp [hn] at this
  obtain ⟨t, ht⟩ := hex
  have hc : z t () = C ((z t ()).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 ((hz t).1 ()))
  have hb : (z t ()).coeff 0 ≠ 0 := by
    intro h0
    apply ht
    rw [hc, h0, C_0]
  have hb' : algebraMap A E ((z t ()).coeff 0) ≠ 0 := fun h0 => hb (hε (by simpa using h0))
  have hm := (hz t).2 (ι, κ, l)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hm
  have hm' := Ideal.mem_map_of_mem (map (σ := Fin N) (algebraMap A E)) hm
  rw [← ((gb N A J G).2.2.2 E (algebraMap A E)).1] at hm'
  have aux_sym_3668 := Ideal.mul_mem_right (C (algebraMap A E ((z t ()).coeff 0))⁻¹) _ hm'
  have e1 : map (σ := Fin N) (algebraMap A E) (z t default) = C (algebraMap A E ((z t ()).coeff 0)) := by
    rw [← map_C (σ := Fin N), ← hc]
  rw [map_mul, e1, mul_assoc, ← C_mul, mul_inv_cancel₀ hb', C_1, mul_one, map_mul, map_pow, map_X,
    ← ((gb N A J G).2.2.2 E (algebraMap A E)).2.1] at aux_sym_3668
  exact aux_sym_3668

end aux_sym_7646
