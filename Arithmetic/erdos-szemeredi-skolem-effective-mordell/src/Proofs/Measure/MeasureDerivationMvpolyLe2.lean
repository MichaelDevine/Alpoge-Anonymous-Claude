module
public import Proofs.Measure.MeasureDerivationMvpolyLe
public import Proofs.Derivation.DerivationMvpolyMatrixMem6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs5683 Fintype
open scoped Nat

namespace AuxNs1337

variable {g M : ℕ}

private theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (aux_le_lem_8671 hG _))

private theorem aux_lem_27607 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact aux_le_lem_8254 hG k _

private theorem aux_le_lem_802 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem aux_le_lem_8272 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem aux_lem_32230 (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem card_le_lem_386 : card (aux_sym_10374 g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem ideal_aeval_eq_of_mvpoly_lem_14 {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end AuxNs1337

open AuxNs1337

public theorem aux_lem_25886 : AuxNs1337 := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : aux_sym_8606 G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (aux_lem_27607 hG hi s).trans (hGG'.2 s)
  have h_step_21305 := hs.level
  set N := (G^[25] s)!
  have aux_sym_6804 : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (aux_le_lem_8671 hG s).trans (by simpa using aux_lem_27607 hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.aux_sym_9480.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have h_step_3918 : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (aux_lem_27607 hG (by norm_num) s)
  have h_step_17518 : (G^[25] s)! ∣ N := dvd_rfl
  have h_step_7475 : T.c ∣ N := Nat.dvd_factorial T.aux_sym_5219 (hs.aux_sym_9480.1.trans (by omega))
  have aux_sym_4595 : ∀ k, auxDef_2636 (T.auxDef_8912 N k) (algHomDef_256 (g := g) M) :=
    fun k => aux_lem_18485 hG hA hL hs aux_sym_6804 h_step_3918 k
  obtain ⟨σ, h_step_10138, h_step_15412, h_step_52730⟩ := aux_lem_4866 g
  choose B h_step_10170 h_step_8027 using fun k => T.alg_hom_eq_lem_418 aux_sym_6804 hN2 k
  have B' := fun k => (T.aux_nonempty_lem_108 aux_sym_6804 hN2 k).some
  choose P h_step_28935 hPc h_step_22719 h_step_1237 using fun k => (B k).measure_deriv_eq_lem hM h2
  choose P' h_step_53420 h_step_10619 h_step_3940 h_step_48261 using fun k => (B' k).measure_deriv_eq_lem hM h2
  have h_step_27032 := fun k => T.of_deriv_lem_6 hM h2 ht aux_sym_6804 hN2 k (P' k) (h_step_53420 k)
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (aux_sym_10374 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.auxDef_10237, ∃ (D : ℕ) (c : ℕ → T.cone.auxDef_10237),
      (∀ d, σ (algebraMap _ (auxDef_9557 g) (c d)) = 2 ^ d * algebraMap _ (auxDef_9557 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := finset_sum_eq_of_mvpoly_lem_5 T.cone.aux_sym_257 G
    refine ⟨D, fun d => T.cone.aux_sym_4193 (weightedHomogeneousComponent T.cone.aux_sym_257 d G),
      fun d => T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have h_step_26873 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).ideal_fld_2 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.aux_sym_7857.symm a, (h_step_8027 k a).symm⟩
  let w : T.cone.θ ⊕ T.cone.η → T.cone.auxDef_10237 := fun l => T.cone.aux_sym_4193 (X l)
  have h_step_35565 : ∀ F, aeval w F = T.cone.aux_sym_4193 F := ideal_aeval_eq_of_mvpoly_lem_14 T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.auxDef_10237) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, h_step_35565 F⟩
  have aux_sym_2965 : auxDef_11311 s (Sum.elim (fun l => algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (w l))
      (algHomDef_256 (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.aux_sym_9480.2.1
  have hH : ∀ k, aux_sym_388 s (T.ch k) := hs.aux_sym_4531.2.2.1
  have h_step_8519 : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.fld_2481 k (Ideal.Quotient.eq_zero_iff_mem.1 ((h_step_35565 _).symm.trans h))
  have h_step_48837 : ∀ m k, T.aux_decl_360 m k = (m : T.cone.auxDef_10237) * aeval w (T.ch k) := fun m k => by
    rw [h_step_35565]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.aux_decl_360 N k = (N : T.cone.auxDef_10237) * aeval w (T.ch k) := h_step_48837 N
  have h_step_17180 := fun k => ring_hom_aeval_of_mvpoly_lem T.alg_hom_injective_lem w hw (algHomDef_256 (g := g) M)
    (aux_ne_zero_lem_680 M) hG hA aux_sym_2965 hκ T.ch hH h_step_8519 aux_sym_6804 h_step_3918 (T.aux_decl_360 N) hD hV
    (fun k => (B k).aux_lem_5652) aux_sym_4595 k
  have h_step_27135 : ∀ k, IsNoetherianRing (T.auxDef_8912 N k) := fun k => by
    have := T.localization_lem aux_sym_6804 k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.aux_decl_360 N k)) _ inferInstance
  have h_step_23906 := fun k m (hm : G^[20] s ≤ m) =>
    haveI := h_step_27135 k
    of_ring_hom_aeval_lem (aux_ne_zero_lem_680 M) (B k).aux_lem_5652 (aux_sym_4595 k)
      fun B' _ _ => h_step_17180 k B' 0 m hm
  have : IsDomain T.cone.auxDef_10237 := Function.Injective.isDomain _ T.alg_hom_injective_lem
  have hpos := finrank_lt_of_alg_hom_lem T.alg_hom_injective_lem c₀ (aux_ne_zero_lem_680 M c₀) (G^[20] s)
  have hr := fun k => (finrank_eq_of_alg_hom_lem_2 (y := algHomDef_256 (g := g) M) (m := G^[20] s)
    T.alg_hom_injective_lem (T.aux_ne_zero_lem_28 aux_sym_6804 k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (aux_sym_10374 g M) ≤ s := card_le_lem_386.trans (by omega)
  have hrank : Module.finrank T.cone.auxDef_10237 (aux_sym_2433 T.cone.auxDef_10237 (algHomDef_256 (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrank_card_le_lem_9 (B := T.cone.auxDef_10237) (algHomDef_256 (g := g) M) (G^[20] s)
    have h2 : card (aux_sym_10374 g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (aux_le_lem_8272 hG (aux_le_lem_8254 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.aux_sym_257 l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.aux_sym_257 d F) = 0 := fun F hF d => by
    rw [h_step_35565] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.aux_sym_6678 F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have h_step_41701 : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact aux_le_lem_8671 hG _
  obtain ⟨L, d, V, l, h_step_3799, hds, h_step_13759, h_step_54298, hls⟩ := mvpoly_linear_map_le_of_ideal_lem T.alg_hom_injective_lem w hw
    (algHomDef_256 (g := g) M) (aux_ne_zero_lem_680 M) hG hA aux_sym_2965 hκ T.ch hH h_step_8519 aux_sym_6804 h_step_17518 (T.aux_decl_360 N) hD
    T.cone.aux_sym_257 hwt hgr σ (fun l => T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (isWeightedHomogeneous_X ℤ T.cone.aux_sym_257 l)) (h_step_10138 M)
    (t := Sum.inl) (fun _ => rfl) h_step_26873 (G^[20] s + 2) h_step_41701 (fun k => h_step_23906 k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := aux_lem_27607 hG (by norm_num) s
  choose aux_sym_8494 h_step_30082 h_step_46221 h_step_21078 using fun k => lin_indep_ring_hom_ne_zero_of_measure_lem T.alg_hom_injective_lem w hw
    (algHomDef_256 (g := g) M) (aux_ne_zero_lem_680 M) hG hA aux_sym_2965 hκ T.ch hH h_step_8519 aux_sym_6804 h_step_3918 (T.aux_decl_360 N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [h_step_53420, h_step_28935]) (by rw [h_step_10619, hPc]) (by rw [h_step_3940, h_step_22719]) c₀ ((h_step_27032 k).2 c₀)
    (h_step_27032 k).1 (B' k).aux_lem_5652 (fun _ h_step_53203 => (B' k).alg_hom_exists_of_ideal_lem hM c₀ h_step_53203.ne_top) (h_step_17180 k)
    (h_step_23906 k _ le_rfl) (hr k) (l k) V h_step_3799 (fun j γ => (h_step_13759 j γ).1) (h_step_54298 k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, h_step_23904, h_step_12015⟩ := mvpoly_alg_hom_le_of_measure_lem hG hA hL hs aux_sym_6804 h_step_3918 k (P k)
        (h_step_28935 k) (hPc k) (h_step_22719 k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, h_step_23904, ?_⟩
      refine (congrArg (fun x : T.cone.auxDef_10237 => algebraMap T.cone.auxDef_10237 (auxDef_9557 g) x ^ e *
        (algHomDef_256 M c₀ ^ (G^[20] s + 2) * (P k).field E j (aux_sym_4545 (algHomDef_256 (g := g) M) β /
          algHomDef_256 M c₀ ^ G^[20] s))) (h_step_48837 m' k).symm).trans (h_step_12015.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.auxDef_10237 => algebraMap T.cone.auxDef_10237 (auxDef_9557 g) x *
        aux_sym_4545 (algHomDef_256 (g := g) M) γ) (h_step_35565 (C γ)).symm
  have h_step_52019 : ∏ k, aux_sym_8494 k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => h_step_46221 k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (aux_lem_32230 _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.aux_sym_9480.2.1.trans (aux_le_lem_8254 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (aux_le_lem_802 hG h1).trans h2
  let F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g :=
    { fld_219 := aux_sym_10374 g M
      fld_1262 := aux_sym_10374 g M
      Open := Fin T.r
      AuxNs781 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := optionDef_95 g
      injective := T.alg_hom_injective_lem
      scale := σ
      exists_sum := hsum
      coord := algHomDef_256 M
      aux_sym_9665 := aux_ne_zero_lem_680 M
      fld_817 := h_step_10138 M
      origin := c₀
      den := T.aux_decl_360 N
      den_ne_zero := T.aux_ne_zero_lem_28 aux_sym_6804
      alg_hom_fld_3 := fun k => ⟨4 ^ g, T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (by
        simpa using (isWeightedHomogeneous_C T.cone.aux_sym_257 (N : ℤ)).mul (T.fld_1805 k))⟩
      deriv := fun j => Derivation.derivationAlgHomDef_19 (derivationComplexDef_9 j) (T.alg_hom_eq_zero_lem_3 j)
      fld_1612 := auxDef_640 M
      volume := auxDef_5615 g T.c
      minor := fun E => T.cone.aux_sym_4193 (T.D E)
      fld_2171 := 1
      fld_1433 := 2
      deriv_fld := h_step_15412
      fld_593 := fun e j => h_step_52730 1 _ (aux_lem_8068 M e j)
      measure_fld := by
        rw [auxDef_5615, map_mul, map_natCast, h_step_52730 2 _ aux_lem_23989]
        ring
      fld_1200 := P
      deriv_fld_2 := h_step_28935
      fld_2086 := hPc
      measure_fld_2 := h_step_22719
      aux_sym_6143 := fun k E => by rw [h_step_1237]; exact h_step_10170 k E
      smooth := aux_sym_4595
      faithful := fun k a => AuxNs1344.of_alg_hom_deriv_lem Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [h_step_53420, h_step_28935]) a (aux_sym_4595 k a) ((h_step_27032 k).2 a)
      aux_sym_6678 := fun k => (B k).aux_lem_5652
      order := G^[20] s
      aux_sym_597 := h_step_17180
      rank := Module.finrank T.cone.auxDef_10237 (aux_sym_2433 T.cone.auxDef_10237 (algHomDef_256 (g := g) M) (G^[20] s)) - 1
      projective := fun k => h_step_23906 k _ le_rfl
      finrank_eq := hr
      aux_sym_530 := fun j γ => T.cone.aux_sym_4193 (V j γ)
      aux_sym_4039 := d
      fld_381 := fun j γ => T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (h_step_13759 j γ).2
      form := l
      fld_1752 := fun k j γ => (h_step_54298 k j γ).trans (congrArg _ (h_step_35565 _))
      sum_fld_4 := hls
      aux_sym_8494 := ∏ k, aux_sym_8494 k
      independent := fun k A _ x hx => h_step_21078 k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
      exists_point := fun k _ _ x => (B k).ring_hom_alg_hom_eq_lem_38 hM c₀ x
      frame := fun f i => T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))))
      jacobian := fun f => T.cone.aux_sym_4193 (T.cone.W f.1)
      fld_1684 := auxDef_4242 g
      alg_hom_fld_29 := fun f i => by
        have h := T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (isWeightedHomogeneous_X ℤ T.cone.aux_sym_257 (Sum.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))))
        rwa [show T.cone.aux_sym_257 (Sum.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))) = 1 from rfl, pow_one] at h
      alg_hom_fld_26 := fun f => by
        have h := T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (T.cone.fld_2844 f.1)
        rwa [T.k₁_eq] at h
      fld_2353 := fun k => T.aux_lem_23082 aux_sym_6804 hN₀ k
      aux_sym_9004 := fun k f => Classical.choice (T.alg_hom_nonempty_lem_3 aux_sym_6804 hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), h_step_52019, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      fld_418 := Equiv.refl _
      den_eq := fun _ => rfl
      fld_1430 := Equiv.refl _
      aux_sym_4906 := fun _ => rfl
      aux_sym_10482 := Equiv.refl _
      aux_sym_3578 := fun _ => rfl
      aux_sym_7810 := fun f i => T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i)
      frame_eq := fun _ _ => rfl
      fld_1443 := h_step_52730
      fld_2514 := (Finset.prod_pos fun k _ => h_step_30082 k : 0 < ∏ k, aux_sym_8494 k)
      fld_1618 := rfl
      fld_1669 := rfl
      fld_495 := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := AuxNs1337.derivation_matrix_eq_of_mvpoly_lem T hM h2 aux_sym_6804 hN2 h_step_7475 hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end aux_sym_5167.aux_sym_6953.AuxNs6656
