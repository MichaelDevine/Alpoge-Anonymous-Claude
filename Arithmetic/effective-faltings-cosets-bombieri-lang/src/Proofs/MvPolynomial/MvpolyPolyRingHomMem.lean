module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488
theorem mem_of_poly_coeff_lem_2 {L : Type} [Field L] (O : ValuationSubring L) (p : Polynomial L)
    (hp : ∀ k, p.coeff k ∈ O) (hl : p.leadingCoeff⁻¹ ∈ O) (h0 : p.leadingCoeff ≠ 0) {z : L} (hz : p.eval z = 0) : z ∈ O := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, q.map (algebraMap O L) = p :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
    exact hz
  have hint := isIntegral_leadingCoeff_smul q z hqz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hlc : (q.leadingCoeff : L) = p.leadingCoeff := by
    rw [← hq, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  have hzeq : z = p.leadingCoeff⁻¹ * (w : L) := by
    have : (w : L) = q.leadingCoeff • z := hw
    rw [this, Algebra.smul_def]
    change z = p.leadingCoeff⁻¹ * ((q.leadingCoeff : L) * z)
    rw [hlc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hzeq]
  exact O.mul_mem _ _ hl w.2

theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aux_lem_20419 {S : AuxNs1802} (τ : S.E ≃ₐ[S.k] S.E) {m : ℕ} {e : S.E}
    (h : aux_sym_6190 m fun _ : Unit => e) : aux_sym_6190 m fun _ : Unit => τ e := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := aeval_eq_of_mvpoly_ring_hom_lem_11 (τ : S.E →+* S.E) (fun _ : Unit => e) H
  rw [hz, map_zero] at h1
  exact h1.symm

private theorem finset_card_eq_zero_of_mvpoly_lem_2 {E : Type} [Field E] [CharZero E] {m : ℕ} {H : MvPolynomial Unit ℤ}
    (hH : H ≠ 0) (hb : aux_sym_388 m H) :
    ∃ Z : Finset E, Z.card ≤ m ∧ ∀ e : E, aeval (fun _ : Unit => e) H = 0 → e ∈ Z := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have aux_sym_398 : ∀ e : E, aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
    intro e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm
  have hp0 : p ≠ 0 := fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h))
  have aux_sym_8921 : p.natDegree ≤ m := by
    have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
      rw [hp]
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
          MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
        MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
    rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  set q := p.map (Int.castRingHom E)
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).2 hp0
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
    (Polynomial.natDegree_map_le.trans aux_sym_8921)), fun e he => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots aux_sym_2439, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, ← aux_sym_398]
  exact he

theorem alg_hom_finset_eq_zero_of_mvpoly_lem {S : AuxNs1802} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.AuxStruct13 Ω) {s : S.G.AuxStruct13 S.E} {aux_sym_7479 : Fin (S.r + 1) → S.E} (hs : s.AuxNs346 aux_sym_7479)
    {m : ℕ} (aux_sym_3988 : ∀ l, aux_sym_6190 m fun _ : Unit => aux_sym_7479 l) (h_step_41578 : Fin (S.r + 1))
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) {d : ℕ} (hd : ∀ l, (R l).natDegree ≤ d)
    (aux_sym_6778 : ∀ τ : S.E ≃ₐ[S.k] S.E, ∃ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x ∧ x h_step_41578 = 1 ∧
      ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ U : Finset (Fin (S.r + 1) → Ω), U.card ≤ m ^ (S.r + 1) * d ^ (S.r + 1) ∧
      ∀ (τ : S.E ≃ₐ[S.k] S.E) (y : Fin (S.r + 1) → Ω),
        (∀ x, (P - S.const Ω (S.aux_sym_47 τ s)).AuxNs346 x → x h_step_41578 = 1 → ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) →
        y ∈ U := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose H h_step_8519 h_step_53716 h_step_21811 using aux_sym_3988
  choose aux_sym_4529 hZc h_step_24546 using fun l => finset_card_eq_zero_of_mvpoly_lem_2 (E := S.E) (h_step_8519 l) (h_step_53716 l)
  choose x hx hxo hxl using aux_sym_6778
  let Y : (Fin (S.r + 1) → S.E) → Finset (Fin (S.r + 1) → Ω) := fun z =>
    if h : ∃ τ : S.E ≃ₐ[S.k] S.E, (fun l => τ (aux_sym_7479 l)) = z then
      Fintype.piFinset fun l => ((R l).map (aeval (x (Classical.choose h))).toRingHom).roots.toFinset
    else ∅
  refine ⟨(Fintype.piFinset aux_sym_4529).biUnion Y, Finset.card_biUnion_le.trans ?_, fun τ y aux_sym_5102 => ?_⟩
  · have hY : ∀ z, (Y z).card ≤ d ^ (S.r + 1) := fun z => by
      simp only [Y]
      split_ifs with h
      · rw [Fintype.card_piFinset]
        calc ∏ l, _ ≤ ∏ _l : Fin (S.r + 1), d := Finset.prod_le_prod' fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans (hd l)))
          _ = d ^ (S.r + 1) := by simp
      · simp
    have aux_sym_5944 : (Fintype.piFinset aux_sym_4529).card ≤ m ^ (S.r + 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ l, (aux_sym_4529 l).card ≤ ∏ _l : Fin (S.r + 1), m := Finset.prod_le_prod' fun l _ => hZc l
        _ = m ^ (S.r + 1) := by simp
    calc ∑ z ∈ Fintype.piFinset aux_sym_4529, (Y z).card ≤ ∑ _z ∈ Fintype.piFinset aux_sym_4529, d ^ (S.r + 1) :=
          Finset.sum_le_sum fun z _ => hY z
      _ = (Fintype.piFinset aux_sym_4529).card * d ^ (S.r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (S.r + 1) * d ^ (S.r + 1) := Nat.mul_le_mul_right _ aux_sym_5944
  · have hz : (fun l => τ (aux_sym_7479 l)) ∈ Fintype.piFinset aux_sym_4529 := Fintype.mem_piFinset.2 fun l => h_step_24546 l _ (by
      have h1 := aeval_eq_of_mvpoly_ring_hom_lem_11 (τ : S.E →+* S.E) (fun _ : Unit => aux_sym_7479 l) (H l)
      rw [h_step_21811 l, map_zero] at h1
      exact h1.symm)
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    have h : ∃ τ' : S.E ≃ₐ[S.k] S.E, (fun l => τ' (aux_sym_7479 l)) = fun l => τ (aux_sym_7479 l) := ⟨τ, rfl⟩
    simp only [Y, dif_pos h]
    have hτ' : S.aux_sym_47 (Classical.choose h) s = S.aux_sym_47 τ s := by
      have h1 : (S.aux_sym_47 (Classical.choose h) s).AuxNs346 fun l => (Classical.choose h) (aux_sym_7479 l) :=
        S.G.aux_lem_17408 S.homogeneous _ hs
      rw [Classical.choose_spec h] at h1
      exact AuxNs3590.AuxStruct13.AuxNs346.ext h1 (S.G.aux_lem_17408 S.homogeneous _ hs)
    rw [Fintype.mem_piFinset]
    intro l
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (x (Classical.choose h))).toRingHom
      (hxl (Classical.choose h) l)
    have aux_sym_8036 : (R l).map (aeval (x (Classical.choose h))).toRingHom ≠ 0 := fun h0 =>
      hxl (Classical.choose h) l (by rw [h0, Polynomial.leadingCoeff_zero] at hlm; exact hlm.symm)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots aux_sym_8036, Polynomial.IsRoot, Polynomial.eval_map]
    have hx' := hx (Classical.choose h)
    rw [hτ'] at hx'
    exact aux_sym_5102 _ hx' (hxo _) l

theorem aux_le_lem_7569 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g r : ℕ} (hr : r + 1 ≤ g) :
    (G^[4] g) ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G^[20] g := by
  set M := G^[4] g with h_step_20107
  have h_step_56129 : g ≤ M := hG.aux_sym_582 4 g
  have h2 : G^[2] g ≤ M := hG.aux_sym_3857 (by norm_num) le_rfl
  have hM : M ^ (r + 1) ≤ G M :=
    ((Nat.pow_le_pow_left (by omega : M ≤ M + 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 M)
  have h5 : G M = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  calc M ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G M * G M := Nat.mul_le_mul hM ((Nat.pow_le_pow_left h2 _).trans hM)
    _ ≤ (G M + 2) ^ 2 := by nlinarith
    _ ≤ (G M + 2) ^ (G M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G M) := hG.2 _
    _ = G^[6] g := by rw [h5, ← Function.iterate_succ_apply' G 5 g]
    _ ≤ G^[20] g := hG.aux_sym_3857 (by norm_num) le_rfl

end AuxNs6488

end AuxNs3019.AuxNs3294
