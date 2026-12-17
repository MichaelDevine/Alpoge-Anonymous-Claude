module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyRingHom28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
namespace AuxNs1247

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.MvpolyPolyNs9
open scoped Nat

section Main

theorem mvpoly_aeval_ne_zero_of_complex_lem_6 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : auxDef_4815 G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, aux_sym_388 (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have aux_sym_5181 : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := aux_sym_5181 hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem aux_sym_2227 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ aux_sym_8606.aux_sym_32 hG h0 (hc.trans (aux_sym_8606.aux_sym_582 hG 1 g))
  have hg2 : g ≤ G^[2] g := aux_sym_8606.aux_sym_582 hG 2 g
  have h_step_56129 : g * M ≤ G^[3] g := aux_sym_8606.aux_sym_351 hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (aux_sym_8606.up hG (aux_sym_8606.aux_le_lem_4309 hG g) (by norm_num
      : 2 ≤ 3))
  have h_step_12406 : 1 + g * M ≤ G^[4] g := aux_sym_8606.aux_sym_266 hG h1 h_step_56129
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := aux_sym_8606.aux_sym_351 hG h_step_12406 h_step_12406
  have h2g : 2 ^ g ≤ G^[1] g := aux_sym_8606.aux_sym_1341 hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := aux_sym_8606.aux_le_lem_2123 hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := aux_sym_8606.aux_sym_351 hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have h_step_43635 : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have h_step_42554 : 10 ≤ G^[5] g := le_trans (by norm_num) (aux_sym_8606.up hG (aux_sym_8606.aux_le_lem_4309 hG g) (by
      norm_num : 2 ≤ 5))
  have h_step_40211 : 10 * G^[5] g ≤ G^[6] g := aux_sym_8606.aux_sym_351 hG h_step_42554 le_rfl
  have e1 : g * M ≤ G^[5] g := aux_sym_8606.up hG h_step_56129 (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := aux_sym_8606.up hG hP (by norm_num)
  have aux_sym_7858 : g ≤ G^[5] g := aux_sym_8606.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem mvpoly_le_of_option_lem_9 {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine mvpoly_lem_221.aeval_of_mvpoly_alg_hom_lem _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem of_mvpoly_poly_lem_73 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : auxDef_4815 G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (h_step_26462 : Φ.natDegree ≤ g) (h_step_7858 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (h_step_52881 : W.Monic) (h_step_39649 : AuxNs4315 g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (h_step_54963 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (h_step_19888 : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← h_step_52881.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have h_step_53399 := h_step_39649.1
  have h_step_30175 : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : auxDef_11387 σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have h_step_1474 : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (mvpoly_poly_iff_of_option_lem Φ W y).2 ⟨h_step_54963, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (eq_of_poly_lem_308 hA hAD) (eq_of_poly_lem_308 hB hBD)
  have hz : ∀ x : auxDef_11387 σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨h_step_34320, hWx⟩ := (mvpoly_poly_iff_of_option_lem Φ W x).1 hx
    obtain ⟨hgA, h_step_8017⟩ := poly_eq_lem_123 (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, h_step_33835⟩ := poly_eq_lem_123 (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact of_poly_lem_75 hgA hgB hWx.symm (by rw [h_step_8017, h_step_33835]; exact h_step_19888) (hC _ h_step_34320)
  obtain ⟨hs1, aux_sym_4074⟩ := aux_sym_2227 hL.1 hσ h_step_30175 hbg
  have aux_sym_4620 : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, aux_sym_388 (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := aux_lem_12398 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        h_step_39649 h_step_26462 h_step_7858 j
    refine ⟨h1.trans aux_sym_4074, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (auxDef_11387 σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (mvpolyPolyFinsetDef_17 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := card_le_of_mvpoly_poly_lem (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := aux_le_lem_5990 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W h_step_39649
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := mvpoly_aeval_ne_zero_of_complex_lem_6 hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (h_step_1474 j)

end Main

end AuxNs1247

open AuxNs1247 in
theorem aux_sym_10161 : auxDef_4908 := by
  intro G G' hL hN g σ _ Φ W hσ h_step_26462 h_step_7858 h_step_52881 h_step_39649 hC k _ ω hk h_step_54963
  classical
  by_contra hirr
  have h_step_15942 : (W.map (spec σ ω)).Monic := h_step_52881.map _
  obtain ⟨A, B, hA, hB, hAB, h_step_19888⟩ := poly_lem_119 h_step_15942 hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := h_step_52881.natDegree_map _
  have h_step_16 : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (mvpoly_le_of_option_lem_9 ω (W.coeff i)).trans (h_step_39649.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [h_step_52881.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := mvpoly_coeff_le_lem_12 (Nat.succ_pos g) hA hB hAB h_step_16
  have hBD := mvpoly_coeff_le_lem_12 (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) h_step_16
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have h_step_53399 := h_step_39649.1
  exact of_mvpoly_poly_lem_73 hL hN hσ h_step_26462 h_step_7858 h_step_52881 h_step_39649 hC hk h_step_54963 hA hB hAB h_step_19888
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end aux_sym_5167.AuxNs2876
