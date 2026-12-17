module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly103

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

private theorem power_series_lem_10 {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem of_poly_lem_206 {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : auxDef_682 W a)
    (hab : a ≤ b) : auxDef_682 W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem aux_lem_21866 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : aux_sym_96 F t y g H f) (hi : i ≤ g) :
    aux_sym_96 F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := h_step_4549 (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    h_step_4549, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact h_step_17840 _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem aux_le_lem_10621 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (aux_sym_582 hG k x).trans ((Nat.le_add_right _ 2).trans (aux_le_lem_10621 hG _))

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (aux_sym_582 hG d x)

private theorem aux_le_lem_4721 {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
    (hm : m ≤ (g + 1) * (D₀ + 1)) : G (G^[3] (g + g + m)) + 2 ≤ G' (g + D₀) := by
  have hG := hL.1
  have h1 : g + g + m ≤ G (g + D₀) := by
    refine le_trans ?_ (hG.2 (g + D₀))
    calc g + g + m ≤ (g + D₀ + 2) ^ 2 := by nlinarith
      _ ≤ (g + D₀ + 2) ^ (g + D₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G^[4] (g + g + m) ≤ G^[5] (g + D₀) := by
    rw [Function.iterate_succ_apply G 4 (g + D₀)]
    exact hG.1.iterate 4 h1
  calc G (G^[3] (g + g + m)) + 2 = G^[4] (g + g + m) + 2 := by
        rw [Function.iterate_succ_apply' G 3]
    _ ≤ G (G^[4] (g + g + m)) := aux_le_lem_10621 hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := aux_le_lem_5421 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem aux_lem_10825 : auxDef_12707 := by
  intro h_step_28819 aux_sym_9300 h_step_8714 h_step_9196 h_step_41244 aux_sym_10283 h_step_46740 hAlg _ h_step_43054 h_step_22745 G G' h_step_51950 _ h_step_55733 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z h_step_22883 h_step_10861 h_step_48028 h_step_34158 v h_step_35283
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := h_step_51950.1
  set n := Fintype.card 𝓑.AuxNs73 with hn
  set D₁ := G' (g + D₀) with h_step_41229
  have h_step_19176 : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((aux_sym_582 hG 99 _).trans (h_step_51950.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((h_step_10861 j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((h_step_10861 j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((h_step_10861 j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := h_step_28819 h_step_43054 F K 𝓑 y H q P z h_step_10861 h_step_48028 h_step_34158 v
  obtain ⟨ψ, u, φ, h_step_1804, h_step_43690, h_step_46883, hψs, hφ, h_step_10475⟩ :=
    aux_sym_9300 F K 𝓑 y H q P z v S h_step_10861 h_step_48028 h_step_34158 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (aux_sym_42 (q j) 𝓑.t) := by
    intro j
    have := h_step_43690 j ⟨_, ht j⟩
    rw [h_step_1804 j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := h_step_46740 _ (φ e) D₀ D₁ h_step_19176 fun D h1 h2 => by
        have := h_step_10475 e he D
        rw [h_step_35283 e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := h_step_8714 (AlgebraicClosure F) 𝓑.AuxNs73 u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact h_step_48028.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply h_step_48028.2.1 j e he
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [h, map_natCast])
    (fun e he => by
      obtain ⟨hr0, hp, hr, hd⟩ := hpr e he
      refine ⟨hr0, hp, hr, ?_⟩
      rw [show (r e : PowerSeries _) * ∏ j, ((e : PowerSeries _) - u j) - (p e : PowerSeries _) *
          ∏ j, -u j = ((r e : PowerSeries _) * φ e - (p e : PowerSeries _)) *
          ∏ j, -u j by rw [← hφ e he]; ring]
      exact dvd_mul_of_dvd_left hd _)
  choose W hW using fun j => (hσ j).2.2
  have hT := fun j => h_step_9196 h_step_22745 F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (h_step_10861 j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ h_step_20209 h_step_30991 h_step_24300 h_step_21478 h_step_2459 h_step_27868 using hT
  have h_step_43093 : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    h_step_27868 j (ψ j) D₁ (h_step_43690 j) (fun f h => by rw [h_step_1804 j (ht j)]; exact h_step_46883 j f h)
      (by rw [h_step_1804 j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have aux_sym_6613 : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := h_step_22883.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have h_step_14239 : g + g + m ≤ N := aux_sym_582 hG 3 _
  have h_step_16116 : 2 ≤ N := by
    have aux_sym_7858 : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := aux_le_lem_10621 hG (G^[2] (g + g + m))
    omega
  have h_step_46891 : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (aux_le_lem_5421 hG (by norm_num : 1 ≤ 3) _)
  have hSA := h_step_41244 G hG h_step_55733
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with h_step_28129
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [h_step_28129, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((power_series_lem_10 (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (h_step_43093 j _))
    obtain ⟨-, -, h3⟩ := h_step_55733 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := h_step_55733 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := h_step_55733 (AlgebraicClosure F) (G N)
    let c : 𝓑.AuxNs73 → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.AuxNs73 → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.AuxNs73 ⊕ 𝓑.AuxNs73, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ auxDef_682 V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) h_step_22883.model (of_poly_lem_206 h_step_22883.degree (by omega))
            (aux_lem_21866 (h_step_22883.basis b.1).2 (by have := b.2.isLt; have := h_step_22883.aux_sym_1636 b.1; omega))
            (h_step_24300 j) (h_step_2459 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [h_step_20209 j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, h_step_9243, h_step_44576⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, of_poly_lem_206 h_step_9243 h_step_46891, h_step_44576⟩
    let eqv := Fintype.equivFin (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)
    let a : Fin (Fintype.card (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.AuxNs73 ⊕ 𝓑.AuxNs73))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have h_step_33247 : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have h_step_22145 := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := h_step_22883.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact h_step_33247.trans h_step_16116
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β h_step_22145 ((pow_dvd_pow _ ?_).trans hdvd)
    have := aux_le_lem_4721 h_step_51950 g D₀ m aux_sym_6613
    rw [← hN, ← h_step_41229] at this
    omega
  exact aux_sym_10283 hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (h_step_10861 j).1)
    h_step_22883.smooth h_step_24300 (fun j f => by rw [h_step_20209 j]; exact h_step_21478 j f _)
    (fun j => by rw [h_step_20209 j]; exact h_step_2459 j)
    (fun j => ⟨W j, (hW j).1, by rw [h_step_20209 j]; exact (hW j).2.2⟩)
    (fun b => by simp only [h_step_20209]; exact hβ b)

end AuxNs3019.AuxNs6255
