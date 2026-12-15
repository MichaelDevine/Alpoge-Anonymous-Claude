module
public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

private theorem deriv_dvd_lem_16 {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem artin_galois_prop_lem_2202 {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : DegreeLe W a)
    (hab : a ≤ b) : DegreeLe W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem artin_galois_prop_lem_2042 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : CoreArithmeticNs42 F t y g H f) (hi : i ≤ g) :
    CoreArithmeticNs42 F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := h_mvpoly_poly_ne_zero_hyp (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    h_mvpoly_poly_ne_zero_hyp, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact h_step_hyp_20170 _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem abs_le_lem_2444 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (core_arithmetic_le_lem_262 hG k x).trans ((Nat.le_add_right _ 2).trans (abs_le_lem_2444 hG _))

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (core_arithmetic_le_lem_262 hG d x)

private theorem artin_galois_le_lem_1642 {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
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
    _ ≤ G (G^[4] (g + g + m)) := abs_le_lem_2444 hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := combinatorics_graph_le_lem_1586 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem artin_galois_eq_lem_3314 : IsArtinGaloisEqPred2018 := by
  intro h_step_hyp_32700 core_arithmetic_eq_lem_21646 h_step_hyp_9902 h_step_hyp_10462 h_step_hyp_46666 convexMeasureDef_844 h_step_hyp_52788 hAlg _ h_mem_hyp_3310 h_subset_hyp_122 G G' h_step_hyp_58680 _ h_step_hyp_62958 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z h_step_hyp_25892 h_eq_hyp_1904 h_step_hyp_54248 h_step_hyp_38680 v h_step_hyp_39984
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := h_step_hyp_58680.1
  set n := Fintype.card 𝓑.WittSubspaceNs16 with hn
  set D₁ := G' (g + D₀) with h_le_hyp_11480
  have h_eq_hyp_3386 : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((core_arithmetic_le_lem_262 hG 99 _).trans (h_step_hyp_58680.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((h_eq_hyp_1904 j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((h_eq_hyp_1904 j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((h_eq_hyp_1904 j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := h_step_hyp_32700 h_mem_hyp_3310 F K 𝓑 y H q P z h_eq_hyp_1904 h_step_hyp_54248 h_step_hyp_38680 v
  obtain ⟨ψ, u, φ, h_step_hyp_2088, h_ne_zero_hyp_1598, h_step_hyp_52948, hψs, hφ, h_ne_zero_hyp_350⟩ :=
    core_arithmetic_eq_lem_21646 F K 𝓑 y H q P z v S h_eq_hyp_1904 h_step_hyp_54248 h_step_hyp_38680 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (value_2 (q j) 𝓑.t) := by
    intro j
    have := h_ne_zero_hyp_1598 j ⟨_, ht j⟩
    rw [h_step_hyp_2088 j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := h_step_hyp_52788 _ (φ e) D₀ D₁ h_eq_hyp_3386 fun D h1 h2 => by
        have := h_ne_zero_hyp_350 e he D
        rw [h_step_hyp_39984 e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := h_step_hyp_9902 (AlgebraicClosure F) 𝓑.WittSubspaceNs16 u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact h_step_hyp_54248.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply h_step_hyp_54248.2.1 j e he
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
  have hT := fun j => h_step_hyp_10462 h_subset_hyp_122 F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (h_eq_hyp_1904 j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ h_ne_zero_hyp_686 h_le_hyp_8654 h_step_hyp_27480 h_step_hyp_24242 h_step_hyp_2852 h_step_hyp_31600 using hT
  have h_step_hyp_48690 : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    h_step_hyp_31600 j (ψ j) D₁ (h_ne_zero_hyp_1598 j) (fun f h => by rw [h_step_hyp_2088 j (ht j)]; exact h_step_hyp_52948 j f h)
      (by rw [h_step_hyp_2088 j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have ideal_iff_lem_88 : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := h_step_hyp_25892.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have h_step_hyp_16150 : g + g + m ≤ N := core_arithmetic_le_lem_262 hG 3 _
  have h_step_hyp_18246 : 2 ≤ N := by
    have matrix_linear_eq_lem_9940 : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := abs_le_lem_2444 hG (G^[2] (g + g + m))
    omega
  have h_le_hyp_13026 : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (combinatorics_graph_le_lem_1586 hG (by norm_num : 1 ≤ 3) _)
  have hSA := h_step_hyp_46666 G hG h_step_hyp_62958
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with h_step_hyp_31898
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [h_step_hyp_31898, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((deriv_dvd_lem_16 (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (h_step_hyp_48690 j _))
    obtain ⟨-, -, h3⟩ := h_step_hyp_62958 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := h_step_hyp_62958 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := h_step_hyp_62958 (AlgebraicClosure F) (G N)
    let c : 𝓑.WittSubspaceNs16 → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.WittSubspaceNs16 → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ DegreeLe V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) h_step_hyp_25892.model (artin_galois_prop_lem_2202 h_step_hyp_25892.degree (by omega))
            (artin_galois_prop_lem_2042 (h_step_hyp_25892.basis b.1).2 (by have := b.2.isLt; have := h_step_hyp_25892.card_le_lem_162 b.1; omega))
            (h_step_hyp_27480 j) (h_step_hyp_2852 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [h_ne_zero_hyp_686 j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, h_mem_hyp_744, h_diff_on_diff_hyp_40⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, artin_galois_prop_lem_2202 h_mem_hyp_744 h_le_hyp_13026, h_diff_on_diff_hyp_40⟩
    let eqv := Fintype.equivFin (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)
    let a : Fin (Fintype.card (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.WittSubspaceNs16 ⊕ 𝓑.WittSubspaceNs16))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have h_tot_deg_le_hyp_46 : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have h_le_hyp_6160 := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := h_step_hyp_25892.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact h_tot_deg_le_hyp_46.trans h_step_hyp_18246
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β h_le_hyp_6160 ((pow_dvd_pow _ ?_).trans hdvd)
    have := artin_galois_le_lem_1642 h_step_hyp_58680 g D₀ m ideal_iff_lem_88
    rw [← hN, ← h_le_hyp_11480] at this
    omega
  exact convexMeasureDef_844 hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (h_eq_hyp_1904 j).1)
    h_step_hyp_25892.smooth h_step_hyp_27480 (fun j f => by rw [h_ne_zero_hyp_686 j]; exact h_step_hyp_24242 j f _)
    (fun j => by rw [h_ne_zero_hyp_686 j]; exact h_step_hyp_2852 j)
    (fun j => ⟨W j, (hW j).1, by rw [h_ne_zero_hyp_686 j]; exact (hW j).2.2⟩)
    (fun b => by simp only [h_ne_zero_hyp_686]; exact hβ b)

end Corollaries.Curves
