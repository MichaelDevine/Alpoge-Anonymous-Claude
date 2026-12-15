import Proofs.WittSubspace.WittSubspaceReductionNsWittWittEq202Part2
import Proofs.WittSubspace.WittSubspaceNs626WittSubspaceEqPart2

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
  PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceReductionNs
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem tot_deg_mem_of_mvpoly_poly_lem_26 {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → AlgClosureLoc6 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_56 (fun g => (C (c₀ g) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine WittSubspaceReductionNs.tot_deg_mem_of_mvpoly_poly_lem_14
    (fun e : ℕ => {Q | Q ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) (AlgClosureLoc6 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (IsSubmoduleAbsLePred p (fun _ : Fin s => n) (AlgClosureLoc6 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : AlgClosureLoc6 p →+* CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) m]
    exact WittSubspaceReductionNs.supp_coeff_sum_mem_lem_50 _ le_rfl
  · have h := witt_subspace_mem_lem_190 hQ hQ'
    change Q * Q' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact WittSubspaceReductionNs.supp_coeff_sum_mem_lem_50 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := WittSubspaceNs626.supp_coeff_le_lem_12 p (AlgClosureLoc6 p) (η := Fin s) (n := n) ⟨(l, 0), hn⟩
      simpa [val_iff_lem_160] using h

private theorem combinatorics_graph_le_lem_2402 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem witt_subspace_le_lem_276 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := combinatorics_graph_le_lem_2402 hS.1
  have hmono := hS.1.1
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := by
    intro b
    have h_norm_lt_hyp_10 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h_norm_lt_hyp_10
    omega
  set X := G (g + (2 * g + 1)) with hX
  have h_le_hyp_11190 : g ≤ X := le_trans (by omega) (coreArithmeticDef_2274 (g + (2 * g + 1)))
  have h_le_hyp_910 : c₂ ≤ X := h₂.trans (hmono (by omega))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have h_le_hyp_6742 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (h_le_hyp_6742.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := matrix_linear_eq_of_mvpoly_poly_lem_444.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := core_arithmetic_le_lem_262 coreArithmeticDef_2274 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem witt_subspace_eq_lem_2424 : WittSubspaceReductionNs := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, h_eq_hyp_8192, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h_eq_hyp_5896 := hB.2.1
  have h_mem_hyp_3230 := hB.2.2.1
  have h_eq_hyp_6066 := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := witt_subspace_le_lem_276 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, h_ne_zero_hyp_1068, b₀, e₀, h_mem_hyp_2362⟩ := h_eq_hyp_8192
  by_cases hU : Nontrivial (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v matrix_linear_exists_lem_288 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := WittSubspaceReductionNs.coeff_eq_of_witt_lem_94 𝓜 c matrix_linear_exists_lem_288
    exact absurd φ.domain_nontrivial hU
  obtain ⟨h_witt_hyp_6, artinGaloisDef_1546, h_le_hyp_6660, h_step_hyp_37816⟩ := WittSubspaceReductionNs.witt_coeff_exists_of_mvpoly_poly_lem_2 𝓜 c hM hc
  set h_step_hyp_29110 := WittSubspaceReductionNs.wittDef_58 𝓜 c with hTU
  set h_le_hyp_6934 := WittSubspaceReductionNs.wittDef_34 𝓜 c with hcU
  set val_fld_6330 := AdjoinRoot.root (WittSubspaceReductionNs.polyDef_98 𝓜 c) with hθ₀
  set D := mvpolyPolyDef_56 h_le_hyp_6934 h_step_hyp_29110 𝓜.dl with h_step_hyp_8568
  have hD : IsUnit D := h_step_hyp_37816.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c))
  set u : WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c := ↑hD0.unit⁻¹ with h_step_hyp_42056
  have h_coeff_hyp_80 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p val_fld_6330) h_step_hyp_29110 with hx
  set y : Option (Option (Fin s)) → WittVector p (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_step_hyp_2036, h_step_hyp_38430, hsub⟩ := WittSubspaceNs626.witt_subspace_eq_lem_476 p (AlgClosureLoc6 p) n _
      (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) y
  have hTy' : ∀ l, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y 1 (h_step_hyp_29110 l) := fun l =>
    WittSubspaceNs626.witt_eq_lem_114 (AlgClosureLoc6 p) n y (some (some l))
  have h_step_hyp_49972 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y 1 (WittVector.teichmuller p val_fld_6330) :=
    WittSubspaceNs626.witt_eq_lem_114 (AlgClosureLoc6 p) n y (some none)
  have h_step_hyp_11638 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y 1 (WittVector.teichmuller p u) :=
    WittSubspaceNs626.witt_eq_lem_114 (AlgClosureLoc6 p) n y none
  have h_step_hyp_24312 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p val_fld_6330) := by
    rw [Nat.cast_one]; exact h_step_hyp_49972
  have huy : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_step_hyp_11638
  have h_mem_hyp_4048 : ∀ i, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y 1 (h_le_hyp_6934 i) := fun i => by
    have h := WittSubspaceReductionNs.witt_prop_lem_16 (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_hyp_20156 : ∀ l, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n x 1 (h_step_hyp_29110 l) := fun l =>
    WittSubspaceNs626.witt_eq_lem_114 (AlgClosureLoc6 p) n x (some l)
  have hcx : ∀ i, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n x 1 (h_le_hyp_6934 i) := fun i => by
    have h := WittSubspaceReductionNs.witt_prop_lem_16 (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_hyp_4572 : ∀ m : ℤ, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y g (m : WittVector p
      (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c)) := fun m =>
    WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set ArtinGaloisNs1126 := 𝓜.W.map (mvpolyPolyDef_56 h_le_hyp_6934 h_step_hyp_29110) with h_step_hyp_59764
  have h_tot_deg_le_hyp : ArtinGaloisNs1126.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_mem_hyp_3230.1
  have h_step_hyp_40920 : ∀ k, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y ((2 * g + 1 : ℕ) : ℝ) (ArtinGaloisNs1126.coeff k) :=
      fun k => by
    rw [h_step_hyp_59764, Polynomial.coeff_map]
    exact WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 (WittSubspaceReductionNs.witt_subspace_prop_of_witt_mvpoly_lem_52 y h_le_hyp_6934 h_step_hyp_29110 h_mem_hyp_4048 hTy' _ (h_mem_hyp_3230.2
        k).1) (by omega)
  have h_step_hyp_946 : ArtinGaloisNs1126.eval h_witt_hyp_6 = 0 := by rw [h_step_hyp_59764, Polynomial.eval_map]; exact h_step_hyp_37816.2.1
  have h_exists_hyp_278 : IsMvpolyPolyPropPred66 I h_le_hyp_6934 := WittSubspaceReductionNs.witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map (algebraMap
      (AlgClosureLoc6 p) (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c))) hc
  obtain ⟨-, -, h_eq_hyp_7886⟩ := h_mem_hyp_2362 (WittVector p (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c)) h_le_hyp_6934 h_step_hyp_29110 h_witt_hyp_6 artinGaloisDef_1546 h_exists_hyp_278 h_step_hyp_37816.1
      h_step_hyp_37816.2.1 h_step_hyp_37816.2.2
  have h_mem_hyp_3224 : (artinGaloisDef_1546 e₀).coeff 0 * ((Polynomial.derivative ArtinGaloisNs1126).eval h_witt_hyp_6).coeff 0 = 1 := by
    rw [h_step_hyp_59764, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (artinGaloisDef_1546 e₀ * mvpolyPolyDef_1012 h_le_hyp_6934 h_step_hyp_29110 h_witt_hyp_6 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_eq_hyp_7886, WittVector.one_coeff_zero]
  have h_step_hyp_24042 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (mvpolyPolyDef_1012 h_le_hyp_6934 h_step_hyp_29110 h_witt_hyp_6 a').coeff 0 = (mvpolyPolyDef_1012 h_le_hyp_6934 h_step_hyp_29110
          (WittVector.teichmuller p val_fld_6330) a').coeff 0 := by
    intro a'
    have e1 := WittSubspaceReductionNs.poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff h_le_hyp_6934 h_step_hyp_29110 h_witt_hyp_6 a'
    have e2 := WittSubspaceReductionNs.poly_deriv_eq_of_mvpoly_lem_32 WittVector.constantCoeff h_le_hyp_6934 h_step_hyp_29110 (WittVector.teichmuller
        p val_fld_6330) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_le_hyp_6660, WittVector.teichmuller_coeff_zero]
  have h_coeff_eq_hyp_32 : (artinGaloisDef_1546 e₀).coeff 0 =
      u * (mvpolyPolyDef_1012 h_le_hyp_6934 h_step_hyp_29110 (WittVector.teichmuller p val_fld_6330) (𝓜.el e₀)).coeff 0 := by
    rw [← h_step_hyp_24042, ← h_step_hyp_37816.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_coeff_hyp_80, one_mul]
  have h_step_hyp_15174 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((artinGaloisDef_1546 e₀).coeff 0)) := by
    rw [h_coeff_eq_hyp_32, map_mul]
    have hz := WittSubspaceReductionNs.witt_teichmuller_coeff_prop_lem_2 (WittSubspaceReductionNs.witt_subspace_prop_of_witt_mvpoly_lem_44 y h_le_hyp_6934 h_step_hyp_29110 h_mem_hyp_4048
        hTy' (𝓜.el e₀) (h_eq_hyp_6066 e₀) h_step_hyp_24312)
    exact WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 (h_step_hyp_38430 _ _ _ _ huy hz) (by omega)
  have h_step_hyp_50390 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y c₁ h_witt_hyp_6 :=
    hR₁ p (AlgClosureLoc6 p) _ (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) y ArtinGaloisNs1126 h_witt_hyp_6 ((artinGaloisDef_1546 e₀).coeff 0) h_tot_deg_le_hyp h_step_hyp_40920 h_step_hyp_946 h_mem_hyp_3224
      (by rw [h_le_hyp_6660]; exact WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 h_step_hyp_24312 (by omega)) h_step_hyp_15174
  set h_witt_hyp_4 : WittVector p (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) := ↑hD.unit⁻¹ with h_mem_hyp_990
  have h_eq_hyp_594 : D * h_witt_hyp_4 = 1 := hD.mul_val_inv
  have h_coeff_hyp_70 : h_witt_hyp_4.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_coeff_hyp_80, ← WittVector.mul_coeff_zero, h_eq_hyp_594, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c)) := Polynomial.C D * Polynomial.X
      - 1 with hq
  have h_nat_deg_hyp_38 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have h_coeff_hyp_64 : ∀ k, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y g (q.coeff k) := by
    intro k
    have h_step_hyp_13630 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y g D := WittSubspaceReductionNs.witt_subspace_prop_of_witt_mvpoly_lem_52 y h_le_hyp_6934 h_step_hyp_29110 h_mem_hyp_4048
        hTy' _ h_eq_hyp_5896.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact h_step_hyp_13630
      · simpa using h_step_hyp_4572 0
    have hB' : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_step_hyp_4572 1
      · simpa using h_step_hyp_4572 0
    exact (h_step_hyp_2036 g _ _ hA' (h_step_hyp_2036 g _ _ hB' hB').2).1
  have h_step_hyp_53152 : q.eval h_witt_hyp_4 = 0 := by simp [hq, h_eq_hyp_594]
  have h_step_hyp_45026 : u * ((Polynomial.derivative q).eval h_witt_hyp_4).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_coeff_hyp_80]
  have h_step_hyp_33252 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y c₂ h_witt_hyp_4 :=
    hR₂ p (AlgClosureLoc6 p) _ (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) y q h_witt_hyp_4 u h_nat_deg_hyp_38 h_coeff_hyp_64 h_step_hyp_53152 h_step_hyp_45026
      (by rw [h_coeff_hyp_70]; exact WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 huy hg1)
          (WittSubspaceReductionNs.witt_subspace_prop_of_witt_lem_82 huy hg1)
  have hvy : ∀ f, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n y (c₂ + (g + g * c₁) : ℕ) (artinGaloisDef_1546 f) := by
    intro f
    have e : artinGaloisDef_1546 f = h_witt_hyp_4 * mvpolyPolyDef_1012 h_le_hyp_6934 h_step_hyp_29110 h_witt_hyp_6 (𝓜.el f) := by
      rw [← h_step_hyp_37816.2.2 f, ← mul_assoc, mul_comm h_witt_hyp_4, h_eq_hyp_594, one_mul]
    rw [e]
    exact h_step_hyp_38430 _ _ _ _ h_step_hyp_33252 (WittSubspaceReductionNs.witt_subspace_prop_of_witt_mvpoly_lem_44 y h_le_hyp_6934 h_step_hyp_29110 h_mem_hyp_4048 hTy' (𝓜.el f) (h_eq_hyp_6066 f)
        h_step_hyp_50390)
  have h_step_hyp_38010 : ev (AlgClosureLoc6 p) _ artinGaloisDef_1546 P ∈ WittSubspaceNs626.wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) :
      ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ artinGaloisDef_1546 _ g hvy ⟨P, hP, rfl⟩
  have h_coeff_ne_zero_hyp_14 : WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    WittSubspaceReductionNs.witt_teichmuller_coeff_prop_lem_2 (WittSubspaceReductionNs.witt_subspace_prop_of_witt_mvpoly_lem_52 x h_le_hyp_6934 h_step_hyp_29110 hcx h_step_hyp_20156 _ h_eq_hyp_5896.1)
  have polynomial_rings_eq_lem_148 := WittSubspaceNs626.witt_subspace_eq_lem_498 p (AlgClosureLoc6 p) n (Option (Fin s)) (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) x
      (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_coeff_hyp_80 h_coeff_ne_zero_hyp_14 _ h_step_hyp_38010
  set ω : Fin 𝓜.W.natDegree → CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Fin s => n) := fun k =>
    mvpolyPolyDef_56 (fun g => (C ((c g).coeff 0) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have h_mem_hyp_2344 : ∀ k, ω k ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 (tot_deg_mem_of_mvpoly_poly_lem_26 hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_mem_hyp_3230.2 k).1) hq'
  have h_step_hyp_39304 : ∀ k : ℕ, ev (AlgClosureLoc6 p) _ h_step_hyp_29110 (mvpolyPolyDef_56
      (fun g => (C ((c g).coeff 0) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n))
        (fun l => (X ⟨(l, 0), hn⟩ : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
            mvpolyPolyDef_56 (WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeCoeffDef_4 c)
                (WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeDef_166 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, WittSubspaceReductionNs.deriv_sum_eq_of_mvpoly_poly_lem_70]
    have e1 : ((ev (AlgClosureLoc6 p)
        (fun _ : Fin s => n) h_step_hyp_29110 : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Fin s => n) →+* WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)) =
            WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeCoeffDef_4 c := by
      funext i; simp [WittSubspaceReductionNs.primeCoeffDef_4, WittSubspaceReductionNs.witt_subspace_eq_lem_3040]
    have e2 : ((ev (AlgClosureLoc6 p)
        (fun _ : Fin s => n) h_step_hyp_29110 : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Fin s => n) →+* WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)) =
            WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeDef_166 p s := by
      funext l
      simp [ev, h_step_hyp_29110, WittSubspaceReductionNs.wittDef_58, WittSubspaceReductionNs.primeDef_166]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : val_fld_6330 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (AlgClosureLoc6 p) _ h_step_hyp_29110 (ω k) * val_fld_6330 ^ (k : ℕ) := by
    have h0 := WittSubspaceReductionNs.witt_subspace_eq_zero_lem_64 𝓜 c
    rw [mvpolyPolyDef_1012, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_step_hyp_39304]
    rw [← Finset.sum_range
        (fun k => mvpolyPolyDef_56 (WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeCoeffDef_4 c)
            (WittSubspaceReductionNs.wittDef_60 𝓜 c ∘ WittSubspaceReductionNs.primeDef_166 p s)
      (𝓜.W.coeff k) * val_fld_6330 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_sum_mem_hyp_72⟩ := WittSubspaceReductionNs.witt_subspace_mem_of_witt_teichmuller_lem ω h_mem_hyp_2344 hθ polynomial_rings_eq_lem_148
  refine ⟨A, fun j => supp_iff_lem_50.2 fun d hd => (supp_iff_lem_50.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v matrix_linear_exists_lem_288 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := WittSubspaceReductionNs.witt_subspace_prop_lem_912 (algebraMap (AlgClosureLoc6 p) S)
  obtain ⟨φ, hφ, h_step_hyp_34778⟩ := WittSubspaceReductionNs.coeff_eq_of_witt_lem_94 𝓜 c matrix_linear_exists_lem_288
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g) with h_mem_hyp_1054
  have hf : ∀ k, φ (algebraMap (AlgClosureLoc6 p) (WittSubspaceReductionNs.WittSubspaceStruct16 𝓜 c) k) = algebraMap (AlgClosureLoc6 p) S k :=
      fun k => by
    rw [← WittSubspaceReductionNs.witt_subspace_eq_lem_3040, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ h_le_hyp_6934 = cS := by
    funext g; ext j; simp [h_le_hyp_6934, WittSubspaceReductionNs.wittDef_34, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_step_hyp_29110 = T := by
    funext i; ext j; simp [h_step_hyp_29110, WittSubspaceReductionNs.wittDef_58, WittVector.map_coeff, hφ]
  have hS2 := WittSubspaceReductionNs.polynomial_rings_prop_lem_524 𝓜 (WittVector.map φ) h_step_hyp_37816
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ h_witt_hyp_6 = Θ := by
    refine WittSubspaceReductionNs.polynomial_rings_eq_of_witt_poly_lem (𝓜.W.map (mvpolyPolyDef_56 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact matrix_linear_exists_lem_288.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_le_hyp_6660, h_step_hyp_34778]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_mem_hyp_1532 : IsMvpolyPolyPropPred66 I cS := WittSubspaceReductionNs.witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map
          (algebraMap (AlgClosureLoc6 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_mem_hyp_1532 matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2).1).map
        WittVector.constantCoeff
  have core_arithmetic_eq_lem_15176 : (fun f => WittVector.map φ (artinGaloisDef_1546 f)) = v := by
    funext f
    apply matrix_linear_exists_lem_288.1.mul_left_cancel
    rw [matrix_linear_exists_lem_288.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (mvpolyPolyDef_56 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, h_step_hyp_8568, WittSubspaceReductionNs.deriv_sum_eq_of_mvpoly_poly_lem_70, hP', hC]
  have key := congrArg φ h_sum_mem_hyp_72
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_step_hyp_34778, ← WittSubspaceReductionNs.witt_subspace_eq_lem_746 φ hf artinGaloisDef_1546 P, core_arithmetic_eq_lem_15176] at key
  simp only [← WittSubspaceReductionNs.witt_subspace_eq_lem_746 φ hf h_step_hyp_29110, show
      (fun l => WittVector.map φ (h_step_hyp_29110 l)) = T from hC] at key
  exact key

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
