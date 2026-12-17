import Proofs.WittVector.WittMvpolyPoly67
import Proofs.WittVector.WittMvpolySubmoduleEq53

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
  aux_sym_9190.AuxNs896.AuxNs2726
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem mvpoly_mem_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → aux_sym_7932 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_416 (fun g => (C (c₀ g) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      submoduleDef_45 p _ (aux_sym_7932 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine AuxNs2726.mvpoly_eval_mem_lem_2
    (fun e : ℕ => {Q | Q ∈ submoduleDef_45 p (fun _ : Fin s => n) (aux_sym_7932 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (submoduleDef_45 p (fun _ : Fin s => n) (aux_sym_7932 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : aux_sym_7932 p →+* AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) m]
    exact AuxNs2726.aux_mem_lem_2473 _ le_rfl
  · have h := aux_sym_3570 hQ hQ'
    change Q * Q' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact AuxNs2726.aux_mem_lem_2473 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := aux_sym_5760.aux_mem_lem_2330 p (aux_sym_7932 p) (η := Fin s) (n := n) ⟨(l, 0), hn⟩
      simpa [aux_sym_3308] using h

private theorem aux_le_lem_8229 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem aux_le_lem_2286 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := aux_le_lem_8229 hS.1
  have hmono := hS.1.1
  have aux_sym_8526 : ∀ b, b ≤ G b := by
    intro b
    have h_step_8262 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at h_step_8262
    omega
  set X := G (g + (2 * g + 1)) with hX
  have h_step_40088 : g ≤ X := le_trans (by omega) (aux_sym_8526 (g + (2 * g + 1)))
  have h_step_3210 : c₂ ≤ X := h₂.trans (hmono (by omega))
  have aux_sym_8159 : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have h_step_24191 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (h_step_24191.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := aux_sym_8159.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := aux_sym_582 aux_sym_8526 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem aux_lem_22594 : AuxNs2726 := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, h_step_46992, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have h_step_33963 := hB.2.1
  have h_step_41714 := hB.2.2.1
  have h_step_34869 := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := aux_le_lem_2286 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, h_step_29319, b₀, e₀, h_step_30591⟩ := h_step_46992
  by_cases hU : Nontrivial (AuxNs2726.auxDef_642 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v aux_sym_2202 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := AuxNs2726.aux_lem_29186 𝓜 c aux_sym_2202
    exact absurd φ.domain_nontrivial hU
  obtain ⟨h_step_22685, aux_sym_10412, h_step_23845, h_step_33396⟩ := AuxNs2726.witt_coeff_eq_of_mvpoly_lem_3 𝓜 c hM hc
  set h_step_25727 := AuxNs2726.wittDef_16 𝓜 c with hTU
  set h_step_24890 := AuxNs2726.wittDef_6 𝓜 c with hcU
  set aux_sym_10320 := AdjoinRoot.root (AuxNs2726.aux_sym_7275 𝓜 c) with hθ₀
  set D := aux_sym_416 h_step_24890 h_step_25727 𝓜.dl with h_step_7547
  have hD : IsUnit D := h_step_33396.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := AuxNs2726.auxDef_642 𝓜 c))
  set u : AuxNs2726.auxDef_642 𝓜 c := ↑hD0.unit⁻¹ with h_step_37092
  have h_step_51465 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AuxNs2726.auxDef_642 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p aux_sym_10320) h_step_25727 with hx
  set y : Option (Option (Fin s)) → WittVector p (AuxNs2726.auxDef_642 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_step_1758, h_step_33933, hsub⟩ := aux_sym_5760.aux_lem_4830 p (aux_sym_7932 p) n _
      (AuxNs2726.auxDef_642 𝓜 c) y
  have hTy' : ∀ l, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y 1 (h_step_25727 l) := fun l =>
    aux_sym_5760.aux_lem_13677 (aux_sym_7932 p) n y (some (some l))
  have h_step_44211 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y 1 (WittVector.teichmuller p aux_sym_10320) :=
    aux_sym_5760.aux_lem_13677 (aux_sym_7932 p) n y (some none)
  have h_step_10235 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y 1 (WittVector.teichmuller p u) :=
    aux_sym_5760.aux_lem_13677 (aux_sym_7932 p) n y none
  have h_step_21550 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p aux_sym_10320) := by
    rw [Nat.cast_one]; exact h_step_44211
  have huy : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_step_10235
  have h_step_52055 : ∀ i, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y 1 (h_step_24890 i) := fun i => by
    have h := AuxNs2726.witt_alg_hom_lem_5 (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_17829 : ∀ l, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n x 1 (h_step_25727 l) := fun l =>
    aux_sym_5760.aux_lem_13677 (aux_sym_7932 p) n x (some l)
  have hcx : ∀ i, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n x 1 (h_step_24890 i) := fun i => by
    have h := AuxNs2726.witt_alg_hom_lem_5 (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_4018 : ∀ m : ℤ, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y g (m : WittVector p
      (AuxNs2726.auxDef_642 𝓜 c)) := fun m =>
    AuxNs2726.of_witt_lem_48 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set aux_sym_3730 := 𝓜.W.map (aux_sym_416 h_step_24890 h_step_25727) with h_step_52881
  have h_step_16 : aux_sym_3730.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_step_41714.1
  have h_step_36140 : ∀ k, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y ((2 * g + 1 : ℕ) : ℝ) (aux_sym_3730.coeff k) :=
      fun k => by
    rw [h_step_52881, Polynomial.coeff_map]
    exact AuxNs2726.of_witt_lem_48 (AuxNs2726.of_witt_mvpoly_lem_15 y h_step_24890 h_step_25727 h_step_52055 hTy' _ (h_step_41714.2
        k).1) (by omega)
  have h_step_783 : aux_sym_3730.eval h_step_22685 = 0 := by rw [h_step_52881, Polynomial.eval_map]; exact h_step_33396.2.1
  have h_step_32556 : mvpolyIdealAevalDef_2 I h_step_24890 := AuxNs2726.of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap
      (aux_sym_7932 p) (AuxNs2726.auxDef_642 𝓜 c))) hc
  obtain ⟨-, -, h_step_45439⟩ := h_step_30591 (WittVector p (AuxNs2726.auxDef_642 𝓜 c)) h_step_24890 h_step_25727 h_step_22685 aux_sym_10412 h_step_32556 h_step_33396.1
      h_step_33396.2.1 h_step_33396.2.2
  have h_step_41661 : (aux_sym_10412 e₀).coeff 0 * ((Polynomial.derivative aux_sym_3730).eval h_step_22685).coeff 0 = 1 := by
    rw [h_step_52881, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (aux_sym_10412 e₀ * mvpolyPolyEvalDef_8 h_step_24890 h_step_25727 h_step_22685 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_step_45439, WittVector.one_coeff_zero]
  have h_step_21305 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (mvpolyPolyEvalDef_8 h_step_24890 h_step_25727 h_step_22685 a').coeff 0 = (mvpolyPolyEvalDef_8 h_step_24890 h_step_25727
          (WittVector.teichmuller p aux_sym_10320) a').coeff 0 := by
    intro a'
    have e1 := AuxNs2726.eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff h_step_24890 h_step_25727 h_step_22685 a'
    have e2 := AuxNs2726.eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff h_step_24890 h_step_25727 (WittVector.teichmuller
        p aux_sym_10320) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_step_23845, WittVector.teichmuller_coeff_zero]
  have h_step_27568 : (aux_sym_10412 e₀).coeff 0 =
      u * (mvpolyPolyEvalDef_8 h_step_24890 h_step_25727 (WittVector.teichmuller p aux_sym_10320) (𝓜.el e₀)).coeff 0 := by
    rw [← h_step_21305, ← h_step_33396.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_step_51465, one_mul]
  have h_step_13405 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((aux_sym_10412 e₀).coeff 0)) := by
    rw [h_step_27568, map_mul]
    have hz := AuxNs2726.witt_coeff_lem_3 (AuxNs2726.of_witt_mvpoly_lem_12 y h_step_24890 h_step_25727 h_step_52055
        hTy' (𝓜.el e₀) (h_step_34869 e₀) h_step_21550)
    exact AuxNs2726.of_witt_lem_48 (h_step_33933 _ _ _ _ huy hz) (by omega)
  have h_step_44601 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y c₁ h_step_22685 :=
    hR₁ p (aux_sym_7932 p) _ (AuxNs2726.auxDef_642 𝓜 c) y aux_sym_3730 h_step_22685 ((aux_sym_10412 e₀).coeff 0) h_step_16 h_step_36140 h_step_783 h_step_41661
      (by rw [h_step_23845]; exact AuxNs2726.of_witt_lem_48 h_step_21550 (by omega)) h_step_13405
  set h_step_20719 : WittVector p (AuxNs2726.auxDef_642 𝓜 c) := ↑hD.unit⁻¹ with h_step_12262
  have h_step_3639 : D * h_step_20719 = 1 := hD.mul_val_inv
  have h_step_41608 : h_step_20719.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_step_51465, ← WittVector.mul_coeff_zero, h_step_3639, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (AuxNs2726.auxDef_642 𝓜 c)) := Polynomial.C D * Polynomial.X
      - 1 with hq
  have h_step_32603 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have h_step_38685 : ∀ k, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y g (q.coeff k) := by
    intro k
    have h_step_12033 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y g D := AuxNs2726.of_witt_mvpoly_lem_15 y h_step_24890 h_step_25727 h_step_52055
        hTy' _ h_step_33963.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact h_step_12033
      · simpa using h_step_4018 0
    have hB' : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_step_4018 1
      · simpa using h_step_4018 0
    exact (h_step_1758 g _ _ hA' (h_step_1758 g _ _ hB' hB').2).1
  have h_step_47055 : q.eval h_step_20719 = 0 := by simp [hq, h_step_3639]
  have h_step_39755 : u * ((Polynomial.derivative q).eval h_step_20719).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_step_51465]
  have h_step_29299 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y c₂ h_step_20719 :=
    hR₂ p (aux_sym_7932 p) _ (AuxNs2726.auxDef_642 𝓜 c) y q h_step_20719 u h_step_32603 h_step_38685 h_step_47055 h_step_39755
      (by rw [h_step_41608]; exact AuxNs2726.of_witt_lem_48 huy hg1)
          (AuxNs2726.of_witt_lem_48 huy hg1)
  have hvy : ∀ f, aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n y (c₂ + (g + g * c₁) : ℕ) (aux_sym_10412 f) := by
    intro f
    have e : aux_sym_10412 f = h_step_20719 * mvpolyPolyEvalDef_8 h_step_24890 h_step_25727 h_step_22685 (𝓜.el f) := by
      rw [← h_step_33396.2.2 f, ← mul_assoc, mul_comm h_step_20719, h_step_3639, one_mul]
    rw [e]
    exact h_step_33933 _ _ _ _ h_step_29299 (AuxNs2726.of_witt_mvpoly_lem_12 y h_step_24890 h_step_25727 h_step_52055 hTy' (𝓜.el f) (h_step_34869 f)
        h_step_44601)
  have h_step_33559 : ev (aux_sym_7932 p) _ aux_sym_10412 P ∈ aux_sym_5760.submoduleDef_114 p (aux_sym_7932 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) :
      ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ aux_sym_10412 _ g hvy ⟨P, hP, rfl⟩
  have h_step_14152 : aux_sym_5760.AuxNs4910 p (aux_sym_7932 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    AuxNs2726.witt_coeff_lem_3 (AuxNs2726.of_witt_mvpoly_lem_15 x h_step_24890 h_step_25727 hcx h_step_17829 _ h_step_33963.1)
  have aux_sym_446 := aux_sym_5760.aux_lem_5013 p (aux_sym_7932 p) n (Option (Fin s)) (AuxNs2726.auxDef_642 𝓜 c) x
      (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_step_51465 h_step_14152 _ h_step_33559
  set ω : Fin 𝓜.W.natDegree → AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) := fun k =>
    aux_sym_416 (fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have h_step_30525 : ∀ k, ω k ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine aux_sym_6919.2 fun d hd => (aux_sym_6919.1 (mvpoly_mem_of_prime_lem_6 hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_step_41714.2 k).1) hq'
  have h_step_34733 : ∀ k : ℕ, ev (aux_sym_7932 p) _ h_step_25727 (aux_sym_416
      (fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n))
        (fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
            aux_sym_416 (AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.coeffDef_18 c)
                (AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.primeDef_107 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, AuxNs2726.of_mvpoly_lem_168]
    have e1 : ((ev (aux_sym_7932 p)
        (fun _ : Fin s => n) h_step_25727 : AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) →+* AuxNs2726.auxDef_642 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) =
            AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.coeffDef_18 c := by
      funext i; simp [AuxNs2726.coeffDef_18, AuxNs2726.alg_hom_eq_lem_351]
    have e2 : ((ev (aux_sym_7932 p)
        (fun _ : Fin s => n) h_step_25727 : AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) →+* AuxNs2726.auxDef_642 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) =
            AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.primeDef_107 p s := by
      funext l
      simp [ev, h_step_25727, AuxNs2726.wittDef_16, AuxNs2726.primeDef_107]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : aux_sym_10320 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (aux_sym_7932 p) _ h_step_25727 (ω k) * aux_sym_10320 ^ (k : ℕ) := by
    have h0 := AuxNs2726.aux_eq_zero_lem_378 𝓜 c
    rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_step_34733]
    rw [← Finset.sum_range
        (fun k => aux_sym_416 (AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.coeffDef_18 c)
            (AuxNs2726.ringHomAlgHomDef_47 𝓜 c ∘ AuxNs2726.primeDef_107 p s)
      (𝓜.W.coeff k) * aux_sym_10320 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_step_25880⟩ := AuxNs2726.mem_of_witt_prime_lem ω h_step_30525 hθ aux_sym_446
  refine ⟨A, fun j => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v aux_sym_2202 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := AuxNs2726.of_ring_hom_lem_198 (algebraMap (aux_sym_7932 p) S)
  obtain ⟨φ, hφ, h_step_30648⟩ := AuxNs2726.aux_lem_29186 𝓜 c aux_sym_2202
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g) with h_step_13127
  have hf : ∀ k, φ (algebraMap (aux_sym_7932 p) (AuxNs2726.auxDef_642 𝓜 c) k) = algebraMap (aux_sym_7932 p) S k :=
      fun k => by
    rw [← AuxNs2726.alg_hom_eq_lem_351, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ h_step_24890 = cS := by
    funext g; ext j; simp [h_step_24890, AuxNs2726.wittDef_6, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_step_25727 = T := by
    funext i; ext j; simp [h_step_25727, AuxNs2726.wittDef_16, WittVector.map_coeff, hφ]
  have hS2 := AuxNs2726.of_ring_hom_lem_58 𝓜 (WittVector.map φ) h_step_33396
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ h_step_22685 = Θ := by
    refine AuxNs2726.eq_of_witt_poly_lem (𝓜.W.map (aux_sym_416 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact aux_sym_2202.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_step_23845, h_step_30648]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_step_18985 : mvpolyIdealAevalDef_2 I cS := AuxNs2726.of_mvpoly_ideal_lem_41 (WittVector.map
          (algebraMap (aux_sym_7932 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_step_18985 aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2).1).map
        WittVector.constantCoeff
  have aux_sym_6589 : (fun f => WittVector.map φ (aux_sym_10412 f)) = v := by
    funext f
    apply aux_sym_2202.1.mul_left_cancel
    rw [aux_sym_2202.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (aux_sym_416 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, h_step_7547, AuxNs2726.of_mvpoly_lem_168, hP', hC]
  have key := congrArg φ h_step_25880
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_step_30648, ← AuxNs2726.aux_lem_7174 φ hf aux_sym_10412 P, aux_sym_6589] at key
  simp only [← AuxNs2726.aux_lem_7174 φ hf h_step_25727, show
      (fun l => WittVector.map φ (h_step_25727 l)) = T from hC] at key
  exact key

end aux_sym_4781.aux_sym_9190.AuxNs896
