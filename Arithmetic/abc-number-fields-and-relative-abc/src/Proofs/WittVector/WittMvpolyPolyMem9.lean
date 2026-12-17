import Proofs.WittVector.WittMvpolyPoly81
import Proofs.WittVector.WittMvpolyPolyEq44

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs272
  aux_sym_5167.V.AuxNs391.AuxNs2726
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem mvpoly_mem_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → aux_sym_7932 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_636 (fun g => (C (c₀ g) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      submoduleDef_45 p _ (aux_sym_7932 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine mvpoly_eval_mem_lem_2
    (fun e : ℕ => {Q | Q ∈ submoduleDef_45 p (fun _ : Fin s => n) (aux_sym_7932 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (submoduleDef_45 p (fun _ : Fin s => n) (aux_sym_7932 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : aux_sym_7932 p →+* AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) m]
    exact aux_mem_lem_2473 _ le_rfl
  · have h := aux_sym_3570 hQ hQ'
    change Q * Q' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact aux_mem_lem_2473 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := aux_sym_280.aux_mem_lem_2330 p (aux_sym_7932 p) n (η := Fin s) ⟨(l, 0), hn⟩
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
  by_cases hU : Nontrivial (auxDef_642 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v aux_sym_2202 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := aux_lem_29186 𝓜 c aux_sym_2202
    exact absurd φ.domain_nontrivial hU
  obtain ⟨h_step_22685, aux_sym_10412, h_step_23845, h_step_33396⟩ := witt_coeff_eq_of_mvpoly_lem_3 𝓜 c hM hc
  set h_step_25727 := wittDef_16 𝓜 c with hTU
  set h_step_24890 := wittDef_6 𝓜 c with hcU
  set aux_sym_10320 := AdjoinRoot.root (aux_sym_7275 𝓜 c) with hθ₀
  set D := aux_sym_636 h_step_24890 h_step_25727 𝓜.dl with h_step_7547
  have hD : IsUnit D := h_step_33396.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := auxDef_642 𝓜 c))
  set u : auxDef_642 𝓜 c := ↑hD0.unit⁻¹ with h_step_37092
  have h_step_51465 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (auxDef_642 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p aux_sym_10320) h_step_25727 with hx
  set y : Option (Option (Fin s)) → WittVector p (auxDef_642 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, h_step_1758, h_step_33933, hsub⟩ := aux_sym_280.aux_sym_10562 p (aux_sym_7932 p) n _ (auxDef_642 𝓜 c) y
  have hTy' : ∀ l, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y 1 (h_step_25727 l) := fun l =>
    aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n y (some (some l))
  have h_step_44211 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y 1 (WittVector.teichmuller p aux_sym_10320) :=
    aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n y (some none)
  have h_step_10235 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y 1 (WittVector.teichmuller p u) :=
    aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n y none
  have h_step_21550 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p aux_sym_10320) := by
    rw [Nat.cast_one]; exact h_step_44211
  have huy : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact h_step_10235
  have h_step_52055 : ∀ i, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y 1 (h_step_24890 i) := fun i => by
    have h := witt_alg_hom_lem_5 (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_17829 : ∀ l, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n x 1 (h_step_25727 l) := fun l =>
    aux_sym_280.aux_lem_29231 p (aux_sym_7932 p) n x (some l)
  have hcx : ∀ i, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n x 1 (h_step_24890 i) := fun i => by
    have h := witt_alg_hom_lem_5 (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have h_step_4018 : ∀ m : ℤ, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y g (m : WittVector p (auxDef_642 𝓜 c)) := fun m =>
    of_witt_lem_48 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set aux_sym_3730 := 𝓜.W.map (aux_sym_636 h_step_24890 h_step_25727) with h_step_52881
  have h_step_16 : aux_sym_3730.natDegree ≤ g := Polynomial.natDegree_map_le.trans h_step_41714.1
  have h_step_36140 : ∀ k, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((2 * g + 1 : ℕ) : ℝ) (aux_sym_3730.coeff k) := fun k => by
    rw [h_step_52881, Polynomial.coeff_map]
    exact of_witt_lem_48 (of_witt_mvpoly_lem_15 y h_step_24890 h_step_25727 h_step_52055 hTy' _ (h_step_41714.2 k).1) (by omega)
  have h_step_783 : aux_sym_3730.eval h_step_22685 = 0 := by rw [h_step_52881, Polynomial.eval_map]; exact h_step_33396.2.1
  have h_step_32556 : AuxNs1139 I h_step_24890 := of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) (auxDef_642 𝓜 c))) hc
  obtain ⟨-, -, h_step_45439⟩ := h_step_30591 (WittVector p (auxDef_642 𝓜 c)) h_step_24890 h_step_25727 h_step_22685 aux_sym_10412 h_step_32556 h_step_33396.1 h_step_33396.2.1 h_step_33396.2.2
  have h_step_41661 : (aux_sym_10412 e₀).coeff 0 * ((Polynomial.derivative aux_sym_3730).eval h_step_22685).coeff 0 = 1 := by
    rw [h_step_52881, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (aux_sym_10412 e₀ * mvpolyPolyEvalDef_14 h_step_24890 h_step_25727 h_step_22685 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [h_step_45439, WittVector.one_coeff_zero]
  have h_step_21305 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (mvpolyPolyEvalDef_14 h_step_24890 h_step_25727 h_step_22685 a').coeff 0 = (mvpolyPolyEvalDef_14 h_step_24890 h_step_25727
          (WittVector.teichmuller p aux_sym_10320) a').coeff 0 := by
    intro a'
    have e1 := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff h_step_24890 h_step_25727 h_step_22685 a'
    have e2 := eq_of_mvpoly_poly_lem_26 WittVector.constantCoeff h_step_24890 h_step_25727 (WittVector.teichmuller p aux_sym_10320) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, h_step_23845, WittVector.teichmuller_coeff_zero]
  have h_step_27568 : (aux_sym_10412 e₀).coeff 0 =
      u * (mvpolyPolyEvalDef_14 h_step_24890 h_step_25727 (WittVector.teichmuller p aux_sym_10320) (𝓜.el e₀)).coeff 0 := by
    rw [← h_step_21305, ← h_step_33396.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, h_step_51465, one_mul]
  have h_step_13405 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((aux_sym_10412 e₀).coeff 0)) := by
    rw [h_step_27568, map_mul]
    have hz := witt_coeff_lem_3 (of_witt_mvpoly_lem_12 y h_step_24890 h_step_25727 h_step_52055 hTy' (𝓜.el e₀) (h_step_34869 e₀) h_step_21550)
    exact of_witt_lem_48 (h_step_33933 _ _ _ _ huy hz) (by omega)
  have h_step_44601 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y c₁ h_step_22685 :=
    hR₁ p (aux_sym_7932 p) _ (auxDef_642 𝓜 c) y aux_sym_3730 h_step_22685 ((aux_sym_10412 e₀).coeff 0) h_step_16 h_step_36140 h_step_783 h_step_41661
      (by rw [h_step_23845]; exact of_witt_lem_48 h_step_21550 (by omega)) h_step_13405
  set h_step_20719 : WittVector p (auxDef_642 𝓜 c) := ↑hD.unit⁻¹ with h_step_12262
  have h_step_3639 : D * h_step_20719 = 1 := hD.mul_val_inv
  have h_step_41608 : h_step_20719.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [h_step_51465, ← WittVector.mul_coeff_zero, h_step_3639, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (auxDef_642 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have h_step_32603 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have h_step_38685 : ∀ k, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y g (q.coeff k) := by
    intro k
    have h_step_12033 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y g D := of_witt_mvpoly_lem_15 y h_step_24890 h_step_25727 h_step_52055 hTy' _ h_step_33963.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact h_step_12033
      · simpa using h_step_4018 0
    have hB' : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using h_step_4018 1
      · simpa using h_step_4018 0
    exact (h_step_1758 g _ _ hA' (h_step_1758 g _ _ hB' hB').2).1
  have h_step_47055 : q.eval h_step_20719 = 0 := by simp [hq, h_step_3639]
  have h_step_39755 : u * ((Polynomial.derivative q).eval h_step_20719).coeff 0 = 1 := by
    simp [hq, mul_comm u, h_step_51465]
  have h_step_29299 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y c₂ h_step_20719 :=
    hR₂ p (aux_sym_7932 p) _ (auxDef_642 𝓜 c) y q h_step_20719 u h_step_32603 h_step_38685 h_step_47055 h_step_39755
      (by rw [h_step_41608]; exact of_witt_lem_48 huy hg1) (of_witt_lem_48 huy hg1)
  have hvy : ∀ f, aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n y (c₂ + (g + g * c₁) : ℕ) (aux_sym_10412 f) := by
    intro f
    have e : aux_sym_10412 f = h_step_20719 * mvpolyPolyEvalDef_14 h_step_24890 h_step_25727 h_step_22685 (𝓜.el f) := by
      rw [← h_step_33396.2.2 f, ← mul_assoc, mul_comm h_step_20719, h_step_3639, one_mul]
    rw [e]
    exact h_step_33933 _ _ _ _ h_step_29299 (of_witt_mvpoly_lem_12 y h_step_24890 h_step_25727 h_step_52055 hTy' (𝓜.el f) (h_step_34869 f) h_step_44601)
  have h_step_33559 : ev (aux_sym_7932 p) _ aux_sym_10412 P ∈ aux_sym_280.submoduleDef_114 p (aux_sym_7932 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ aux_sym_10412 _ g hvy ⟨P, hP, rfl⟩
  have h_step_14152 : aux_sym_280.AuxNs1362 p (aux_sym_7932 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    witt_coeff_lem_3 (of_witt_mvpoly_lem_15 x h_step_24890 h_step_25727 hcx h_step_17829 _ h_step_33963.1)
  have aux_sym_446 := aux_sym_280.aux_lem_5013 p (aux_sym_7932 p) n (Option (Fin s)) (auxDef_642 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn h_step_51465 h_step_14152 _ h_step_33559
  set ω : Fin 𝓜.W.natDegree → AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) := fun k =>
    aux_sym_636 (fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have h_step_30525 : ∀ k, ω k ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine aux_sym_6919.2 fun d hd => (aux_sym_6919.1 (mvpoly_mem_of_prime_lem_6 hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h_step_41714.2 k).1) hq'
  have h_step_34733 : ∀ k : ℕ, ev (aux_sym_7932 p) _ h_step_25727 (aux_sym_636
      (fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        aux_sym_636 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, of_mvpoly_lem_168]
    have e1 : ((ev (aux_sym_7932 p) (fun _ : Fin s => n) h_step_25727 : AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) →+* auxDef_642 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) = ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c := by
      funext i; simp [coeffDef_18, alg_hom_eq_lem_351]
    have e2 : ((ev (aux_sym_7932 p) (fun _ : Fin s => n) h_step_25727 : AuxStruct4 (aux_sym_7932 p) (fun _ : Fin s => n) →+* auxDef_642 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : AuxStruct4 (aux_sym_7932 p) fun _ : Fin s => n)) = ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s := by
      funext l
      simp [ev, h_step_25727, wittDef_16, primeDef_107]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : aux_sym_10320 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (aux_sym_7932 p) _ h_step_25727 (ω k) * aux_sym_10320 ^ (k : ℕ) := by
    have h0 := aux_eq_zero_lem_378 𝓜 c
    rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, h_step_34733]
    rw [← Finset.sum_range (fun k => aux_sym_636 (ringHomAlgHomDef_47 𝓜 c ∘ coeffDef_18 c) (ringHomAlgHomDef_47 𝓜 c ∘ primeDef_107 p s)
      (𝓜.W.coeff k) * aux_sym_10320 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, h_step_25880⟩ := mem_of_witt_prime_lem ω h_step_30525 hθ aux_sym_446
  refine ⟨A, fun j => aux_sym_6919.2 fun d hd => (aux_sym_6919.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v aux_sym_2202 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := of_ring_hom_lem_198 (algebraMap (aux_sym_7932 p) S)
  obtain ⟨φ, hφ, h_step_30648⟩ := aux_lem_29186 𝓜 c aux_sym_2202
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g) with h_step_13127
  have hf : ∀ k, φ (algebraMap (aux_sym_7932 p) (auxDef_642 𝓜 c) k) = algebraMap (aux_sym_7932 p) S k := fun k => by
    rw [← alg_hom_eq_lem_351, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ h_step_24890 = cS := by
    funext g; ext j; simp [h_step_24890, wittDef_6, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ h_step_25727 = T := by
    funext i; ext j; simp [h_step_25727, wittDef_16, WittVector.map_coeff, hφ]
  have hS2 := of_ring_hom_lem_58 𝓜 (WittVector.map φ) h_step_33396
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ h_step_22685 = Θ := by
    refine eq_of_witt_poly_lem (𝓜.W.map (aux_sym_636 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact aux_sym_2202.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, h_step_23845, h_step_30648]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h_step_18985 : AuxNs1139 I cS := of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v h_step_18985 aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2).1).map
        WittVector.constantCoeff
  have aux_sym_6589 : (fun f => WittVector.map φ (aux_sym_10412 f)) = v := by
    funext f
    apply aux_sym_2202.1.mul_left_cancel
    rw [aux_sym_2202.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (aux_sym_636 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, h_step_7547, of_mvpoly_lem_168, hP', hC]
  have key := congrArg φ h_step_25880
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', h_step_30648, ← aux_lem_7174 φ hf aux_sym_10412 P, aux_sym_6589] at key
  simp only [← aux_lem_7174 φ hf h_step_25727, show (fun l => WittVector.map φ (h_step_25727 l)) = T from hC] at key
  exact key

end aux_sym_5167.V.AuxNs391

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs391.AuxNs2998
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs2998
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ Unit)
  (c : γ → WittVector p (aux_sym_7932 p)) (n : ℕ) (hn : 0 < n)

private theorem aux_lem_5166 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    Fact (Irreducible (mvpolyPolyDef_14 (aux_sym_7932 p) s n (polyDef_45 𝓜 c) hn i)) :=
  ⟨of_mvpoly_poly_lem_32 (aux_sym_7932 p) s n (poly_lem_176 𝓜 c) hn i⟩

private abbrev auxDef_6313 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) : Type :=
  AdjoinRoot (mvpolyPolyDef_14 (aux_sym_7932 p) s n (polyDef_45 𝓜 c) hn i)

private def algHomDef_236 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    auxDef_1515 (aux_sym_7932 p) s n →ₐ[aux_sym_7932 p] auxDef_6313 𝓜 c n hn i :=
  ((Algebra.ofId (localizationDef_11 (aux_sym_7932 p) s n) (auxDef_6313 𝓜 c n hn i)).restrictScalars (aux_sym_7932 p)).comp
    (IsScalarTower.toAlgHom (aux_sym_7932 p) (auxDef_1515 (aux_sym_7932 p) s n) (localizationDef_11 (aux_sym_7932 p) s n))

private def wittDef_2 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    aux_sym_3628 p (Fin s) (auxDef_6313 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then algHomDef_236 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem aux_eq_lem_10963 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    ev (aux_sym_7932 p) (fun _ : Fin s => n) (wittDef_2 𝓜 c n hn i) = algHomDef_236 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittDef_2, w.2]
    rfl

private theorem aux_injective_lem_132 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    Function.Injective (algHomDef_236 𝓜 c n hn i) := by
  have := aux_lem_5166 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (auxDef_1515 (aux_sym_7932 p) s n) (localizationDef_11 (aux_sym_7932 p) s n)
  exact (algebraMap (localizationDef_11 (aux_sym_7932 p) s n) (auxDef_6313 𝓜 c n hn i)).injective h

private theorem aux_eq_lem_13577 (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    aux_sym_7692 (wittDef_2 𝓜 c n hn i) = (algHomDef_236 𝓜 c n hn i).comp (aux_decl_236 (aux_sym_7932 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [aux_sym_7692, wittDef_2, hn, aux_decl_236, auxDef_8925]

private theorem mvpoly_ring_hom_eq_zero_lem (i : Fin (mvpolyPolyListDef (polyDef_45 𝓜 c)).length) :
    ((mvpolyPolyDef_26 (polyDef_45 𝓜 c) i).map
      (aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
        MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
      MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvpolyRingHomAlgHomDef_14 (aux_sym_7932 p) s n hn) := by
    rw [aux_eq_lem_13577]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end AuxNs2998

theorem aux_lem_16251 : AuxNs4726 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : auxDef_7118 𝓜 c = 0
  · refine ⟨0, fun _ => aux_sym_7932 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' aux_sym_2771 v' h _ => ?_⟩
    exfalso
    have h0 : (aux_sym_636 (wittAlgHomDef_2 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [coeff_of_mvpoly_lem_3]
      change aux_sym_7692 T' (auxDef_7118 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polyDef_45 𝓜 c with h_step_34025
  have hq : q.Monic := poly_lem_176 𝓜 c
  have inst : ∀ i, Fact (Irreducible (mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i)) := aux_lem_5166 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (auxDef_6313 𝓜 c n hn i))
      (v : aux_sym_3628 p Φ (auxDef_6313 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        AuxNs2342 𝓜 p c (wittDef_2 𝓜 c n hn i) Θ v := fun i =>
    coeff_of_eval_lem 𝓜 hM hc _ _
      (by
        rw [aux_eq_lem_13577, AlgHom.comp_apply]
        intro h0
        have h1 : aux_decl_236 (aux_sym_7932 p) s n hn (auxDef_7118 𝓜 c) = 0 :=
          aux_injective_lem_132 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (aux_injective_lem_325 (aux_sym_7932 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polyDef_45 𝓜 c).map (aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
            MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i) =
              (mvpolyPolyDef_26 q i * aux_sym_9082 q i).map (aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
                MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i) by rw [eq_of_poly_lem_192 hq i],
          Polynomial.map_mul, Polynomial.eval_mul, mvpoly_ring_hom_eq_zero_lem, zero_mul])
  choose Θ v h_step_23845 aux_sym_2202 using hex
  let G : Option (Fin s) → MvPolynomial Φ (aux_sym_7932 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h_step_52963 : ∀ i, AuxNs1139 I (wittAlgHomDef_2 c (auxDef_6313 𝓜 c n hn i)) := fun i =>
    of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) (auxDef_6313 𝓜 c n hn i))) hc
  have aux_sym_1515 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (aux_sym_9082 q i))) =
        ((aux_sym_9082 q i).map (aux_sym_7692 (wittDef_2 𝓜 c n hn j) :
          MvPolynomial (Fin s) (aux_sym_7932 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h_step_52963 j) (aux_sym_2202 j).1 (aux_sym_2202 j).2.1 (aux_sym_2202 j).2.2
    have h_step_43722 := (hCe _ _ _ _ _ (h_step_52963 j) (aux_sym_2202 j).1 (aux_sym_2202 j).2.1 (aux_sym_2202 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittDef_2 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff h_step_43722
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, mvpoly_alg_hom_of_poly_lem_3]
    rfl
  refine ⟨(mvpolyPolyListDef q).length, auxDef_6313 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittDef_2 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (aux_sym_9082 q i)),
    fun i => ⟨aux_sym_2202 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [aux_eq_lem_10963]; exact aux_injective_lem_132 𝓜 c n hn i
  · refine (mvpoly_aeval_le_lem_16 G hG _).trans ?_
    have hsym := mvpoly_le_of_poly_coeff_lem_2 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_step_34025, polyDef_45, Polynomial.coeff_map]
        exact (mvpoly_le_lem_123 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (mvpolyPolyDef_26 q i) ≠ 0 := fun h =>
      (poly_lem_118 hq i).ne_zero
        ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (aux_sym_9082 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => poly_lem_118 hq k).ne_zero
        ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← eq_of_poly_lem_192 hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [aux_sym_1515]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h_step_52963 i) (aux_sym_2202 i).1 (aux_sym_2202 i).2.1 (aux_sym_2202 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, mvpoly_ring_hom_of_witt_lem, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← eq_of_poly_lem_192 hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_step_23845 i, mvpoly_ring_hom_eq_zero_lem] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [aux_sym_9082, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_step_23845 j]
      exact mvpoly_ring_hom_eq_zero_lem 𝓜 c n hn j
  · intro Ω' _ _ T' aux_sym_2771 v' h hinj
    have h_step_5605 : AuxNs1139 I (wittAlgHomDef_2 c Ω') :=
      of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) Ω')) hc
    obtain ⟨h_step_30764, v'', h'', h_step_24810, hv''⟩ := aux_lem_28127 𝓜 hM hc hn h
    let μ : localizationDef_11 (aux_sym_7932 p) s n →ₐ[aux_sym_7932 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (auxDef_1515 (aux_sym_7932 p) s n) (localizationDef_11 (aux_sym_7932 p) s n) x) =
        ev (aux_sym_7932 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (aux_sym_7932 p) (fun _ : Fin s => n) T').comp (aux_decl_236 (aux_sym_7932 p) s n hn) = aux_sym_7692 T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, aux_decl_236, rename_X, aux_sym_7692, aeval_X, ev]
        exact aeval_X _ _
    have h_step_30850 : (q.map (aux_sym_7692 T' : MvPolynomial (Fin s) (aux_sym_7932 p) →+* Ω')).eval (aux_sym_2771.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (mvpoly_ring_hom_of_witt_lem c T' aux_sym_2771 𝓜.W).symm
    rw [← prod_eq_of_poly_lem_3 hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_step_30850
    obtain ⟨i, -, hi⟩ := h_step_30850
    have hcomp : (μ : localizationDef_11 (aux_sym_7932 p) s n →+* Ω').comp (mvpolyRingHomAlgHomDef_14 (aux_sym_7932 p) s n hn) =
        (aux_sym_7692 T' : MvPolynomial (Fin s) (aux_sym_7932 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have aux_sym_5102 : Polynomial.eval₂ (μ : localizationDef_11 (aux_sym_7932 p) s n →+* Ω') (aux_sym_2771.coeff 0)
        (mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i) = 0 := by
      rw [mvpolyPolyDef_14, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i) μ (aux_sym_2771.coeff 0) aux_sym_5102
    have h_step_42699 : ∀ x, χ (algHomDef_236 𝓜 c n hn i x) = ev (aux_sym_7932 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of aux_sym_5102
    have h_step_40132 : χ (AdjoinRoot.root _) = aux_sym_2771.coeff 0 := AdjoinRoot.lift_root aux_sym_5102
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') ∘
        wittAlgHomDef_2 c (auxDef_6313 𝓜 c n hn i) = wittAlgHomDef_2 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') ∘ wittDef_2 𝓜 c n hn i =
        wittCoeffDef_8 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittDef_2, wittCoeffDef_8]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_step_42699, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_step_27571 := of_ring_hom_lem_58 𝓜 (WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω')) (aux_sym_2202 i)
    rw [hP, hT] at h_step_27571
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (aux_sym_7932 p) Ω').injective p
    have h_step_37797 : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') (Θ i) = h_step_30764 := by
      refine eq_of_witt_poly_lem (𝓜.W.map (aux_sym_636 (wittAlgHomDef_2 c Ω') (wittCoeffDef_8 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_step_27571.2.1
      · rw [WittVector.map_coeff, h_step_23845 i, h_step_24810]
        exact h_step_40132.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_step_5605 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_step_3236 : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h_step_37797]
      exact h_step_27571.2.2 f
    rw [← hv'' f j hj, ← h_step_3236, WittVector.map_coeff]
    rfl

end aux_sym_5167.V.AuxNs391

end

end
