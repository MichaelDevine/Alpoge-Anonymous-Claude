import Proofs.Matrix.MatrixTraceSubmodule31
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix aux_sym_9078 AuxStruct26
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 aux_sym_4831 Pair matrixDef_334)
open aux_sym_10278 (aux_decl_777 aux_sym_9049 aux_sym_8639 AuxNs2478 aux_sym_8690 aux_sym_74 AuxNs2893 AuxNs163 aux_sym_3395)
variable {m g g' X Y B : ℕ} {D : AuxStruct54} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a e' e₂ : aux_sym_5046 m ℚ} {z : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {x x' y : aux_sym_3583 D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : aux_sym_5046 D.n ℚ} {S T : Matrix (aux_sym_6975 g) (Fin m ⊕ aux_sym_6975 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ aux_sym_6975 g') (aux_sym_6975 g) ℚ} {σ : aux_sym_3628 g'} {h k : aux_sym_5046 D.n ℝ}
variable (R : aux_sym_8586 ρ ψ a z y t e X q) (V : AuxNs34 ρ ψ a e' z e y q i l) (F : aux_sym_7528 ψ e' S S') (hσ : σ ∈ aux_sym_5808 g')
include R
theorem aux_eq_lem_8962 {A : aux_sym_5046 m ℝ} (u : A * aux_sym_1372 a = aux_sym_1372 a * A) (v : ∀ x, A * aux_sym_248 ρ x = aux_sym_248 ρ (k *ᵥ x) * A) (w : aux_sym_1065 ρ ψ a h (e i) e')
    (w' : aux_sym_1065 ρ ψ a (k * h) (e i) e₂) : aux_sym_1372 e₂ * A = A * aux_sym_1372 e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, aux_sym_8407⟩ := w
  obtain ⟨A₂, a2, aux_sym_6691⟩ := w'
  have aux_sym_4725 := (aux_lem_29857 p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, aux_sym_4725, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ aux_sym_4725
  have := aux_sym_6257 ((aux_eq_lem_1740 _ _).symm.trans ((congrArg aux_sym_1372 (p.inv i).2.2.2.2.2.1.symm).trans (aux_eq_lem_1740 _ _))) (aux_mem_lem_1234 (A := c) R.aux_sym_947
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (aux_lem_29857 p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, aux_sym_6691, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, aux_sym_8407])
include V F hσ
theorem aux_sym_9676 (V' : AuxNs34 ρ ψ a e₂ z e y q i l') (F' : aux_sym_7528 ψ e₂ T T') (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hx' : k *ᵥ x ∈ aux_sym_4831 D (aux_sym_1372 l')) (d : aux_sym_9049 Y T)
    (d' : aux_sym_9049 Y S') (b : aux_sym_9049 Y e') {A : aux_sym_5046 m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (aux_sym_7755 A)ᵀ * ψ * aux_sym_7755 A).trace + (g' + g' : ℕ) ≤ Y)
    (u : aux_sym_7755 A * a = a * aux_sym_7755 A) (v : ∀ x, aux_sym_1372 (aux_sym_7755 A) * aux_sym_248 ρ x = aux_sym_248 ρ (k *ᵥ x) * aux_sym_1372 (aux_sym_7755 A)) (w : aux_sym_1065 ρ ψ a h (e i) e')
    (w' : aux_sym_1065 ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, AuxNs2893 B (aux_sym_323 ρ z S S' σ x) (aux_sym_323 ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have aux_sym_5491 : aux_sym_9049 1 (aux_sym_7755 A) := aux_iff_lem_501.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact aux_sym_5578 A⟩
  replace o : IsUnit (aux_sym_7755 A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize aux_sym_7755 A = A at *
  replace u := (aux_eq_lem_1740 _ _).symm.trans ((congrArg aux_sym_1372 u).trans (aux_eq_lem_1740 _ _))
  have c : e₂ * A = A * e' := aux_injective_lem_332 ((aux_eq_lem_1740 _ _).trans ((aux_eq_lem_8962 R u v w w').trans (aux_eq_lem_1740 _ _).symm))
  have j : aux_sym_1372 A * aux_sym_3313 ρ z x = aux_sym_3313 ρ z (k *ᵥ x) * aux_sym_1372 A := by
    simp only [aux_sym_3313, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, aux_sym_6257 u p.cm.2.2.2.2.2.1]
  have aux_sym_10368 : aux_sym_3866 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [aux_sym_3866, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have aux_sym_4538 := (V.mv x hx).2.2.1
  have tr := aux_decl_365 (aux_sym_6886 R hx.1) (aux_sym_6886 R hx'.1) (aux_eq_lem_5483 j) aux_sym_10368.r ((aux_eq_lem_1740 _ _).symm.trans (congrArg aux_sym_1372 V.id.1)) V.id.2.1.r
    (aux_sym_4538.smul_right _).exp_right
  rw [← aux_eq_lem_1740, ← aux_eq_lem_1740, trace_eq_lem_83, trace_eq_lem_83, Rat.cast_le] at tr
  refine ⟨_, aux_lem_19258 R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (of_matrix_lem_24 (one_mul Y ▸ of_matrix_lem_57 aux_sym_5491 b) aux_sym_7014) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((aux_sym_10368.mul V.id.2.1).aux_sym_3452 aux_sym_3866.aux_sym_62) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show aux_decl_24 (fromBlocks (A * e') 0 0 (1 : AuxNs196 g' ℚ)) = fromBlocks (aux_sym_1372 (A * e')) 0 0 1 by simp [fromBlocks_map, aux_sym_1372], aux_eq_lem_1740]
    simp [fromBlocks_multiply, mul_assoc, aux_sym_4538.eq, ← mul_assoc (aux_sym_1372 A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, trace_eq_of_matrix_lem_6, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem aux_decl_321 (d : aux_sym_9049 Y S) (d' : aux_sym_9049 Y S') {A : Set (aux_sym_3583 D.n ℝ)} (hA : A ⊆ aux_sym_4831 D (aux_sym_1372 l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (aux_sym_10903 : ∀ (N : ℕ) (G : aux_sym_5046 m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, aux_sym_2711 (d₀ * N) G 1 → (aux_sym_7755 G)ᵀ * ψ * aux_sym_7755 G = ψ → aux_sym_7755 G * (1 - e') = 1 - e' →
      aux_sym_1372 (aux_sym_7755 G) * (aux_sym_3313 ρ z x * aux_sym_1372 e') = aux_sym_3313 ρ z x' * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7755 G) → ∃ γ ∈ D.aux_sym_5807 N, aux_sym_3395 γ * l = l * aux_sym_3395 γ ∧ aux_sym_6671.aux_sym_47 γ '' A = A ∧
        aux_sym_6671.aux_sym_47 γ x = x' ∧ ∀ y, aux_sym_816 l y = y → aux_sym_1372 (aux_sym_7755 G) * (aux_sym_3313 ρ z y * aux_sym_1372 e') = aux_sym_3313 ρ z (aux_sym_6671.aux_sym_47 γ y) * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7755 G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), AuxNs163 D l (aux_sym_323 ρ z S S' σ) D.aux_sym_5807 A d := by
  obtain ⟨n, n0, n1, aux_sym_6544, aux_sym_1186⟩ := matrix_le_lem_3 d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N aux_sym_3759 _ x hx x' hx' δ cg w => ?_⟩
  have G : aux_sym_7528 (aux_sym_1372 ψ) (aux_sym_1372 e') (aux_decl_24 S) (aux_decl_24 S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => aux_eq_lem_8408 (x := y) R V F hσ
  have ac : ∀ τ ∈ aux_sym_5808 g, aux_sym_9078.aux_sym_47 δ.1 τ ∈ aux_sym_5808 g ∧ aux_decl_24 (aux_sym_7755 δ.1) * aux_sym_822 τ = aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 τ) * aux_decl_24 (aux_sym_7755 δ.1) := fun τ h =>
    (show AuxNs6879.aux_sym_1372 δ.1 = aux_decl_24 (aux_sym_7755 δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ AuxNs6879.aux_eq_lem_1907 aux_lem_15994 δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : aux_sym_7755 δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • aux_sym_7755 (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (aux_sym_7755 δ.1)ᵀ * J (Fin g) ℚ * aux_sym_7755 δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have aux_sym_1850 : aux_sym_7755 δ.1 * aux_sym_7755 δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize aux_sym_7755 δ⁻¹.1 = Δ' at aux_sym_1850
  generalize aux_sym_7755 δ.1 = Δ at *
  have aux_sym_10368 : aux_sym_3866 (J (Fin g) ℚ) Δ Δ' := by rw [aux_sym_3866, ← congrArg (· * Δ') sp, mul_assoc, aux_sym_1850, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = aux_sym_5344 S S' (0, 1) := ⟨_, rfl⟩
  have ae : aux_sym_3866 (J (Fin g) ℚ) ε ε := hε ▸ F.aux_decl_76 F (aux_sym_3866.aux_sym_3452 (M := 0) (M' := 0) (by simp [aux_sym_3866]) aux_sym_3866.aux_sym_62)
  have aux_sym_7413 : (ε * ε).trace = 2 * g' := by rw [hε, aux_lem_22763 F, trace_eq_lem_17 F]; simp [two_mul]
  have aux_sym_10622 : Z ((n : ℚ) • ε) := hε ▸ aux_sym_6544 _ (Z.aux_sym_3452 (fun _ _ => zero_mem _) aux_sym_7014)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, aux_decl_24 ε * aux_sym_822 (aux_sym_323 ρ z S S' σ y) = aux_sym_822 (aux_sym_323 ρ z S S' σ y') * aux_decl_24 ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, aux_decl_24, aux_eq_lem_14354, aux_lem_22763 G, aux_lem_22763 G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [aux_decl_24, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((aux_sym_5578 _).mul aux_sym_10622) (by
      rw [trace_eq_lem_59 (aux_sym_10368.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 aux_sym_1850, one_mul, aux_sym_7413]) (by rw [trace_eq_lem_59 ae, aux_sym_7413]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [aux_decl_24, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (aux_sym_10622.mul (aux_sym_5578 _)) (by
      rw [trace_eq_lem_59 (ae.mul aux_sym_10368), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_1850, one_mul, aux_sym_7413]) (by rw [trace_eq_lem_59 ae, aux_sym_7413]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) := by
    rw [hε, aux_eq_lem_7111, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) * S' := by
    rw [hε, aux_eq_lem_7111, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : aux_sym_5046 m ℚ) 0 0 (1 : AuxNs196 g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have aux_sym_2616 : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.aux_sym_73]
  have aux_sym_9157 : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have aux_sym_3991 : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have aux_sym_2362 : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, aux_sym_5336⟩ := Z.ex (A := ((n : ℚ) • (S' * aux_sym_7755 (of K) * S)).toBlocks₁₁) fun a b => aux_sym_1186 _ (aux_sym_5578 _) _ _
  have aux_sym_6272 : aux_sym_7755 (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • aux_sym_7755 K₁ from aux_sym_5336 ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 aux_sym_2616 aux_sym_9157
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace aux_sym_3991 : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using aux_sym_3991
  have aux_sym_2758 := V.id.1
  have g1 : aux_sym_1372 g₀ * aux_sym_1372 e' = aux_sym_1372 g₀ := (aux_eq_lem_1740 _ _).symm.trans (congrArg aux_sym_1372 aux_sym_2616.1)
  have g2 : aux_sym_1372 e' * aux_sym_1372 g₀ = aux_sym_1372 g₀ := (aux_eq_lem_1740 _ _).symm.trans (congrArg aux_sym_1372 aux_sym_9157.1)
  have eq : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ y' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_decl_24 Δ * aux_sym_822 (aux_sym_323 ρ z S S' σ y) = aux_sym_822 (aux_sym_323 ρ z S S' σ y') * aux_decl_24 Δ ↔
      aux_sym_1372 (g₀ + (1 - e')) * (aux_sym_3313 ρ z y * aux_sym_1372 e') = aux_sym_3313 ρ z y' * aux_sym_1372 e' * aux_sym_1372 (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, aux_sym_2362, ← aux_eq_lem_7111, aux_decl_24, aux_eq_lem_14354, aux_lem_22763 G, aux_lem_22763 G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      aux_iff_lem_1474 G, show g₀.map (Rat.castHom ℝ) = aux_sym_1372 g₀ from rfl, g1, mul_assoc (aux_sym_3313 ρ z y'), g2, ← mul_assoc, g2, mul_assoc (aux_sym_1372 g₀), ← c, ← mul_assoc,
      ← mul_assoc (aux_sym_1372 (_ + _)), mul_assoc (aux_sym_3313 ρ z y'), ← aux_eq_lem_1740 (_ + _), ← aux_eq_lem_1740 _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, aux_sym_2758, aux_sym_2616.1,
      aux_sym_9157.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (aux_sym_1372 e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_1372 e'),
      g2, g1]
  obtain ⟨γ, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_sym_10903 N _ aux_sym_3759 x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [aux_sym_6272, transpose_add, add_mul, (aux_sym_3866.aux_sym_62.aux_sym_60 V.id.2.1 :), add_mul, mul_add, aux_sym_3991, ← aux_sym_9157.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, aux_sym_2758, ← mul_assoc e' e'])
    (by rw [aux_sym_6272, add_mul, mul_sub, aux_sym_2616.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub aux_sym_2758).eq])
    (aux_sym_6272 ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, fun y u => ?_⟩
  have v : aux_sym_6671.aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 l) := ⟨(((L.aux_lem_8125 D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show aux_sym_816 l _ = _ by
    rw [← AuxNs5161.aux_sym_6759, ← AuxNs5161.aux_eq_lem_8987, ← aux_sym_1112, AuxNs5161.aux_eq_lem_8987, show aux_sym_816 l y = y from u.2]⟩
  exact (aux_lem_18853 g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ aux_sym_1850).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (aux_sym_6272 ▸ aux_sym_8362 y u.2)).symm.trans (ac _ (ok u).1).2))

end aux_sym_6671.aux_sym_6529.AuxNs5441
