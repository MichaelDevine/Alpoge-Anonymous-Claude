import Proofs.Matrix.MatrixFinrankComplex3
import Proofs.Valuation.ValuationMatrixLinearMap2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_2594 aux_sym_2832.aux_sym_2594.I
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2859 (aux_sym_53 aux_sym_529 aux_sym_1065)
variable {g r : ℕ}

lemma aux_eq_lem_4141 (E : Ext) (M : ℕ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (k : aux_sym_3063 g r M) :
    co M T k = aux_sym_2124 T (aux_sym_53 M fun i => ((k.2 i : ℕ) : ℤ)) (aux_sym_6534 k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, aux_sym_2124, aux_sym_347]
  simp only [← aux_eq_lem_12499, Rat.cast_intCast]
  congr 2
lemma aux_eq_lem_1926 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma aux_eq_lem_8600 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
lemma aux_lem_25693 (τ : aux_sym_3628 g) (x y z : aux_sym_6975 g → ℝ) {γ : AuxNs196 g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-aux_sym_3597 (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * aux_sym_1065 (-J (Fin g) ℤ) x (aux_sym_7320.auxDef_4665 τ) (z + y) =
      ex ((-aux_sym_3597 x z / 2 : ℝ) : ℂ) * aux_sym_117 τ (x + z) y := by
  have : aux_sym_3597 (γ *ᵥ z) (γ *ᵥ y) = aux_sym_3597 z y := by
    rw [aux_sym_3597, aux_sym_3597, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, aux_lem_29558, aux_eq_lem_67, aux_eq_lem_67, aux_eq_lem_4388, aux_eq_lem_9511, ← add_assoc, ← mul_assoc, ← mul_assoc, ← aux_sym_9078.aux_sym_6397.aux_lem_32162,
    ← aux_sym_9078.aux_sym_6397.aux_lem_32162]
  congr 2; push_cast; ring
lemma aux_eq_lem_7941 {N q : ℕ} (h : q ∣ N) (aux_sym_3759 : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, aux_sym_9078.aux_sym_6397.aux_lem_5761, pow_mul, aux_decl_54 n (aux_sym_9078.aux_sym_6397.aux_lem_30912 (left_ne_zero_of_mul aux_sym_3759)).pow_eq_one, one_pow]

theorem aux_decl_70 : aux_sym_6662.auxDef_4633 := by
  intro E h0 h1 aux_sym_10871 aux_sym_9878 aux_sym_10448 dg g
  refine aux_sym_6662.aux_sym_6693 (aux_sym_5600 E h0 h1 aux_sym_9878 aux_sym_10448 dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((aux_sym_6662.aux_sym_7730.const (2 * M)).mul (aux_sym_6662.aux_sym_7730.aux_decl_6.pow 2)).add aux_sym_6662.aux_sym_7730.aux_sym_105).pow c).add
    (((aux_sym_6662.aux_sym_7730.const (c * (r ^ 2 + 1))).mul (aux_sym_6662.aux_sym_7730.const (C + 1 + Fintype.card (aux_sym_3063 g r M)))).add
      ((aux_sym_6662.aux_sym_7730.aux_sym_105.mul aux_sym_6662.aux_sym_7730.aux_decl_6).pow (Fintype.card (aux_sym_6975 g))))
  refine ⟨c₁, fun T k α D aux_sym_8905 aux_sym_9366 ⟨aux_sym_1531, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.aux_sym_2765.2.1 g r).1 ℚ).1 α).1 aux_sym_9366
  have hT := aux_sym_8905.1
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  obtain ⟨eT, h_step_34083, -⟩ := (E.aux_sym_2765.2.2.1 g r).1 T hT
  have e' := ((E.aux_sym_2765.2.2.1 g r).2.1 _ hτ (aux_sym_4028 T) _ h_step_34083).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_step_7673, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, aux_sym_9222, -⟩ := (E.aux_sym_2765.2.2.1 g r).2.1 _ hτ' (toR γ * aux_sym_4028 T + aux_sym_4062 b)
    (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T))) (h_step_34083.add (IsSymm.map
    ((hs.map _).add ((((E.aux_sym_2765.1 g r).1 ℝ 0 0 0 0 0 (aux_sym_4062 b) (toR γ * aux_sym_4028 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have aux_sym_8132 : (D : ℚ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have h_step_47856 : (D : ℝ) ≠ 0 := by exact_mod_cast aux_sym_1531.ne'
  have en : ∀ p q, aux_sym_175 γ b s (aux_sym_7858 g r p) (aux_sym_7858 g r q) = A (aux_sym_7858 g r p) (aux_sym_7858 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (aux_sym_7858 g r p)) (aux_sym_7858 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ aux_sym_8132]
  let A₀ : AuxNs196 g ℤ := of fun i j => A (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inl j))
  let B : aux_sym_2832.aux_sym_8656 g r ℤ := of fun i j => A (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))
  let S : AuxNs4330 r ℤ := of fun i j => A (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j)))
  have a0 : aux_sym_345 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ aux_sym_8132]; rfl
  have aux_sym_3389 : ∀ i j, aux_sym_4062 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [aux_sym_4062, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, aux_sym_6386 (aux_sym_267 (aux_sym_4062 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : aux_sym_4062 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((aux_sym_4062 b)ᵀ * J (Fin g) ℝ * aux_sym_4062 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [aux_sym_175, aux_sym_7739, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← aux_eq_lem_1926, aux_sym_4062, map_apply, this]
      simp only [toR, aux_sym_4062, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := aux_eq_lem_15494 (aux_sym_4062 b *ᵥ aux_sym_529 m) (aux_sym_4062 b *ᵥ aux_sym_529 m)
    rw [complex_eq_lem_558, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, aux_eq_lem_811,
      show aux_sym_3597 (aux_sym_4062 b *ᵥ aux_sym_529 m) (aux_sym_4062 b *ᵥ aux_sym_529 m) = 0 by linarith, smul_zero, add_zero]
    simp only [aux_sym_529, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : AuxNs196 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have aux_sym_2003 : ∀ X : AuxNs196 g ℤ, aux_sym_345 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), aux_eq_lem_1926] at this
  have aux_sym_8244 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (aux_sym_345 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have aux_sym_10718 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : AuxNs196 g ℤ) i j / D := fun i j => by
    have : toR (aux_sym_345 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [aux_sym_2003, map_neg, map_mul, map_mul, ← aux_sym_2003 (J _ _), aux_eq_lem_8600, tr, map_neg, map_mul, map_mul, ← tr (J _ _), aux_eq_lem_1926,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, aux_sym_345, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_step_47856]
  obtain ⟨σ, n, x, h_step_6593, key⟩ := aux_sym_10871.1 g A₀ D aux_sym_1531 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change aux_sym_345 _ = aux_sym_345 _
      have : aux_sym_345 A₀ᵀ = (aux_sym_345 A₀)ᵀ := rfl
      rw [aux_sym_2003, aux_sym_2003, map_mul, map_mul, map_zsmul, ← aux_sym_2003, ← aux_sym_2003, ← aux_sym_2003, this, a0, aux_eq_lem_8600, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_step_7673, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ aux_sym_8244))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_step_47856] at key
  have aux_sym_3759 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_2710, fd, le, aux_sym_6987, aux_sym_10749, aux_sym_7132, aux_sym_5944, ok⟩ := V T k aux_sym_8905 (2 * M * D ^ 2) r (Finset.univ.image aux_sym_6534)
    (Nat.pos_of_ne_zero aux_sym_3759) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [aux_sym_6534]
      · simp only [aux_sym_6534, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 aux_sym_9222
  obtain ⟨aux_sym_2547, ht⟩ := le_of_complex_lem_105 (k := k') h1 aux_sym_7132 (div_ne_zero h_step_6593 h_step_2710) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := aux_eq_lem_5807 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := aux_eq_lem_5807 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ aux_sym_6534 p.1)
    rw [← aux_eq_lem_6210 B aux_sym_3389, aux_lem_32901] at e2
    obtain ⟨a₃, aux_sym_7858⟩ := aux_eq_lem_5807 (N := D * (M * D)) ⟨2, by ring⟩ aux_sym_3759 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← aux_eq_lem_6210 _ aux_sym_10718] at aux_sym_7858
    have aux_sym_755 : aux_sym_53 (M * D) a₁ + aux_sym_53 (M * D) a₂ = toR γ *ᵥ aux_sym_53 (2 * M * D ^ 2) a₃ := by
      rw [← aux_sym_7858, mulVec_mulVec, aux_sym_8244, one_mulVec, aux_eq_lem_16499]
    choose x' hx using fun m => aux_eq_lem_5807 (N := 2 * D ^ 2) ⟨M, by ring⟩ aux_sym_3759 (x m)
    have sh := complex_lem_262 (complexDef_601 γ (aux_sym_358 T)) (aux_sym_53 (M * D) a₁) (aux_sym_4062 b) (toR γ * aux_sym_4028 T) (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s)) (aux_sym_6534 p.1)
    rw [e2, aux_sym_755, aux_eq_lem_67 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, aux_eq_lem_1836 (aux_sym_9323 T) (aux_sym_267 (aux_sym_4062 s)), add_div, s0,
      aux_sym_9078.aux_sym_6397.aux_lem_32162] at sh
    have fin : σ / ϑ * co M (complexDef_601 (aux_sym_175 γ b s) T) p = ∑ m, ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-aux_sym_3597 (aux_sym_53 (2 * M * D ^ 2) (x' m)) (aux_sym_53 (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (aux_sym_2124 T (aux_sym_53 (2 * M * D ^ 2) (x' m + a₃)) (aux_sym_6534 p.1) / ϑ)))) := by
      have aux_sym_5026 : aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) =
          aux_sym_267 (aux_sym_4062 s) + aux_sym_267 ((2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [aux_eq_lem_4141 E M m', aux_sym_2124, t1, t2, aux_sym_9222, e1, aux_sym_5026, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have aux_sym_5336 := congrArg (· * (ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-aux_sym_3597 (toR γ *ᵥ aux_sym_53 (2 * M * D ^ 2) a₃) (toR γ *ᵥ aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)) / 2 : ℝ) : ℂ) *
        (ex (aux_sym_6386 (aux_sym_9323 T) (aux_sym_6534 p.1) / 2) * ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (aux_sym_53 (2 * M * D ^ 2) a₃ + aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)))
      simp only [Finset.sum_mul] at aux_sym_5336
      refine Eq.trans (by ring) (aux_sym_5336.trans (Finset.sum_congr rfl fun m _ => ?_))
      have aux_sym_2758 : aux_sym_2832.aux_sym_2758 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := aux_lem_25693 (aux_sym_358 T) (aux_sym_53 (2 * M * D ^ 2) (x' m)) (aux_sym_4028 T *ᵥ aux_sym_529 (aux_sym_6534 p.1)) (aux_sym_53 (2 * M * D ^ 2) a₃) g2
      rw [aux_sym_2758, hx, aux_sym_2124, aux_eq_lem_16499, ← aux_sym_6386]
      linear_combination (ex ((-aux_sym_3597 (aux_sym_53 (M * D) a₁) (aux_sym_53 (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (aux_sym_6386 (aux_sym_9323 T) (aux_sym_6534 p.1) / 2) * ex ((aux_sym_6534 p.1 ⬝ᵥ S *ᵥ aux_sym_6534 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact AuxNs149.aux_sym_39 _ fun m => AuxNs149.aux_sym_196 N2 aux_sym_10749 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, complex_eq_lem_447 (by positivity),
        one_pow]) (AuxNs149.aux_sym_196 N2 aux_sym_10749 (aux_eq_lem_7941 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (AuxNs149.aux_sym_196 N2 aux_sym_10749
          (aux_eq_lem_7941 ⟨M ^ 2, by ring⟩ N2 _) (AuxNs149.aux_sym_196 N2 aux_sym_10749 (complex_eq_lem_447 aux_sym_3759 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := aux_sym_8905.2.1
  obtain ⟨al, h_step_41827⟩ := of_complex_lem_357 h0 (ne T hT) aux_sym_8905.2.2.2
  have p0 := le_of_complex_lem_16 h0 al
  have p1 := card_le_of_complex_lem h0 h1 al h_step_41827
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have aux_sym_2926 := (b₁ (D + 2) (by linarith)).2
  have aux_sym_1323 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have aux_sym_1492 : ((Finset.univ : Finset (aux_sym_6975 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (aux_sym_6975 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht aux_sym_2926
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at aux_sym_2926
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have aux_sym_5270 : (0 : ℝ) ≤ Fintype.card (aux_sym_3063 g r M) := Nat.cast_nonneg _
  have aux_sym_4257 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (aux_sym_6975 g) := by positivity
  have aux_sym_9620 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, aux_sym_6987.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le aux_sym_8905.2.2.1, aux_sym_2547⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := aux_sym_1323.trans (le_trans (le_add_of_nonneg_right (by positivity)) aux_sym_2926)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_2926 (by linarith))
    have := mul_le_mul_of_nonneg_left (aux_sym_5944.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg aux_sym_4257 p0, mul_nonneg aux_sym_9620 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 aux_sym_5270]

end aux_sym_2832.aux_sym_6397
