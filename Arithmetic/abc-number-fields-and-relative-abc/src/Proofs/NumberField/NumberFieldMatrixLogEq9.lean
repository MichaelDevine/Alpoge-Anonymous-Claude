import Proofs.Measure.MeasureIntegralNumberField10

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 Matrix

private theorem eq_of_matrix_lem_509 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrix_eq_lem_250 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    aux_sym_9362 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem eq_of_matrix_lem_939 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    aux_sym_137 (aux_sym_9362 (𝓞 F) t) = aux_sym_9362 F t := by
  ext k i
  simp [aux_sym_137, aux_sym_9362]

variable {A₀ : aux_sym_279} {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_8962 (B : AuxNs4244 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.aux_sym_358 t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem le_of_matrix_lem_75 (B : AuxNs4244 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.aux_sym_2528 ℓ S).map t ≤ B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F t)) :=
  calc (B.aux_sym_2528 ℓ S).map t = B.op ℓ (aux_sym_9362 (𝓞 F) t) (B.aux_sym_2528 ℓ S) := (B.matrix_fld_17 ℓ t _).symm
    _ ≤ B.aux_sym_2528 ℓ (S.map (aux_sym_137 (aux_sym_9362 (𝓞 F) t))) := B.matrix_fld_13 ℓ _ S
    _ = B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F t)) := by rw [eq_of_matrix_lem_939]

private theorem le_of_matrix_lem_141 (B : AuxNs4244 A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F u)) ≤ (B.aux_sym_2528 ℓ S).map u := by
  have h := le_of_matrix_lem_75 B ℓ v (S.map (aux_sym_9362 F u))
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_509, hvu, matrix_eq_lem_250, AuxStruct26.Sub.aux_lem_78] at h
  calc B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F u)) = ((B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F u))).map v).map u := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, huv, AuxStruct26.Sub.aux_lem_78]
    _ ≤ (B.aux_sym_2528 ℓ S).map u := AuxStruct26.Sub.aux_lem_91 u h

private def aux_sym_4519 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def auxDef_696 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem aux_eq_lem_1635 : auxDef_696 * aux_sym_4519 = 1 := by
  simp [aux_sym_4519, auxDef_696, fromBlocks_multiply]

private theorem aux_eq_lem_16213 : aux_sym_4519 * auxDef_696 = 1 := by
  simp [aux_sym_4519, auxDef_696, fromBlocks_multiply]

private theorem aux_eq_lem_2358 : aux_sym_2340 Unit Unit * aux_sym_4519 = fromCols 1 1 := by
  ext k (i | i) <;> simp [aux_sym_4519, mul_apply, aux_sym_2340]

private theorem aux_eq_lem_13366 (R : Type) [CommRing R] : aux_sym_9362 R aux_sym_4519 = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [aux_sym_4519, aux_sym_9362]

private theorem matrix_lem_51 (R : Type) [CommRing R] :
    aux_sym_9362 R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [aux_sym_9362]

private theorem aux_eq_lem_11143 {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    aux_sym_47 W (aux_sym_9362 R (aux_sym_8832 Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [aux_sym_9294, aux_sym_8832, aux_sym_9362]

private theorem aux_eq_lem_15648 (B : AuxNs4244 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)).map (aux_sym_9362 F (aux_sym_2340 Unit Unit)) = S ⊔ S' := by
  rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_509, aux_eq_lem_2358, matrix_lem_51, AuxStruct26.Sub.matrix_eq_lem_72,
      AuxStruct26.Sub.aux_lem_78,
    AuxStruct26.Sub.aux_lem_78]

private theorem aux_eq_lem_6970 (B : AuxNs4244 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)).aux_sym_254 (aux_sym_9362 F (aux_sym_8832 Unit Unit)) = S ⊓ S' :=
        AuxStruct26.Sub.aux_eq_lem_16641 fun y => by
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_1132, aux_eq_lem_11143,
      aux_eq_lem_13366,
    aux_sym_5362, aux_sym_324, aux_sym_2933, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem aux_le_lem_2084 (B : AuxNs4244 A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)) ≠ ∞) :
    B.auxDef_9267 ℓ S S' ≤ (B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519))).toReal := by
  have hle : (B.aux_sym_2528 ℓ ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519))).map (aux_sym_2340 Unit Unit) ≤
      B.aux_sym_2528 ℓ S ⊔ B.aux_sym_2528 ℓ S' :=
    calc (B.aux_sym_2528 ℓ ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519))).map (aux_sym_2340 Unit Unit)
        ≤ ((B.aux_sym_2528 ℓ (S.aux_sym_6126 S')).map aux_sym_4519).map (aux_sym_2340 Unit Unit) :=
          AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_lem_141 B ℓ aux_eq_lem_1635 aux_eq_lem_16213 _)
      _ = B.aux_sym_2528 ℓ S ⊔ B.aux_sym_2528 ℓ S' := by
          rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_2358, B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78,
              AuxStruct26.Sub.aux_lem_78]
  unfold AuxNs4244.matrixEnnrealNnrealDef_2 at h ⊢
  rw [aux_eq_lem_15648] at h ⊢
  exact ENNReal.toReal_mono h (AuxStruct318.aux_le_lem_9646 _ _ hle)

private theorem aux_le_lem_7139 (B : AuxNs4244 A₀ F) (S S' : B.M.Sub Unit)
    (h : B.auxDef_10820 (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)) ≠ ∞) :
    B.aux_decl_345 S S' ≤ B.aux_sym_358 (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)) := by
  have fin : ∀ ℓ : Nat.Primes, B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 Unit Unit)
      ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.auxDef_9267 ℓ S S' ≤
      Real.log ℓ * (B.matrixEnnrealNnrealDef_2 ℓ (aux_sym_2340 Unit Unit) ((S.aux_sym_6126 S').map (aux_sym_9362 F aux_sym_4519))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (aux_le_lem_2084 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have aux_sym_2555 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.auxDef_9267 ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le aux_sym_2555 hle) hsum

private theorem aux_le_lem_1427 : aux_sym_109 aux_sym_4519 ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [aux_sym_4519]

private theorem log_le_lem_282 : matrixLogFinsetDef aux_sym_4519 ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : aux_sym_4519 = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := AuxNs5324.card_le_of_matrix_lem_2 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := AuxNs5324.card_le_of_matrix_lem_2 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, AuxNs5324.eq_of_matrix_lem_752]
  exact_mod_cast add_le_add h₁ h₂

theorem aux_lem_18493 : auxDef_3589 := by
  intro A S S' hS hS'
  have hX : A.B.AuxNs457 (S.aux_sym_6126 S') := AuxStruct26.AuxNs457.aux_sym_6126 hS hS'
  have h_step_40088 : A.B.AuxNs457 ((S.aux_sym_6126 S').map (aux_sym_9362 A.F aux_sym_4519)) := AuxStruct26.AuxNs457.map _ hX
  have inj : Function.Injective aux_sym_4519.mulVec := fun x y e => by
    have := congrArg auxDef_696.mulVec e
    simpa [mulVec_mulVec, aux_eq_lem_1635] using this
  have h_step_5657 := A.dg.aux_sym_4418 aux_sym_4519 _ hX inj
  have h_step_26491 := A.dg.cut _ h_step_40088
  rw [aux_eq_lem_15648, aux_eq_lem_6970] at h_step_26491
  rw [A.dg.aux_sym_6126 _ _ hS hS'] at h_step_5657
  have h_step_13495 := aux_le_lem_8962 A.B aux_sym_4519 (S.aux_sym_6126 S')
  have h_step_28185 := aux_le_lem_7139 A.B S S' (A.dg.summable (aux_sym_2340 Unit Unit) _ h_step_40088)
  have hnorm : Real.log (aux_sym_109 aux_sym_4519) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast aux_le_lem_1427)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (aux_sym_3844.aux_le_lem_9167 (S.aux_sym_6126 S')) hnorm
  have hrows := log_le_lem_282
  have aux_sym_3425 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have aux_sym_5382 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have h_step_31878 := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at h_step_26491
  simp only [AuxStruct6.aux_sym_377]
  push_cast at h_step_26491
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
