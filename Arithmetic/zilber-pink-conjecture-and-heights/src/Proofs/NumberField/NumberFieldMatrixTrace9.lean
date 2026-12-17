import Proofs.NumberField.NumberFieldMatrixSubmodule11
import Proofs.MvPolynomial.MvpolyMatrixFinrank16
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def auxDef_9916 (c : R) (v : aux_sym_2832.aux_sym_8656 g r R) (S : AuxNs4330 r R) : AuxNs196 (g + r) R := reindex (aux_sym_7858 g r) (aux_sym_7858 g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def auxDef_12835 (p q : aux_sym_2832.aux_sym_8656 g r R) : AuxNs4330 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def aux_sym_9334 (A : AuxNs196 (g + r) R) : aux_sym_2832.aux_sym_8656 g r R := A.submatrix (aux_sym_7858 g r ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr)
def aux_sym_8803 (A : AuxNs196 (g + r) R) : AuxNs4330 r R := A.submatrix (aux_sym_7858 g r ∘ .inr ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr)
def AuxNs283 (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) : aux_sym_2832.aux_sym_8656 g r R →ₗ[R] aux_sym_2832.aux_sym_8656 g r R where
  toFun w := of fun i j => (P *ᵥ aux_sym_5049 w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (aux_sym_5049 a) (aux_sym_5049 b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (aux_sym_5049 a)) (i, j)
theorem aux_sym_4819 (P Q : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (w : aux_sym_2832.aux_sym_8656 g r R) : AuxNs283 (P * Q) w = AuxNs283 P (AuxNs283 Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (aux_sym_5049 w) P Q).symm (i, j)
theorem aux_eq_lem_1749 (c : R) (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (w : aux_sym_2832.aux_sym_8656 g r R) : AuxNs283 (c • P) w = c • AuxNs283 P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (aux_sym_5049 w)) (i, j)
theorem aux_lem_22582 (u : AuxNs196 g R) (w : aux_sym_2832.aux_sym_8656 g r R) : AuxNs283 (aux_sym_2926 (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, AuxNs283, aux_sym_2926, mulVec, dotProduct, aux_sym_5049, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem aux_eq_lem_10686 (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (w : aux_sym_2832.aux_sym_8656 g r R) : (AuxNs283 P w).map f = AuxNs283 (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (aux_sym_5049 w) (i, j)
theorem aux_eq_lem_9871 (p q : aux_sym_2832.aux_sym_8656 g r R) : (auxDef_12835 p q).map f = auxDef_12835 (p.map f) (q.map f) := by
  rw [auxDef_12835, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem aux_sym_1426 (χ X : AuxNs4330 r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem eq_of_matrix_lem_712 {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem aux_eq_lem_10075 (c : R) (v : aux_sym_2832.aux_sym_8656 g r R) (X : AuxNs4330 r R) : (auxDef_9916 c v X).map f = auxDef_9916 (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
  simp only [auxDef_9916, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem aux_eq_lem_14233 {u : AuxNs196 g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : aux_sym_2832.aux_sym_8656 g r R) :
    auxDef_12835 (u * p) (u * q) = k • auxDef_12835 p q := by
  have : ∀ p q : aux_sym_2832.aux_sym_8656 g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [auxDef_12835, this, this, auxDef_12835, smul_sub]

theorem aux_decl_314 {u u' : AuxNs196 (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (aux_sym_8626 u)ᵀ * J (Fin g) R * aux_sym_8626 u = k • J (Fin g) R ∧
      (∃ u₁, aux_sym_8626 u * u₁ = 1) ∧ ∀ A c v X, u' * auxDef_9916 c v X = A * u' →
        v - c • aux_sym_9334 u = aux_sym_8626 u * aux_sym_9334 A ∧ X + auxDef_12835 v (aux_sym_9334 u) - c • (aux_sym_8803 u + (aux_sym_8803 u)ᵀ) = k • aux_sym_8803 A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, h_step_20920⟩ : ∃ n, u.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ .inl) = fromRows (aux_sym_8626 u) (fromRows n 0) :=
    ⟨u.submatrix (aux_sym_7858 g r ∘ .inr ∘ .inl) (aux_sym_7858 g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [aux_sym_7858, aux_lem_4997]) _)⟩
  have u0 : u.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ .inr ∘ .inr) = fromRows (aux_sym_9334 u) (fromRows (aux_sym_8803 u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [aux_sym_7858, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (aux_sym_7858 g r) (aux_sym_7858 g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [aux_sym_7858, J, one_apply, aux_lem_4997, fun a b => (aux_lem_4997 (g₀ := g) (g₁ := r) a b).symm]
  have aux_sym_6682 : ∀ {p q : Type} (a : p → aux_sym_6975 g ⊕ Fin r ⊕ Fin r) (b : q → aux_sym_6975 g ⊕ Fin r ⊕ Fin r) (A' A : AuxNs196 (g + r) R),
      A' * u = u * A → (u.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (aux_sym_7858 g r) (aux_sym_7858 g r) *
        (A'.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r) * u.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (aux_sym_7858 g r) (aux_sym_7858 g r) * A.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (aux_sym_7858 g r), submatrix_mul_equiv (J _ R) _ _ (aux_sym_7858 g r),
        submatrix_mul_equiv (J _ R) A _ (aux_sym_7858 g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (aux_sym_7858 g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at aux_sym_6682
  have c0 : ∀ A : AuxNs196 (g + r) R, ∃ x, A.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ .inr ∘ .inr) = fromRows (aux_sym_9334 A) (fromRows (aux_sym_8803 A) x) :=
    fun A => ⟨A.submatrix (aux_sym_7858 g r ∘ .inr ∘ .inr) (aux_sym_7858 g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (aux_sym_6975 g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (aux_sym_6975 g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := aux_sym_6682 .inl .inl 1 1 (by simp)
  have h2 := aux_sym_6682 .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [h_step_20920, submatrix_one_equiv, show (1 : AuxNs196 (g + r) R).submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [h_step_20920, u0, submatrix_one_equiv, show (1 : AuxNs196 (g + r) R).submatrix (aux_sym_7858 g r) (aux_sym_7858 g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, aux_sym_8626 u * (k' • (-J (Fin g) R * ((aux_sym_8626 u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (aux_sym_6975 g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (aux_sym_7858 g r (.inl x))) (aux_sym_7858 g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : auxDef_9916 c v X * u = u * A := by
    rw [← one_mul (auxDef_9916 c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := aux_sym_6682 .inl (.inr ∘ .inr) _ _ e'
  have h4 := aux_sym_6682 (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, auxDef_9916, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [h_step_20920] at h3
  have fa : ∀ a b c d : AuxNs4330 r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, auxDef_12835, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (aux_sym_8626 u)ᵀ * J (Fin g) R * (v - c • aux_sym_9334 u - aux_sym_8626 u * aux_sym_9334 A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem aux_eq_zero_lem_815 {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem iff_of_matrix_lem_22 {D : ℕ} {P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} {w : aux_sym_2832.aux_sym_8656 g r ℚ} :
    aux_sym_4831 D P w ↔ AuxNs283 (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem of_matrix_lem_190 {D : ℕ} {P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : aux_sym_2832.aux_sym_8656 g r ℚ) :
    aux_sym_4831 D P (AuxNs283 (P.map (Int.castRingHom ℚ)) w) := iff_of_matrix_lem_22.2 (by
  rw [← aux_sym_4819, ← Matrix.map_mul, h, eq_of_matrix_lem_712, aux_eq_lem_1749, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem aux_lem_18736 (E : Ext) (T : aux_sym_3628 (g + r)) : aux_sym_2974 ⊥ T ≤ aux_sym_2832.aux_decl_364 T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (aux_iff_lem_1976 E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, aux_eq_zero_lem_727 E.aux_sym_2765.1]
  exact zero_mem _

theorem aux_sym_1390 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)} {u} (mm : RingHomComplexStruct2 σ T T' u) {𝔨 B L} (t : AuxNs2322 𝔨 B L)
    (ad : aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ aux_sym_4831 D P w) (hP : ∀ N : ℕ, 0 < N → aux_sym_6091.aux_sym_4569 N (aux_sym_2926 (Fin r) (aux_sym_8626 (u N)) * P - P' * aux_sym_2926 (Fin r) (aux_sym_8626 (u N))))
    (N : ℕ) (aux_sym_3759 : 0 < N) : (∀ χ : AuxNs4330 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * auxDef_12835 (AuxNs283 P' x) (AuxNs283 P' y)).trace) ∧ ∃ b n, ∀ c v X, aux_sym_345 (auxDef_9916 c v X) ∈ aux_sym_2974 ⊥ T' →
      aux_sym_6091.aux_sym_4569 N ((D : ℤ) • (v - c • b) - AuxNs283 P' (v - c • b)) ∧ ∀ χ : AuxNs4330 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + auxDef_12835 v b - c • n)).trace := by
  obtain ⟨u', h_step_14589, aux_sym_6253⟩ := ((E.aux_sym_7594.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N aux_sym_3759
  let φ := Int.castRingHom (ZMod N)
  have aux_sym_3308 : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := aux_decl_314 (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : AuxNs196 _ ℤ).map φ = (_ : AuxNs196 _ ℤ).map φ := aux_sym_918.aux_sym_4059.1 (aux_sym_6253 N aux_sym_3759)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : AuxNs196 _ ℤ).map φ = (_ : AuxNs196 _ ℤ).map φ := aux_sym_918.aux_sym_4059.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, eq_of_matrix_lem_712, map_J] at this)
  have cm : ∀ w, AuxNs283 (P'.map φ) (aux_sym_8626 ((u N).map φ) * w) = aux_sym_8626 ((u N).map φ) * AuxNs283 (P.map φ) w := fun w => by
    have : (aux_sym_2926 (Fin r) (aux_sym_8626 (u N)) * P).map φ = (P' * aux_sym_2926 (Fin r) (aux_sym_8626 (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((aux_sym_3308 _).1 (hP N aux_sym_3759 i j)))
    rw [Matrix.map_mul, Matrix.map_mul, aux_sym_2926, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← aux_lem_22582, ← aux_lem_22582, ← aux_sym_4819, ← aux_sym_4819]
    exact congrArg (AuxNs283 · w) this.symm
  have aux_sym_5578 : ∀ χ X : AuxNs4330 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← aux_sym_1426, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((aux_sym_1426 (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (aux_sym_3308 _).2 ?_, aux_sym_9334 (u N), aux_sym_8803 (u N) + (aux_sym_8803 (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', aux_sym_5223⟩ := lift N (u₁ * y.map φ)
    rw [aux_sym_1426, aux_eq_lem_9871, aux_eq_lem_10686, aux_eq_lem_10686, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← aux_sym_5223, cm, cm, aux_eq_lem_14233 h1, ← aux_eq_lem_10686, ← aux_eq_lem_10686, ← aux_eq_lem_9871]
    refine aux_sym_5578 χ _ h ?_
    rw [aux_eq_lem_9871, aux_eq_lem_10686, aux_eq_lem_10686]
    exact t.2.2.2 _ ((hB _).2 (of_matrix_lem_190 pp _)) _ ((hB _).2 (of_matrix_lem_190 pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.aux_sym_7594.2.2 g r _ _ _ _ ⊥ h_step_14589 fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N aux_sym_3759
    (auxDef_9916 c v X) ⟨h, by
      rw [show aux_sym_345 (auxDef_9916 c v X) = aux_sym_241 _ 0 _ _ from aux_eq_lem_10075 (Int.castRingHom ℚ) c v X,
        ((E.aux_sym_2765.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.aux_sym_2765.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (aux_lem_18736 E T hA))
  have e1 : (aux_sym_9334 A).map (Int.castRingHom ℚ) = w := (congrArg aux_sym_9334 eA).trans (Matrix.ext fun _ _ => aux_eq_lem_305 ..)
  have e2 : (aux_sym_8803 A).map (Int.castRingHom ℚ) = S := (congrArg aux_sym_8803 eA).trans (Matrix.ext fun _ _ => aux_eq_lem_305 ..)
  have aux_sym_7858 : AuxNs283 P (aux_sym_9334 A) = (D : ℤ) • aux_sym_9334 A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [aux_eq_lem_10686, eq_of_matrix_lem_712, e1, map_natCast]; exact iff_of_matrix_lem_22.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : AuxNs196 _ ℤ).map φ = (_ : AuxNs196 _ ℤ).map φ := aux_sym_918.aux_sym_4059.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, aux_eq_lem_10075] at this)
  have aux_sym_1252 : (v - c • aux_sym_9334 (u N)).map φ = aux_sym_8626 ((u N).map φ) * (aux_sym_9334 A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), eq_of_matrix_lem_712]; exact r1
  refine ⟨fun i j => (aux_sym_3308 _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (aux_sym_3308 _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), eq_of_matrix_lem_712, aux_eq_lem_10686, aux_sym_1252, cm, ← aux_eq_lem_10686, aux_sym_7858, eq_of_matrix_lem_712, Matrix.mul_smul, sub_self]
  · rw [aux_sym_1426, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), eq_of_matrix_lem_712, aux_eq_lem_9871,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (aux_sym_5578 χ _ h (e2 ▸ hS))
end aux_sym_2832.aux_sym_6662
