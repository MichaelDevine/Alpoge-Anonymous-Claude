import Proofs.Padic.PadicMatrixRingHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs6250
open Matrix Finset AuxNs5426 AuxNs5756 aux_sym_6671.L
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {a y : aux_sym_3583 n K} {c : ℕ} {i : ℤ}
theorem aux_iff_lem_1556 : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem aux_lem_27012 (z : aux_sym_9732 L c a) {M : Type} [AddCommGroup M] {f g : aux_sym_3583 n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : aux_sym_3583 n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem aux_sym_4537 {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem aux_eq_lem_5356 (z : aux_sym_9732 L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := aux_sym_4537 fun _ => aux_lem_27012 z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem aux_lem_3856 {A : aux_sym_5046 n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := aux_iff_lem_1556.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, aux_iff_lem_1556.1 m, mulVec_smul])
theorem aux_eq_lem_12426 (z : aux_sym_9732 L c a) {g A : aux_sym_5046 n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := aux_eq_lem_5356 z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (aux_lem_3856 h m), mulVec_smul]
theorem aux_lem_11524 {e : aux_sym_5046 n K} (h : e ∈ aux_sym_5619 L K) (a : aux_sym_3583 n K) : ad L K (e *ᵥ a) = e * ad L K a := aux_sym_4537 fun j => by
  rw [aux_eq_lem_10312, mulVec_mulVec, ← h, ← mulVec_mulVec, aux_eq_lem_10312, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)
theorem sum_eq_lem_722 (h : a ∈ T) (y : aux_sym_3583 n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.aux_sym_7358 a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.aux_sym_7358 a h).2 j).1, smul_comm]
theorem aux_sym_3203 (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((sum_eq_lem_722 R h y).symm.trans (aux_iff_lem_1556.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.aux_sym_3763 j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.aux_sym_3763 k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem aux_le_lem_2128 (h : a ∈ T) (z : aux_sym_9732 L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.aux_sym_3763 j).1 (by
  rw [← (R.aux_sym_3763 j).2.1, aux_eq_lem_5356 z (B := 0) fun i b y m => ((aux_sym_3203 R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : MatrixSumStruct n} {a : aux_sym_3583 n ℂ} {c : ℕ} {u u' : ℂ} {g g' : aux_sym_5046 n ℂ}
theorem aux_lem_15502 (h : AuxNs165 L a u g) (h' : AuxNs165 L a u' g') : AuxNs165 L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem aux_sym_2649 (z : aux_sym_9732 L c a) (h : AuxNs165 L a u g) (h' : AuxNs165 L a u g') : g = g' := aux_eq_lem_5356 z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem aux_lem_23596 (z : aux_sym_9732 L c a) (u0 : u ≠ 0) (h : AuxNs165 L a u g) : aux_sym_10576 L g := fun x =>
  aux_lem_27012 z (f := (AddMonoidHom.mulLeft g).comp (aux_sym_5248 L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (aux_sym_5248 L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => aux_eq_lem_5356 z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (aux_iff_lem_1556.2 (by
        rw [aux_sym_211, aux_iff_lem_1556.1 m, aux_iff_lem_1556.1 m', aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', aux_sym_8511,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem aux_le_lem_10496 (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.aux_sym_2268 _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem aux_le_lem_5662 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.aux_sym_2268 _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.aux_sym_2268 _ _).trans (max_le h a)))
theorem aux_le_lem_10701 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ aux_le_lem_5662 v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact aux_le_lem_5662 v r1 b m
variable (pl : auxDef_3310) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem aux_le_lem_6131 (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem of_matrix_complex_lem_83 {a b : Type} {A : Matrix a b ℂ} (h : AuxNs5577 q A) : aux_sym_8736 v (v.ν q)⁻¹ (A.map σ) := fun i j => aux_le_lem_6131 v pl q0 σ (h i j)
theorem aux_sym_95 : 1 ≤ (v.ν q)⁻¹ := by simpa using aux_le_lem_6131 v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : auxDef_3310) {D : AuxStruct54} {x : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {δ : aux_sym_5046 D.n ℚ} {R : AuxNs2394 D.L (aux_sym_13 𝔱)} {L : AuxStruct297} {q q₁ c : ℕ}
    (aux_sym_638 : aux_sym_9152 x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : aux_sym_3583 D.n ℂ} (h : a ∈ aux_sym_13 𝔱)
    (z : aux_sym_9732 D.L c a) : ∃ g : ℂ → aux_sym_5046 D.n ℂ, ∀ u, u ≠ 0 → AuxNs165 D.L a u (g u) ∧ (∀ s ∈ aux_sym_13 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, aux_sym_1065 F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → matrixComplexDef_135 F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → aux_sym_8736 v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k aux_sym_5336 aux_sym_5555 using aux_le_lem_2128 R h z
  have co : ∀ u, AuxNs165 D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases aux_sym_3203 R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((aux_sym_5555 j).symm.trans e)]
    have e' := (aux_iff_lem_1556.1 m).symm.trans (sum_eq_lem_722 R h y)
    simp only [aux_sym_5555, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.aux_sym_3763 j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => AuxNs5499.aux_mem_lem_379 aux_sym_638.pt.2.2 t r ?_ ?_⟩, fun v σ r aux_sym_6612 b i j => ?_⟩⟩
  · have e := aux_sym_2649 z (aux_lem_15502 (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨aux_lem_23596 z u0 (co _), aux_lem_23596 z (inv_ne_zero u0) (co _)⟩,
      aux_iff_lem_443.2 fun w m => aux_eq_lem_12426 z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((aux_sym_638.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.aux_sym_6568 := fun l => R.inj _ _ fun s m => by rw [((R.aux_sym_7358 s m).2 _).2, ((R.aux_sym_7358 s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (aux_sym_638.pr l).2.2.2.2.1, show k (R.aux_sym_6568 l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← aux_sym_5555, ← aux_sym_5555, ((R.aux_sym_7358 a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact aux_le_lem_93 _ (mul_nonneg aux_sym_6612 (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (aux_sym_5336 l)) (of_matrix_complex_lem_83 v pl q0 σ (aux_lem_16816 (aux_sym_638.pr l).2.1 d) i j) (v.ν.nonneg _) aux_sym_6612)
section
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) {m : Type}
theorem eq_of_matrix_lem_109 {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (aux_sym_9701 A).map σ = aux_sym_9701 A := ext fun _ _ => map_ratCast σ _
theorem aux_eq_lem_11993 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : aux_sym_9701 (A * B) = aux_sym_9701 A * aux_sym_9701 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_lem_13646 {n : ℕ} : aux_sym_9701 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem sum_eq_of_matrix_complex_lem_25 (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem aux_eq_lem_11069 {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * aux_sym_9701 A = b.J' * aux_sym_9701 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((sum_eq_of_matrix_complex_lem_25 b (aux_sym_9701 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← eq_of_matrix_lem_109 A σ, ← eq_of_matrix_lem_109 B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (sum_eq_of_matrix_complex_lem_25 b (aux_sym_9701 B)).symm))
theorem aux_eq_lem_8212 : b.J' * aux_sym_9701 (aux_sym_7081 ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.aux_sym_4775.2.2.2.1
  simp only [← Matrix.mul_assoc, b.aux_sym_4775.1, b.aux_sym_4775.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem complex_eq_lem_313 (e : ε ∈ aux_sym_5619 D.L ℂ) (y : aux_sym_3583 D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((aux_lem_11524 b.aux_sym_4775.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.aux_sym_4775.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.aux_sym_4775.1, b.aux_sym_4775.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.aux_sym_4775.2.2.1]
theorem aux_sym_2220 {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem aux_sym_158 (pl : auxDef_3310) {l : aux_sym_7730} (v : aux_sym_360 l) {r : ℝ} (aux_sym_6612 : 0 ≤ r) {X : aux_sym_5046 D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : aux_sym_5046 D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ aux_sym_8736 v.toVal r (Y - 1)) : aux_sym_8736 (aux_sym_10744 l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : aux_sym_8736 v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [sum_eq_of_matrix_complex_lem_25 b (_ - 1), Matrix.sum_apply]
    refine aux_le_lem_93 _ (by positivity) fun σ _ => (of_matrix_complex_lem_83 _ pl b.aux_sym_10091.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (of_matrix_complex_lem_83 _ pl b.aux_sym_10091.2.1 σ b.rat.2.2.2.1) aux_sym_6612 p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (of_matrix_lem_337 this (le_max_left _ _)).add (of_matrix_lem_337 aux_lem_25994 (le_max_right _ _)) i j)
end
end aux_sym_6671.aux_sym_6929.AuxNs6250
