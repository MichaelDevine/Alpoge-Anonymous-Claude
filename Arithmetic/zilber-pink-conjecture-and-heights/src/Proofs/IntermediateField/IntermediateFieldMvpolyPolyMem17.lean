import Proofs.Matrix.MatrixFinrankRingHom
import Proofs.Measure.MeasureMvpolyPoly22
import Proofs.Matrix.MatrixDetFinrank20
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Complex MvPolynomial
open aux_sym_7836 (AuxNs5604)
open W (AuxNs188 aux_sym_1830 AuxNs173 Le)
open W.aux_sym_3091
open E (AuxStruct297)
open scoped IntermediateField
variable {κ ι : Type} {B B' H : ℝ} {w w' p : ℕ} {a a' s : ℂ} {b : κ → ℂ}

theorem aux_sym_2712 {O : ValuationSubring ℂ} (h : IsIntegral O a) : a ∈ O :=
  let ⟨b, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 h; e ▸ b.2
theorem aux_lem_19358 (O : ValuationSubring ℂ) (h : IsIntegral ℤ a) : a ∈ O := aux_sym_2712 h.tower_top
theorem aux_lem_4247 (h : ∀ O : ValuationSubring ℂ, a ∈ O) : IsIntegral ℤ a := by
  by_contra n
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := a)
    (R := (integralClosure ℤ ℂ).toSubring) n
  exact hV (h V)
theorem of_ring_hom_complex_lem_44 (h : aux_sym_1830 B a) (σ : ℂ ≃+* ℂ) : aux_sym_1830 B (σ a) := ⟨h.1.map σ.toRingHom.toIntAlgHom, fun φ => h.2 (σ.trans φ)⟩
theorem aux_lem_31490 (aux_sym_6643 : 0 < w) (aux_sym_9577 : 0 ≤ B) (h : aux_sym_1830 B (a ^ w)) : aux_sym_1830 B a := ⟨h.1.of_pow aux_sym_6643, fun σ => by
  have := h.2 σ
  rw [map_pow, norm_pow] at this
  exact le_of_pow_le_pow_left₀ aux_sym_6643.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp aux_sym_9577) aux_sym_6643.ne'))⟩
def aux_sym_9773 (v : AuxNs5604 p) : ValuationSubring ℂ where
  carrier := {z | v.ν z ≤ 1}
  mul_mem' x y := (map_mul _ _ _).trans_le (mul_le_one₀ x (v.ν.nonneg _) y)
  one_mem' := v.ν.map_one.le
  add_mem' x y := (v.aux_sym_2268 _ _).trans (max_le x y)
  zero_mem' := v.ν.map_zero.trans_le zero_le_one
  neg_mem' x := (v.ν.map_neg _).trans_le x
  mem_or_inv_mem' z := (le_total (v.ν z) 1).imp id fun h => (map_inv₀ v.ν z).trans_le (inv_le_one_of_one_le₀ h)
theorem aux_le_lem_6131 (v : AuxNs5604 p) (h : IsIntegral ℤ a) : v.ν a ≤ 1 := aux_lem_19358 (aux_sym_9773 v) h
theorem aux_lem_13091 (v : AuxNs5604 p) {n : ℕ} (n0 : n ≠ 0) : 1 ≤ n * v.ν n := by
  obtain ⟨j, m, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p v.hp.1.ne_one
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 (v.hp.1.coprime_iff_not_dvd.2 d)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have z : ∀ (x : ℤ) c, v.ν (x * c) ≤ v.ν c := fun x c => (map_mul _ _ _).trans_le
    (mul_le_of_le_one_left (v.ν.nonneg _) (intCast_mem (aux_sym_9773 v) x))
  have := v.aux_sym_2268 (x * p) (y * m)
  rw [show (x * p + y * m : ℂ) = 1 by exact_mod_cast e, map_one] at this
  have m1 := ((le_max_iff.1 this).resolve_left ((z _ _).trans_lt (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ p1))).not_ge).trans
    (z _ _)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, map_mul, map_pow, v.hp.2, mul_mul_mul_comm, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow, one_mul]
  exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (right_ne_zero_of_mul n0))) m1
theorem aux_sym_2804 (aut : aux_sym_9078.F.auxDef_11238) (K : Type) {L : Type} [Field K] [CharZero K] [Countable K] [Field L] [Algebra K L] [Algebra K ℂ]
    [FiniteDimensional K L] (f : L →ₐ[K] ℂ) {g : L} (aux_sym_6713 : g ≠ 0) : ∃ (n : K) (σ : Fin (Module.finrank K L) → ℂ ≃+* ℂ),
    0 < Module.finrank K L ∧ n ≠ 0 ∧ algebraMap K ℂ n = ∏ i, σ i (f g) ∧ (∃ i, σ i (f g) = f g) ∧
      ∀ i x, σ i (algebraMap K ℂ x) = algebraMap K ℂ x := by
  haveI : Countable L := (Module.finBasis K L).equivFun.injective.countable
  choose σ hσ using fun τ : L →ₐ[K] ℂ => W.AuxNs6496.aux_decl_782 aut (f : L →+* ℂ) τ (RingHom.injective _) (RingHom.injective _)
  let e := Fintype.equivFinOfCardEq (AlgHom.card K L ℂ)
  exact ⟨_, fun i => σ (e.symm i), Module.finrank_pos, Algebra.norm_ne_zero_iff.2 aux_sym_6713,
    (Algebra.norm_eq_prod_embeddings K ℂ g).trans (Fintype.prod_equiv e.symm _ _ fun i => hσ _ g).symm,
    ⟨e f, (congrArg (σ · (f g)) (e.symm_apply_apply f)).trans (hσ f g)⟩, fun i x =>
      (congrArg _ (f.commutes x).symm).trans ((hσ _ _).trans ((e.symm i).commutes x))⟩
theorem prod_le_of_complex_finset_lem (v : AuxNs5604 p) (t : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ t, IsIntegral ℤ (f i)) {i : ι} (m : i ∈ t) :
    v.ν (∏ i ∈ t, f i) ≤ v.ν (f i) := by
  classical
  rw [← Finset.mul_prod_erase t f m, map_mul]
  exact mul_le_of_le_one_right (v.ν.nonneg _) (aux_le_lem_6131 v (.prod _ fun j q => h j (Finset.mem_of_mem_erase q)))
theorem aux_sym_781 (aut : aux_sym_9078.F.auxDef_11238) (k : AuxStruct297) [FiniteDimensional ℚ k] (v : AuxNs5604 p) {t : ℝ} (a0 : a ≠ 0) (h : aux_sym_1830 B a)
    (l : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → v.ν (σ a) ≤ Real.exp (-t)) : t ≤ Module.finrank ℚ k * B := by
  haveI := IntermediateField.adjoin.finiteDimensional (h.1.tower_top : IsIntegral k a)
  haveI : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  obtain ⟨c, σ, aux_sym_6612, c0, e1, -, hσ⟩ := aux_sym_2804 aut k k⟮a⟯.val (g := IntermediateField.AdjoinSimple.gen k a)
    fun z => a0 (congrArg Subtype.val z)
  obtain ⟨q, ρ, -, n0, e2, ⟨i, hi⟩, -⟩ := aux_sym_2804 aut ℚ k.val c0
  generalize Module.finrank k k⟮a⟯ = r at σ aux_sym_6612 e1 hσ
  replace e1 : k.val c = ∏ i, σ i a := e1
  have h1 := aux_decl_100 Finset.univ _ _ fun i _ => of_ring_hom_complex_lem_44 h (σ i)
  have l1 := (map_prod v.ν _ _).trans_le (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => v.ν.nonneg _)
    fun i _ => l (σ i) fun x m => hσ i ⟨x, m⟩)
  rw [← e1] at h1 l1
  have h2 := aux_decl_100 Finset.univ _ _ fun i _ => of_ring_hom_complex_lem_44 h1 (ρ i)
  have aux_sym_1247 := (prod_le_of_complex_finset_lem v _ (fun i _ => (of_ring_hom_complex_lem_44 h1 (ρ i)).1) (Finset.mem_univ i)).trans ((congrArg v.ν hi).trans_le l1)
  rw [← e2] at h2 aux_sym_1247
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 h2.1)
  have aux_sym_2187 := h2.2 (.refl ℂ)
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, eq_intCast, map_intCast,
    norm_intCast, ← Real.exp_nat_mul] at aux_sym_1247 aux_sym_2187 n0
  have aux_sym_3490 := aux_lem_13091 v (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 n0))
  rw [Nat.cast_natAbs, Int.cast_abs, show v.ν (n.natAbs : ℂ) = v.ν n by
    rcases Int.natAbs_eq n with z | z <;> (conv_rhs => rw [z]) <;> simp] at aux_sym_3490
  have aux_sym_10256 := aux_sym_3490.trans (mul_le_mul aux_sym_2187 aux_sym_1247 (v.ν.nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff] at aux_sym_10256
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 aux_sym_6612)

variable [Fintype κ]
theorem of_complex_lem_918 {A : Type} {X : Set A} {a : A → ℂ} {b : A → κ → ℂ} (h : AuxNs188 X B w a b) {y : A} (hy : y ∈ X) :
    Le B w (a y) (b y) := by
  obtain ⟨P, m, c, z, l⟩ := h
  refine ⟨fun O ρ q => ?_, fun φ => l φ _ _ ?_⟩
  · obtain ⟨Q, e, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O ℂ)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, eval_mem (fun μ _ => aux_lem_19358 O ((c n).2 μ)) q⟩,
        (Polynomial.coeff_map (p := P) (eval fun i => ρ * b y i) n).symm⟩) (m.map (eval fun i => ρ * b y i))
    refine aux_sym_2712 ⟨Q, m', ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, e, ← Polynomial.eval₂_eq_eval_map]
    exact (W.AuxNs6496.aux_sym_3318 (RingHom.id ℂ) (fun n => (c n).1) ρ _ _).trans (mul_eq_zero_of_right _ (z y hy))
  · rw [show eval₂Hom φ.toRingHom (φ ∘ b y) = φ.toRingHom.comp (eval (b y)) from ringHom_ext (by simp) (by simp)]
    exact (Polynomial.hom_eval₂ P _ φ.toRingHom _).symm.trans ((congrArg _ (z y hy)).trans (map_zero _))
theorem aux_lem_563 (h : Le B w a b) (h' : Le B' w' a' b) : Le (B + B') (w + w') (a * a') b :=
  ⟨fun O ρ q => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h.1 O ρ q) (h'.1 O ρ q), fun φ => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 φ) (h'.2 φ) (norm_nonneg _) (by positivity)⟩
theorem prod_of_finset_lem (t : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ t, Le B w (f i) b) : Le (t.card * B) (t.card * w) (∏ i ∈ t, f i) b := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨fun O _ _ => by simp, fun _ => by simp⟩
  | cons i t n ih =>
    rw [Finset.prod_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_one_mul, mul_comm (f i)]
    exact aux_lem_563 (ih fun j q => h j (Finset.mem_cons_of_mem q)) (h i (Finset.mem_cons_self _ _))
theorem aux_lem_194 (h : Le B w a b) (n : ℕ) : Le (n * B) (n * w) (a ^ n) b := by
  simpa using prod_of_finset_lem (Finset.range n) fun _ _ => h
theorem aux_lem_6993 (h : Le B w a b) (s : ℂ) : Le B w (s ^ w * a) (s • b) :=
  ⟨fun O ρ q => by rw [← mul_assoc, ← mul_pow]; exact h.1 O _ fun i => mul_assoc ρ s _ ▸ q i, fun φ => by
    rw [show φ ∘ (s • b) = φ s • φ ∘ b from funext fun _ => map_mul φ _ _, map_mul, map_pow, norm_mul, norm_smul, mul_pow,
      norm_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2 φ) (by positivity)⟩
theorem of_ring_hom_complex_lem_24 (h : Le B w a b) (σ : ℂ ≃+* ℂ) : Le B w (σ a) (σ ∘ b) :=
  ⟨fun O ρ q => by simpa using h.1 (O.comap σ.toRingHom) (σ.symm ρ) fun i => by simpa using q i,
    fun φ => h.2 (σ.trans φ)⟩
theorem aux_lem_2106 (h : Le B w a b) (h' : ∀ i, aux_sym_1830 H (s * b i)) : aux_sym_1830 (B + w * H) (s ^ w * a) :=
  ⟨aux_lem_4247 fun O => h.1 O s fun i => aux_lem_19358 O (h' i).1, fun φ => ((aux_lem_6993 h s).2 φ).trans (by
    rw [Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2
      fun i => (h' i).2 φ) w) (Real.exp_pos _).le)⟩
theorem aux_le_lem_9233 (v : AuxNs5604 p) (h : Le B w a b) (aux_sym_3389 : b ≠ 0) : v.ν a ≤ (⨆ i, v.ν (b i)) ^ w := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 aux_sym_3389
  haveI : Nonempty κ := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => v.ν (b j)
  have aux_sym_3336 := (v.ν.pos n).trans_le (hj i)
  have : v.ν _ ≤ 1 := h.1 (aux_sym_9773 v) (b j)⁻¹ fun i => (map_mul v.ν _ _).trans_le (by
    rw [map_inv₀]; exact inv_mul_le_one_of_le₀ (hj i) aux_sym_3336.le)
  rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos aux_sym_3336 _), mul_one] at this
  exact this.trans (pow_le_pow_left₀ aux_sym_3336.le (le_ciSup (f := fun i => v.ν (b i)) (Finite.bddAbove_range _) j) w)

theorem aux_decl_298 (aut : aux_sym_9078.F.auxDef_11238) : aux_sym_7729 := by
  intro p v k ι κ _ t a b w B H T _ aux_sym_9577 H0 h l
  choose! s s0 hs using fun i q => (h i q).2.2.2
  have z := fun i q => aux_lem_2106 (h i q).2.1 (hs i q)
  have p1 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.2 v.hp.1.two_le
  have := aux_sym_781 aut k v (t := Real.log p * T) (Finset.prod_ne_zero_iff.2 fun i q =>
    mul_ne_zero (pow_ne_zero w (s0 i q)) (h i q).1) (aux_decl_100 t _ _ z) fun σ e => by
      obtain ⟨i, q, l⟩ := l σ e
      rw [map_prod, ← mul_neg, ← Real.rpow_def_of_pos (by positivity)]
      refine (prod_le_of_complex_finset_lem v t (fun i q => (of_ring_hom_complex_lem_44 (z i q) σ).1) q).trans ?_
      rw [map_mul, map_mul, map_pow, map_pow]
      refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
      rw [← mul_assoc, ← mul_pow, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (Real.iSup_nonneg fun _ => by positivity)
        (Real.iSup_le (fun j => by rw [← map_mul, ← map_mul]; exact aux_le_lem_6131 v (of_ring_hom_complex_lem_44 (hs i q j) σ).1) zero_le_one))
  rw [Finset.sum_const, nsmul_eq_mul] at this
  have aux_sym_1247 := Real.log_two_gt_d9.le.trans (Real.log_le_log two_pos p1)
  rcases le_total T 0 with n | n
  · exact n.trans (by positivity)
  · linarith [mul_le_mul_of_nonneg_right aux_sym_1247 n]

end aux_sym_6671.aux_sym_6966.Q
