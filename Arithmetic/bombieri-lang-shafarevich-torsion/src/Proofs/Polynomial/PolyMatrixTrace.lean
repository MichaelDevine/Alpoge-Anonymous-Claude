import Proofs.IntermediateField.IntermediateFieldPolyMatrix
import Proofs.Matrix.MatrixDetComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs297
open Matrix aux_sym_6671 aux_sym_6671.AuxNs165.AuxNs3972 aux_sym_6671.aux_sym_2902.aux_sym_5562 Polynomial
open aux_sym_2859 (aux_sym_3395)

abbrev aux_sym_3459 {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem aux_decl_255 {n R : ℕ} (g : aux_sym_3620.aux_sym_6058 R) (l : n ≤ R) : ∃ c ≤ aux_sym_3620.E 1 R, aux_sym_2312 n c := by
  obtain ⟨c, lc, H⟩ := aux_sym_2859.Z.aux_lem_9389 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : aux_sym_5046 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (aux_sym_7755 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ aux_sym_2859.aux_sym_1099 _ from fun _ => aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (aux_sym_3395 z) (aux_sym_7755 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def aux_sym_9152 (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem aux_sym_5071 {m x : ℕ} {J Q : aux_sym_5046 m ℝ} {B : aux_sym_5046 m ℤ} (j : J * J = -1) (c : J * aux_sym_3459 B = aux_sym_3459 B * J) (p : Q.PosDef) (s : (aux_sym_3459 B)ᵀ * Q = -(Q * aux_sym_3459 B))
    (b : ∀ i j, |B i j| ≤ x) : aux_sym_9152 m x (J * aux_sym_3459 B).trace := by
  let f : aux_sym_5046 m ℝ →+* aux_sym_5046 m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (aux_sym_3459 B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have aux_sym_6746 : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (aux_sym_3459 B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := aux_sym_5617 (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (aux_sym_3459 B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← aeval_lem_16] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨eq_zero_of_complex_lem_71 p s (show aux_sym_9184 (f (aux_sym_3459 B)) μ from e ▸ z), aux_sym_8785 b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← aeval_lem_16, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, aux_sym_6746, aux_sym_6746]
    simp

variable {ι : Type}
theorem aux_sym_62 [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * aux_sym_3459 B = aux_sym_3459 B * J) (p : Q.PosDef)
    (s : (aux_sym_3459 B)ᵀ * Q = -(Q * aux_sym_3459 B)) (b : ∀ i j, |B i j| ≤ x) : aux_sym_9152 m x (J * aux_sym_3459 B).trace := by
  have z : aux_sym_3459 (B.submatrix e e) = (aux_sym_3459 B).submatrix e e := rfl
  have := aux_sym_5071 (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * aux_sym_3459 B).submatrix e e).trace = (J * aux_sym_3459 B).trace from e.sum_comp (J * aux_sym_3459 B).diag] at this

def aux_sym_4537 {n : ℕ} (ε : ι × ι ≃ Fin n) : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem aux_eq_lem_8220 {n : ℕ} (ε : ι × ι ≃ Fin n) (v : aux_sym_3583 n ℚ) (a b : ι) : aux_sym_4537 ε v a b = v (ε (a, b)) := rfl

theorem aux_sym_4680 {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : aux_sym_2859.aux_sym_270 (V : Set (Matrix ι ι ℚ)) x) : aux_sym_2902.AuxNs4273 (V.comap (aux_sym_4537 ε)) x := fun v aux_sym_6589 => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (aux_sym_4537 ε) | ∃ a, v = aux_sym_7755 a ∧ ∀ i, |a i| ≤ x}).map (aux_sym_4537 ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : aux_sym_4537 ε (aux_sym_7755 fun k => z (ε.symm k).1 (ε.symm k).2) = aux_sym_3395 z := Matrix.ext fun a b => by simp [aux_eq_lem_8220, aux_sym_7755, aux_sym_3395]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h aux_sym_6589)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem aux_sym_8430 {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : aux_sym_2902.AuxNs4273 (V.comap (aux_sym_4537 ε)) x) (l : x ≤ y) : aux_sym_2859.aux_sym_270 (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, aux_sym_4537 ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [aux_eq_lem_8220]⟩
  refine Submodule.mem_comap.1 (aux_sym_294 h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem aux_sym_373 (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open aux_sym_9078 aux_sym_3620 in
theorem aux_decl_21 (h R x : ℕ) (τ : aux_sym_3628 h) (U : Submodule ℚ (AuxNs196 h ℚ)) (aux_sym_7269 : aux_sym_3620.aux_sym_6058 R) (hR : 4 * h ≤ R) (hτ : τ ∈ aux_sym_5808 h)
    (hU : ∀ z ∈ U, aux_sym_2941 z ∧ aux_sym_822 τ * toR z = toR z * aux_sym_822 τ) (hs : aux_sym_2859.aux_sym_270 (U : Set (AuxNs196 h ℚ)) x) :
    aux_sym_2859.aux_sym_270 {z | z ∈ U ∧ (aux_sym_822 τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := (aux_lem_18853 h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ aux_sym_6975 h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : aux_sym_6975 h × aux_sym_6975 h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, aux_sym_5653⟩ := aux_decl_255 (n := m * m) (aux_sym_7269.E 1) (aux_sym_10407 aux_sym_7269 (.mul (.aux_decl_256 hm) (.aux_decl_256 hm)))
  rw [aux_eq_lem_9873] at lc
  obtain ⟨A, a1, a2, a3⟩ := aux_sym_425 (aux_sym_4680 ε hs)
  let l : AuxNs196 h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (aux_sym_822 τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, aux_sym_9152 m x (l (aux_sym_4537 ε (aux_sym_7755 (A j)))) := fun j => by
    have z : toR (aux_sym_4537 ε (aux_sym_7755 (A j))) = aux_sym_3459 (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, aux_eq_lem_8220, aux_sym_7755]
    obtain ⟨u1, aux_sym_8753⟩ := hU _ (a2 j)
    have aux_sym_10939 : aux_sym_2941 (toR (aux_sym_4537 ε (aux_sym_7755 (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change aux_sym_9152 m x (aux_sym_822 τ * toR _).trace
    rw [z] at aux_sym_8753 aux_sym_10939 ⊢
    refine aux_sym_62 e aux_sym_7167 aux_sym_8753 aux_sym_725 ?_ fun _ _ => a1 _ _
    rw [aux_sym_2941] at aux_sym_10939
    rw [aux_sym_9078.aux_sym_9137]
    linear_combination (norm := noncomm_ring) -(aux_sym_10939 * aux_sym_822 τ) - J (Fin h) ℝ * aux_sym_8753
  choose q t aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using r
  obtain ⟨G, g1, g2⟩ := aux_sym_6671.AuxNs165.AuxNs3972.rel q aux_sym_1323 aux_sym_1492 (fun p => t p.1 p.2) fun p => aux_sym_4257 p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (aux_le_lem_6896 2 R)
  refine aux_sym_8430 (V := U ⊓ LinearMap.ker l) ε (aux_sym_6671.AuxNs165.AuxNs3972.aux_sym_60 aux_sym_5653 _ A G x _ a1 g1 (fun v aux_sym_6589 => (a3 v).1 aux_sym_6589.1) fun s => ?_) ((aux_sym_373 _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (aux_sym_302 (k := 2) aux_sym_7269 (.add (.mul (.aux_decl_256 hm') (.aux_decl_256 hm')) (.add (.mul (.add (.mul (.pow (.add .aux_sym_373 (.aux_decl_256 hm'))
      (.mul (.mul (.aux_decl_256 hm') (.aux_decl_256 hm')) (.aux_decl_256 hm'))) (.pow (.aux_decl_256 hm') .aux_sym_373)) .aux_sym_373) (.aux_decl_256 lc)) .aux_sym_373))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (aux_sym_4537 ε (s ᵥ* aux_sym_2859.aux_sym_3395 A)) : ℝ) := by
    simp only [aux_sym_10539, map_sum, map_smul, aux_sym_9620, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end aux_sym_9716.P.AuxNs297
