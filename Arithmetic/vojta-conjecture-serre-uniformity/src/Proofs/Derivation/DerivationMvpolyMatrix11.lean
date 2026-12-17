module

public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4
open Fintype (card)

private def aux_sym_302 (a : ℕ) : ℕ := a + 4 + aux_sym_4185 (2 * a + 4) 1

private theorem aux_le_lem_7134 (a : ℕ) : 3 * aux_sym_302 a + 1 ≤ aux_sym_4185 a 2 := by
  unfold aux_sym_302 aux_sym_4185
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem aux_le_lem_8604 (a : ℕ) : 4 ≤ aux_sym_302 a := by
  unfold aux_sym_302
  omega

private theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem aux_lem_349 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    mvpolyCoeffSumDef_18 (u • P) = mvpolyCoeffSumDef_18 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, eq_of_mvpoly_lem_133, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem mvpoly_eq_lem_168 {ι : Type} (i : ι) : mvpolyCoeffSumDef_18 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, aux_lem_10125]
  rfl

private theorem mvpoly_det_le_of_matrix_lem_8 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, mvpolyCoeffSumDef_18 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    mvpolyCoeffSumDef_18 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, mvpolyCoeffSumDef_18 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(aux_lem_349 _ _).1]
          exact (prod_le_of_mvpoly_finset_lem_3 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(aux_lem_349 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

private theorem submodule_lin_indep_eq_lem_6 {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, h_step_26873]

private theorem det_ne_zero_lem_26 {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_step_26873⟩ := submodule_lin_indep_eq_lem_6 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_step_21558, h_step_27437⟩ := submodule_lin_indep_eq_lem_6 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card h_step_21558
    rw [h_step_27437, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := h_step_21558
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [h_step_26873]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem le_of_matrix_det_lem_16 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have h_step_21558 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card h_step_21558, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem aux_lem_18910 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, aux_sym_6395, h_step_26873⟩ := det_ne_zero_lem_26 N
  refine ⟨r, f, e, aux_sym_6395, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact h_step_26873 m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem finset_sum_eq_zero_lem_2 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ aux_sym_2504 : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ aux_sym_2504, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ aux_sym_2504, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun aux_sym_2504 => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ aux_sym_2504, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨aux_sym_2504, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_step_50015 : P aux_sym_2504 := (Finset.mem_filter.1 hF).2
  refine ⟨aux_sym_2504, h_step_50015, fun x hx h0 => ?_⟩
  by_contra aux_sym_8036
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 aux_sym_8036
  have h_step_54402 : i ∉ aux_sym_2504 := fun h => hi (h0 i h)
  have hPi : P (insert i aux_sym_2504) := by
    intro t
    obtain ⟨w, hw, h_step_35565⟩ := h_step_50015 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_step_35565 f hf, h0 f hf]
  have := hmax (insert i aux_sym_2504) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem h_step_54402] at this
  omega

private theorem sum_eq_lem_245 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem aux_sym_6400 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_sym_290 : 𝒢.z.val 0 = 0 := by
  rw [aux_sym_6400 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact aux_sym_6400 𝒢 (h i j)⟩

private theorem det_eq_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, aux_sym_6589⟩ := lift 𝒢 M h
  have aux_sym_6395 : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨aux_sym_6395 ▸ M'.det.2, ?_⟩
  rw [aux_sym_6589, aux_sym_6400 𝒢 (aux_sym_6395 ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext aux_sym_6395.symm

variable {𝒢}

private theorem aux_lem_15859 {a X L L' : ℕ} (h : 𝒢.AuxNs1374 a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + aux_sym_4185 a 2) :
    𝒢.AuxNs1374 a X L' 0 := by
  obtain ⟨hs, h_step_4123, hX, hH⟩ := h
  have aux_sym_2965 := aux_sym_7553 (show L' + aux_sym_4185 a 0 ≤ L + aux_sym_4185 a 2 by simpa [aux_sym_4185] using hL')
  exact ⟨hs, h_step_4123.trans hL, hX, fun H h_step_8519 aux_sym_4595 =>
    hH H h_step_8519 ⟨aux_sym_4595.1.trans aux_sym_2965, aux_sym_4595.2.trans (Nat.pow_le_pow_right (by omega) aux_sym_2965)⟩⟩

variable [CharZero F]

private theorem aux_sym_8761 (hR : derivationMvpolyLogDef) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.aux_sym_8954 X L f) :
    𝒢.aux_sym_8954 X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem aeval_of_mvpoly_card_lem (hR : derivationMvpolyLogDef) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.aux_sym_8954 X L (y l))
    (P : MvPolynomial ι ℤ) (aux_sym_8921 : P.totalDegree ≤ a + 2) (aux_sym_2961 : mvpolyCoeffSumDef_18 P ≤ (a + 2) ^ (a + 2)) :
    𝒢.aux_sym_8954 X (L + aux_sym_302 a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have h_step_41736 : aux_sym_270 X (size (L + a + 4)) P := by
    refine ⟨aux_sym_8921.trans ((Nat.le_mul_self _).trans hN), aux_sym_2961.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => aux_sym_8761 hR hX (by omega) (hy l)) h_step_41736
  have he : L + aux_sym_302 a = L + a + 4 + aux_sym_4185 (2 * a + 4) 1 := by unfold aux_sym_302; ring
  rwa [he]

private theorem aux_lem_32595 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.aux_sym_8954 X (L + aux_sym_302 a) 0 := by
  simpa using aeval_of_mvpoly_card_lem hR hs h_step_4123 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [mvpoly_eq_zero_lem_60])

private theorem aux_lem_16731 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.aux_sym_8954 X (L + aux_sym_302 a) 1 := by
  simpa using aeval_of_mvpoly_card_lem hR hs h_step_4123 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [mvpoly_eq_lem_190]; exact Nat.one_le_pow _ _ (by omega))

private theorem aux_lem_30819 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X L f) (hg : 𝒢.aux_sym_8954 X L g) : 𝒢.aux_sym_8954 X (L + aux_sym_302 a) (f * g) := by
  have h := aeval_of_mvpoly_card_lem hR hs h_step_4123 hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (le_of_mvpoly_lem_131 _ _).trans ?_
    rw [mvpoly_eq_lem_168, mvpoly_eq_lem_168]
    exact Nat.one_le_pow _ _ (by omega)

private theorem det_lem_30 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.aux_sym_8954 X L (M i j)) :
    𝒢.aux_sym_8954 X (L + aux_sym_302 a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := mvpoly_det_le_of_matrix_lem_8 P fun i j => by
    simp only [P, Matrix.of_apply, mvpoly_eq_lem_168, totalDegree_X, le_refl, and_self]
  have h := aeval_of_mvpoly_card_lem hR hs h_step_4123 hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc mvpolyCoeffSumDef_18 P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_lem_26386 (hR : derivationMvpolyLogDef) {a X L L' : ℕ} (h : 𝒢.AuxNs1374 a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + aux_sym_4185 a 2) {f : 𝒢.K} (hf : 𝒢.aux_sym_8954 X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.aux_sym_8954 X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (aux_lem_15859 h hL hL') hf

private theorem aux_eq_lem_2247 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hr : 𝒢.AuxNs1374 a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.aux_sym_8954 X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, h_step_4123, hX, _⟩ := hr
  have hb := aux_le_lem_7134 a
  have h_step_2030 : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e h_step_52044
    refine ⟨(det_eq_of_matrix_lem_29 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (aux_lem_26386 hR hr (Nat.le_add_right L (aux_sym_302 a)) (by omega)
      (det_lem_30 hR hs h_step_4123 hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := aux_lem_18910 M
  obtain ⟨r', f', e', h_step_48525, h2'⟩ := aux_lem_18910 (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (le_of_matrix_det_lem_16 M f e h1).trans (rank_le_card_width M)
  have h_step_39528 : r' ≤ card ν := (le_of_matrix_det_lem_16 _ f' e' h_step_48525).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (le_of_matrix_det_lem_16 M f' e' fun h0 => h_step_48525 ?_)
    rw [(h_step_2030 r' f' e' h_step_39528).1, h0, aux_sym_290]
  · exact h2.trans (le_of_matrix_det_lem_16 _ f e (by rw [(h_step_2030 r f e hr1).1]; exact (h_step_2030 r f e hr1).2 h1))

private theorem aux_decl_437 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hr : 𝒢.AuxNs1374 a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.aux_sym_8954 X L (M i j)) :
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) M.det ∧ (∀ i j, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, h_step_4123, hX, _⟩ := hr
  have hb := aux_le_lem_7134 a
  have h4 := aux_le_lem_8604 a
  have aux_sym_6395 := det_lem_30 hR hs h_step_4123 hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have h_step_35170 := (det_eq_of_matrix_lem_29 𝒢 M hA).2
  have h_step_19841 : ∀ i j, 𝒢.aux_sym_8954 X (L + 3 * aux_sym_302 a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact aux_sym_8761 hR hX (by omega) (aux_lem_32595 hR hs h_step_4123 hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (aux_lem_26386 hR hr (Nat.le_add_right L (aux_sym_302 a)) (by omega) aux_sym_6395).2
      have hadj : 𝒢.aux_sym_8954 X (L + aux_sym_302 a + aux_sym_302 a) (M.updateRow j (Pi.single i 1)).det := by
        refine det_lem_30 hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [aux_lem_16731 hR hs h_step_4123 hX, aux_lem_32595 hR hs h_step_4123 hX]
        · exact aux_sym_8761 hR hX (by omega) (hM _ _)
      have := aux_lem_30819 hR hs (by omega) hX (aux_sym_8761 hR hX (by omega) hi) hadj
      exact aux_sym_8761 hR hX (by omega) this
  refine ⟨aux_sym_8761 hR hX (by omega) aux_sym_6395, fun i j => aux_sym_8761 hR hX (by omega) (h_step_19841 i j), ?_⟩
  by_cases hd : M.det = 0
  · have h_step_18110 : (M.map 𝒢.z.val).det = 0 := by rw [h_step_35170, hd, aux_sym_290]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [h_step_18110]; exact not_isUnit_zero)]
    ext i j
    simp [aux_sym_290]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', h_step_12914⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', h_step_54789⟩ := lift 𝒢 M⁻¹ fun i j => (h_step_19841 i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [h_step_12914, h_step_54789, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem eq_zero_of_derivation_lem_36 (hR : derivationMvpolyLogDef) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem sum_eq_lem_134 (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [sum_eq_lem_245]
  simp [𝒢.dual]

private theorem aux_eq_zero_lem_20 (hR : derivationMvpolyLogDef) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (aux_sym_6589 : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := eq_zero_of_derivation_lem_36 hR _ fun i => by rw [sum_eq_lem_245]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 aux_sym_6589 c h0 b

private theorem aux_lem_451 (hR : derivationMvpolyLogDef) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (aux_sym_6589 : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let aux_sym_8736 : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (aux_sym_8736 ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := aux_eq_zero_lem_20 hR v aux_sym_6589 c fun i => by
      have := congrFun hc i
      simpa [aux_sym_8736, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem sum_eq_of_card_lem (hR : derivationMvpolyLogDef) {a X L L₁ : ℕ} (hr : 𝒢.AuxNs1374 a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * aux_sym_302 a + 1 ≤ L + aux_sym_4185 a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.aux_sym_8954 X L₁ (A m j)) (hb : ∀ m, 𝒢.aux_sym_8954 X L₁ (b m))
    (h_step_2799 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.aux_sym_8954 X (L₁ + 2 * aux_sym_302 a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, h_step_4123, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := h_step_2799
  obtain ⟨r, f, e, aux_sym_6395, h_step_26873⟩ := det_ne_zero_lem_26 A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' h_step_3248
    by_contra aux_sym_8036
    exact aux_sym_6395 (Matrix.det_zero_of_column_eq aux_sym_8036 fun i => by simp [M, h_step_3248])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have aux_sym_10077 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ aux_sym_6395]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have aux_sym_1515 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [aux_sym_1515]
      have hd := det_lem_30 hR hs (h_step_4123.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (aux_lem_26386 hR hr (by omega) (by omega) hd).2
      have hn := det_lem_30 hR hs (h_step_4123.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := aux_lem_30819 hR hs (by omega) hX hi (aux_sym_8761 hR hX (by omega) hn)
      exact aux_sym_8761 hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact aux_sym_8761 hR hX (by omega) (aux_lem_32595 hR hs (h_step_4123.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (h_step_26873 m)
    have aux_sym_8385 : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [aux_sym_8385, ← hc', aux_sym_8385]
    simp only [aux_sym_10077, hc']

private theorem aux_decl_127 (hR : derivationMvpolyLogDef) {a X L : ℕ} (hr : 𝒢.AuxNs1374 a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (h_step_31574 : 𝒢.aux_sym_311 X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.aux_sym_8954 X L (A m i)) (h_step_3190 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.aux_sym_311 X (L + aux_sym_4185 a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, h_step_4123, hX, _⟩ := hr
  have hb := aux_le_lem_7134 a
  obtain ⟨aux_sym_2504, hsurj, hinj⟩ := finset_sum_eq_zero_lem_2 A
  have hw : ∀ f : aux_sym_2504, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.aux_sym_8954 X (L + aux_sym_302 a + 2 * aux_sym_302 a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : aux_sym_2504, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.aux_sym_8954 X (L + aux_sym_302 a) 0 := aux_lem_32595 hR hs h_step_4123 hX
    have h1 : 𝒢.aux_sym_8954 X (L + aux_sym_302 a) 1 := aux_lem_16731 hR hs h_step_4123 hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, h_step_12045⟩ := sum_eq_of_card_lem hR hr (L₁ := L + aux_sym_302 a) (by omega) (by omega) (μ := μ ⊕ aux_sym_2504)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [aux_sym_8761 hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using h_step_12045 (.inl m), fun f' => by simpa using h_step_12045 (.inr f')⟩
  choose w h_step_40115 h_step_16462 h_step_35565 using hw
  let U : aux_sym_2504 → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => sum_eq_lem_134 (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have h_step_40601 : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => h_step_3190 m b
    · exact fun m => by simp only [hUT]; exact h_step_16462 f m
  have h_step_31236 : ∀ d ∈ t₀, ∀ i, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact aux_sym_8761 hR hX (by omega) (h_step_31574.2 b i)
    · rw [hUT]
      exact aux_sym_8761 hR hX (by omega) (h_step_40115 f i)
  have h_step_23809 : Function.Injective v := h_step_31574.1.injective
  obtain ⟨B, hBt, hsB, h_step_20935, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff h_step_23809).2 h_step_31574.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have h_step_55736 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have h_step_21209 : Function.Injective (Sum.elim v u) :=
    h_step_23809.sumElim h_step_55736 (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff h_step_21209).1 (by rw [hrange]; exact hB)
  have h_step_26873 : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 h_step_20935)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => h_step_31236 _ (hmem b) i⟩, fun d => ?_⟩
  rw [h_step_26873]
  refine ⟨fun hd => Submodule.span_le.2 h_step_40601 hd, fun hd => ?_⟩
  · have aux_sym_4200 : d = ∑ f : aux_sym_2504, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : aux_sym_2504, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact eq_zero_of_derivation_lem_36 hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, sum_eq_lem_245, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h_step_16462 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : aux_sym_2504 => h_step_35565 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [aux_sym_4200]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem aux_sym_10030 : auxDef_13148 := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, h_step_4123, hX, _⟩ := hr
  have hb := aux_le_lem_7134 a
  refine ⟨fun μ ν _ _ M hν hM => Germ.aux_eq_lem_2247 hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.aux_decl_437 hR hr M hμ hM, fun κ _ v aux_sym_6589 => ?_⟩
  have hκ := Germ.aux_lem_451 hR v aux_sym_6589.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA h_step_3190 => Germ.aux_decl_127 hR hr v aux_sym_6589 μ A hA h_step_3190⟩
  obtain ⟨c', hc', heq⟩ := Germ.sum_eq_of_card_lem hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => aux_sym_6589.2 b i) hc
    ⟨c, fun i => by rw [sum_eq_lem_245]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.aux_eq_zero_lem_20 hR v aux_sym_6589.1 _ fun i => by
    have h := heq i
    rw [sum_eq_lem_245] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.aux_sym_8761 hR hX (by omega) (hc' b)

end aux_sym_5167.V.AuxNs1303
