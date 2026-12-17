import Proofs.Matrix.MatrixSubmoduleLinearMapEq55
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def aux_sym_5807 (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • aux_sym_7755 fun i => (c i : ℕ)
def matrixComplexDef_102 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (aux_sym_5807 N c) Θ y
structure AuxNs6468 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, aux_sym_5734 y → matrixComplexDef_102 Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', aux_sym_5734 y → aux_sym_5734 y' → aux_sym_5591 (matrixComplexDef_102 Ω Θ (2 * N) y) (matrixComplexDef_102 Ω Θ (2 * N) y') →
    ∃ v ∈ aux_sym_1357 ι, y' = y + (2 * N : ℂ) • v
  aux_sym_4418 : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, aux_sym_5734 y → MvPolynomial.eval (matrixComplexDef_102 Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, aux_sym_5734 y ∧ aux_sym_5591 (matrixComplexDef_102 Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_8137 {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • aux_sym_5807 N c ∈ aux_sym_1357 ι := by
  rw [aux_sym_5807, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact aux_mem_lem_2402 _
omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_complex_lem_268 {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ aux_sym_1357 ι) : ∃ c m, x = aux_sym_5807 N c + aux_sym_7755 m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [aux_sym_5807, aux_eq_lem_4516, e i, h1, mul_add]
theorem AuxNs6468.aux_sym_82 (F : AuxNs6468 Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : aux_sym_5734 y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, aux_sym_5266 (Dvd.intro _ rfl) (aux_sym_8137 two_pos c), hc⟩
theorem mvpoly_eval_of_complex_lem_18 {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, aux_sym_10343 fun y => f y c) (P : MvPolynomial κ' ℂ) :
    aux_sym_10343 fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using complex_lem_36 a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem mvpoly_ring_hom_eq_lem_15 {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem mvpoly_eval_lem_20 {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_5734.add {x y : ι → ℂ} (hx : aux_sym_5734 x) (hy : aux_sym_5734 y) : aux_sym_5734 (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_5734.aux_sym_60 {x y : ι → ℂ} (hx : aux_sym_5734 x) (hy : aux_sym_5734 y) : aux_sym_5734 (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_5734.aux_decl_448 {x : ι → ℂ} (hx : aux_sym_5734 x) (n : ℕ) : aux_sym_5734 ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def aux_sym_5150 (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem of_matrix_lem_287 (Ω : Matrix ι ι ℤ) : (aux_sym_5150 ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * aux_sym_5150 ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [aux_sym_5150, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem eq_of_matrix_lem_309 (a b c d : Matrix ι ι ℤ) : aux_sym_1372 (fromBlocks a b c d) = fromBlocks (aux_sym_1372 a) (aux_sym_1372 b) (aux_sym_1372 c) (aux_sym_1372 d) := by
  ext (i | i) (j | j) <;> rfl
theorem of_matrix_lem_311 (J : Matrix ι ι ℝ) : aux_sym_1372 (aux_sym_5150 ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * aux_sym_1372 (aux_sym_5150 ι) := by
  simp [aux_sym_5150, eq_of_matrix_lem_309, fromBlocks_multiply]
theorem of_matrix_lem_387 (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * aux_sym_5150 ι =
    aux_sym_5150 ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [aux_sym_5150, fromBlocks_multiply]
theorem complex_lem_203 (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • aux_sym_9701 (aux_sym_5150 ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [aux_sym_5150, eq_of_matrix_lem_542, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def aux_sym_1410 {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def aux_decl_359 {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem of_complex_lem_936 {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : aux_sym_5904 Ω σ Θ aux_sym_2771 u N y y' c) (h' : aux_sym_5904 Ω σ Θ aux_sym_2771 u N q q' d) :
    aux_sym_5904 (fromBlocks Ω 0 0 Ω) σ (aux_sym_1410 Θ) (aux_sym_1410 aux_sym_2771) (aux_decl_359 u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.aux_decl_100 h'
theorem eq_of_complex_lem_468 {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : aux_sym_5904 (fromBlocks Ω 0 0 Ω) σ (aux_sym_1410 Θ) (aux_sym_1410 aux_sym_2771) (aux_decl_359 u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ aux_sym_1357 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, aux_sym_5904 Ω σ Θ aux_sym_2771 u N p p' a ∧ aux_sym_5904 Ω σ Θ aux_sym_2771 u N q q' b ∧ a * b = c := eq_of_complex_lem_633 h h1 h2
theorem AuxNs6468.aux_sym_9244 (F : AuxNs6468 Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : aux_sym_5734 p) (hq : aux_sym_5734 q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ aux_sym_1357 (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (aux_sym_1410 Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.aux_sym_82 N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.aux_sym_82 N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (of_complex_lem_590 Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure AuxNs3281 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, aux_sym_2482 Ω χ J Θ
  D' : ∃ χ J, aux_sym_2482 Ω χ J aux_sym_2771
  h : AuxNs4148 Ω σ Θ aux_sym_2771 u
  v : Val σ Θ aux_sym_2771 u κ
  F : AuxNs6468 Ω Θ
  F' : AuxNs6468 Ω aux_sym_2771
namespace AuxNs3281
variable (S : AuxNs3281 Ω σ Θ aux_sym_2771 u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem exists_of_complex_lem_36 {y : ι → ℂ} (hy : aux_sym_5734 y) : ∃ y' c, aux_sym_5734 y' ∧ aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.aux_decl_130 D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have aux_sym_6707 : aux_sym_2711 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := aux_iff_lem_1224.2 (by simpa using (hw _ hK).2)
  have aux_sym_4892 : aux_sym_2711 (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := aux_iff_lem_1224.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, aux_sym_3382 t → ∃ t' a, aux_sym_5734 t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ aux_sym_1357 ι →
      σ (L Ω (aux_sym_9701 W *ᵥ z) Θ t) = a * L Ω z aux_sym_2771 t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).aux_sym_79 h D.form h1 (aux_sym_5266 (Dvd.intro _ rfl) ht)).aux_sym_148 h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (aux_sym_3382.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).aux_sym_74, fun z hz => (p _ (mem_of_matrix_complex_lem_14 W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.eq_of_matrix_complex_lem_83 aux_sym_6707 dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ aux_sym_1357 ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (aux_sym_9701 W *ᵥ aux_sym_5807 (2 * N) c) Θ ∧
      L Ω (aux_sym_9701 (u (2 * (2 * N) ^ 2)) *ᵥ x) aux_sym_2771 = σ ρ • L Ω (aux_sym_5807 (2 * N) c) aux_sym_2771 := fun x hx => by
    have hz := mem_of_matrix_complex_lem_14 (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := eq_of_complex_lem_268 hM hz
    have e1 := D.eq_of_matrix_complex_lem_83 aux_sym_4892 dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.eq_of_complex_lem_873 (aux_sym_9701 W *ᵥ aux_sym_5807 (2 * N) c) (W *ᵥ m)
    have aux_sym_7858 := D'.eq_of_complex_lem_873 (aux_sym_5807 (2 * N) c) m
    rw [← eq_of_matrix_lem_315, ← mulVec_add] at e2
    rw [← e] at e2 aux_sym_7858
    refine ⟨c, _, e2, aux_sym_7858.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, aux_sym_3382 t ∧ L Ω (aux_sym_9701 W *ᵥ aux_sym_5807 (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact ne_zero_of_matrix_complex_lem_9 _ D.ne (funext ((mem_of_matrix_complex_lem_19 D.form D.aux_sym_5811 _).1.aux_lem_537 (complex_lem_36 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, aux_sym_7858, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (aux_sym_8137 hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.aux_sym_4418 N hN (fun c => σ (L Ω (aux_sym_9701 W *ᵥ aux_sym_5807 (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.aux_sym_82 N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← mvpoly_ring_hom_eq_lem_15, map_eq_zero]
    refine (mvpoly_eval_of_complex_lem_18 (fun c => (mem_of_matrix_complex_lem_19 D.form D.aux_sym_5811 _).1) _).aux_lem_537 (complex_lem_36 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, mvpoly_ring_hom_eq_lem_15]
    simp only [r _ (aux_sym_8137 hM _)]
    exact (mvpoly_eval_lem_20 hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem aux_lem_361 {y p q : ι → ℂ} {a b : ℂ} (hy : aux_sym_5734 y) (hp : aux_sym_5734 p) (hq : aux_sym_5734 q) (h1 : aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y p a)
    (h2 : aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) y q b) : ∃ v ∈ aux_sym_1357 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * aux_sym_165 Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.aux_decl_130 D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have aux_sym_6707 : aux_sym_2711 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    aux_iff_lem_1224.2 (by simpa using (hw _ hK).2)
  have aux_sym_3389 := (h2.const h2 (F.aux_sym_82 N hy)).1
  obtain ⟨v, aux_sym_6589, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.aux_sym_82 N hy)).1 aux_sym_3389, funext fun c => by
    have hz := aux_sym_8137 (by omega) c
    have := (h1 _ (mem_of_matrix_complex_lem_14 (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (mem_of_matrix_complex_lem_14 _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.eq_of_matrix_complex_lem_83 aux_sym_6707 dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff aux_sym_3389, mul_comm]; exact this.symm⟩
  exact ⟨v, aux_sym_6589, rfl, (h2.const (h1.shift D' aux_sym_6589) (F.aux_sym_82 N hy)).2⟩
omit hN in
theorem aux_sym_3067 : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → aux_sym_5734 p → aux_sym_5734 q →
    aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N * N₀) p p' a → aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N * N₀) q q' b → ∃ c d,
      aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) (p + q) (p' + q') c ∧ aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : AuxNs4148 _ σ (aux_sym_1410 Θ) (aux_sym_1410 aux_sym_2771) (aux_decl_359 u) := h.aux_decl_100
  have h4 : AuxNs4148 _ σ (aux_sym_1410 (aux_sym_1410 Θ)) (aux_sym_1410 (aux_sym_1410 aux_sym_2771)) (aux_decl_359 (aux_decl_359 u)) := h2.aux_decl_100
  have D2 : aux_sym_2482 _ _ _ (aux_sym_1410 Θ) := D.aux_decl_100
  have aux_sym_4567 : aux_sym_2482 _ _ _ (aux_sym_1410 (aux_sym_1410 Θ)) := D2.aux_decl_100
  have E2 : aux_sym_2482 _ _ _ (aux_sym_1410 aux_sym_2771) := D'.aux_decl_100
  have aux_sym_6929 : aux_sym_2482 _ _ _ (aux_sym_1410 (aux_sym_1410 aux_sym_2771)) := E2.aux_decl_100
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := aux_lem_14999 aux_sym_4567 aux_sym_4567 aux_sym_6929 aux_sym_6929 h4 h4 hk hk two_pos
    (of_matrix_lem_287 Ω) (of_matrix_lem_311 J) (of_matrix_lem_287 Ω) fun N _ => aux_iff_lem_1224.2 (congrArg _ (of_matrix_lem_387 (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (of_complex_lem_936 (of_complex_lem_936 s1 s2) (of_complex_lem_936 s1 s2))
  have aux_sym_6612 : aux_sym_5734 (0 : ι → ℂ) := fun _ => rfl
  rw [complex_lem_203, complex_lem_203, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, aux_sym_9222⟩ := eq_of_complex_lem_468 H1 (F.aux_sym_9244 N (hp.add hq) (hp.aux_sym_60 hq)) (F.aux_sym_9244 N aux_sym_6612 aux_sym_6612)
  have aux_sym_7625 := (t2.const (of_complex_lem_936 (v.pm hM) (v.pm hM)) (F.aux_sym_9244 N aux_sym_6612 aux_sym_6612)).2
  obtain ⟨c, d, aux_sym_8421, aux_sym_9739, aux_sym_1493⟩ := eq_of_complex_lem_468 t1 (F.aux_sym_82 N (hp.add hq)) (F.aux_sym_82 N (hp.aux_sym_60 hq))
  exact ⟨c, d, aux_sym_8421, aux_sym_9739, by rw [aux_sym_1493, ← aux_sym_7625, aux_sym_9222]⟩
theorem aux_sym_187 {p q p' q' : ι → ℂ} {a b : ℂ} (hp : aux_sym_5734 p) (hq : aux_sym_5734 q) (hp' : aux_sym_5734 p') (hq' : aux_sym_5734 q')
    (h1 : aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) p p' a) (h2 : aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) q q' b) : ∃ c d,
      aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) (p + q) (p' + q') c ∧ aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.aux_sym_3067
  have h_step_48525 : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.exists_of_complex_lem_36 h_step_48525 hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.exists_of_complex_lem_36 h_step_48525 hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.aux_lem_361 hN hp r1 hp' (s1.aux_sym_148 S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.aux_lem_361 hN hq r2 hq' (s2.aux_sym_148 S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, aux_sym_8421, aux_sym_9739, aux_sym_9222⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have aux_sym_7625 := aux_sym_8421.shift D' (add_mem hl hm)
  have aux_sym_1493 := aux_sym_9739.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at aux_sym_7625
  rw [smul_sub, ← add_sub_add_comm] at aux_sym_1493
  refine ⟨_, _, aux_sym_7625, aux_sym_1493, ?_⟩
  have : ex (-(N * aux_sym_165 Ω (l + m) (p₁ + q₁))) * ex (-(N * aux_sym_165 Ω (l - m) (p₁ - q₁))) =
      ex (-(N * aux_sym_165 Ω l p₁)) ^ 2 * ex (-(N * aux_sym_165 Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← aux_lem_32162, aux_sym_165, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * aux_sym_165 Ω l p₁)) ^ 2 * ex (-(N * aux_sym_165 Ω m q₁)) ^ 2 * aux_sym_9222
def aux_sym_175 : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | aux_sym_5734 p.1 ∧ aux_sym_5734 p.2 ∧ ∃ c, aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.aux_sym_187 hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.aux_sym_187 hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem aux_lem_535 {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.aux_sym_175 hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.aux_sym_175 hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.exists_of_complex_lem_36 hK (a.aux_decl_448 n)
  obtain ⟨-, r', d', s'⟩ := (S.aux_sym_175 hK).nsmul_mem (x := (_, w)) ⟨a.aux_decl_448 n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, aux_sym_6589, e1, -⟩ := S.aux_lem_361 hK a r' b s' h
  refine ⟨a.aux_decl_448 n, b.aux_decl_448 n, d * ex (-(N * aux_sym_165 Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.aux_sym_148 S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (complex_mem_lem_73 e aux_sym_6589) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end AuxNs3281

theorem eq_of_complex_lem_355 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (aux_sym_7755 x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, aux_eq_lem_5043]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, aux_lem_32162]
  | single i n =>
    have : aux_sym_7755 (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, aux_eq_lem_4516, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, aux_eq_lem_5043]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← aux_lem_32162]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (aux_ne_zero_lem_866 (a i)) ?_
      rw [← aux_lem_32162, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem aux_sym_1413 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (aux_sym_7755 x ⬝ᵥ a *ᵥ aux_sym_7755 x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have aux_sym_6886 : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, aux_sym_6886 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have aux_sym_6360 : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, aux_sym_6886 (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine eq_of_complex_lem_355 (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (eq_of_complex_lem_355 (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [aux_sym_6886 (Pi.single i 1), pb]) (fun j => aux_sym_6360 _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end aux_sym_9078.AuxNs6879
