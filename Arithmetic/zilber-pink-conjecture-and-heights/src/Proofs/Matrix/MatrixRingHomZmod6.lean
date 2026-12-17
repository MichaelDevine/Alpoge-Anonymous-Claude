import Proofs.Matrix.MatrixRingHomComplex16
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev aux_sym_7506 (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev aux_sym_7414 (ι ρ R : Type) := Matrix (aux_sym_7506 ι ρ) (aux_sym_7506 ι ρ) R
def AuxNs2517 {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : aux_sym_7414 ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def aux_sym_1455 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    aux_sym_7414 ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev aux_decl_101 {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : aux_sym_7506 ι ρ → R := Sum.elim x (Sum.elim t n)
def aux_sym_8373 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : aux_sym_7506 ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem eq_of_complex_lem_189 (x : ι → ℂ) (t m : ρ → ℂ) :
    aux_sym_8373 Ω Θ v s (aux_decl_101 x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((aux_decl_101 x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [aux_sym_8373, this]; rfl
theorem eq_of_complex_lem_798 {ι ρ : Type} (y : aux_sym_7506 ι ρ → ℂ) : ∃ x t m, y = aux_decl_101 x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem iff_of_complex_lem_11 {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • aux_decl_101 x t (-m) ∈ aux_sym_1357 (aux_sym_7506 ι ρ) ↔ c • x ∈ aux_sym_1357 ι ∧ c • t ∈ aux_sym_1357 ρ ∧ c • m ∈ aux_sym_1357 ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨aux_decl_101 a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem eq_of_matrix_lem_662 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    aux_sym_1455 a b q k c *ᵥ aux_decl_101 x t (-m) = aux_decl_101 (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [aux_sym_1455, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem eq_of_matrix_ring_hom_lem_16 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (aux_sym_1455 a b q k c).map f = aux_sym_1455 (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [aux_sym_1455, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem eq_of_matrix_ring_hom_lem_28 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (AuxNs2517 ρ a).map f = AuxNs2517 ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [AuxNs2517, one_apply, apply_ite f]
theorem AuxNs781.aux_sym_2337 (F : AuxNs781 Ω) : AuxNs781 (AuxNs2517 ρ Ω) :=
  ⟨by simp [AuxNs2517, fromBlocks_transpose, F.aux_sym_3752, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [AuxNs2517, fromBlocks_multiply, F.sq]⟩
theorem eq_of_matrix_complex_lem_230 (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * aux_sym_9701 Ω * a) *ᵥ x = aux_sym_165 Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, aux_sym_165]
theorem eq_of_matrix_complex_lem_51 (F : AuxNs781 Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    aux_sym_8373 Ω Θ v s (aux_sym_1455 a b (-(bᵀ * aux_sym_9701 Ω * a)) k c *ᵥ aux_decl_101 x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + aux_sym_165 Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [eq_of_matrix_lem_662, eq_of_complex_lem_189, eq_of_matrix_complex_lem, eq_of_matrix_complex_lem, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← aux_lem_32162, ← aux_lem_32162, ← aux_lem_32162]
  congr 2
  have := F.aux_lem_290 (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, eq_of_matrix_complex_lem_230, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [aux_sym_165, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def AuxNs2019 {R : Type} [CommRing R] (U : aux_sym_7414 ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem of_matrix_lem_104 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : AuxNs2019 (aux_sym_1455 a b q k c) := fun j => by
  ext (i | i | i) <;> simp [aux_sym_1455, one_apply, Pi.single_apply, eq_comm]
theorem AuxNs2019.aux_sym_317 {U : aux_sym_7414 ι ρ ℤ} (h : AuxNs2019 U) (y : aux_sym_7506 ι ρ → ℂ) (j : ρ) : (aux_sym_9701 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, eq_of_matrix_lem_860, h j, Pi.single_apply]
theorem AuxNs2019.mul {R : Type} [CommRing R] {U : aux_sym_7414 ι ρ R} (h : AuxNs2019 U) (V : aux_sym_7414 ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem AuxNs2019.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : aux_sym_7414 ι ρ R} (h : AuxNs2019 U) : AuxNs2019 (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem complex_eq_lem_639 (D : aux_sym_2482 Ω χ J₀ Θ) {N : ℕ} {y w : aux_sym_7506 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ aux_sym_1357 _) (hw : w ∈ aux_sym_1357 _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : aux_sym_8373 Ω Θ v s (y + (2 * N : ℂ) • w) = aux_sym_8373 Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := eq_of_complex_lem_798 y
  obtain ⟨x', t', m', rfl⟩ := eq_of_complex_lem_798 w
  rw [← one_smul ℂ (aux_decl_101 _ _ _), iff_of_complex_lem_11, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := iff_of_complex_lem_11.1 hy
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 1 c hw.2.1
  have : aux_decl_101 x t (-m) + (2 * N : ℂ) • aux_decl_101 x' t' (-m') = aux_decl_101 (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, eq_of_complex_lem_189, eq_of_complex_lem_189, D.complex_eq_lem_270 a hw.1]
  congr 1; refine eq_of_complex_lem_13 n ?_
  simp only [aux_sym_165, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem eq_of_complex_lem_805 (D : aux_sym_2482 Ω χ J₀ Θ) {N K : ℕ} {X Y : aux_sym_7414 ι ρ ℤ} (hX : AuxNs2019 X) (hY : AuxNs2019 Y) (h : aux_sym_2711 K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : aux_sym_7506 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ aux_sym_1357 _) : aux_sym_8373 Ω Θ v s (aux_sym_9701 X *ᵥ y) = aux_sym_8373 Ω Θ v s (aux_sym_9701 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.complex_eq_of_matrix_lem_55 hd hy
  rw [e, complex_eq_lem_639 D (mem_of_matrix_complex_lem_14 Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.aux_sym_317, hY.aux_sym_317, left_eq_add] at this
def aux_sym_6889 {ι ρ R : Type} (U : aux_sym_7414 ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def aux_sym_2387 {ι ρ R : Type} (U : aux_sym_7414 ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem iff_of_matrix_lem_44 {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * AuxNs2517 ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • AuxNs2517 ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, AuxNs2517, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem aux_sym_1319 {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : aux_sym_7414 ι ρ R} (h : AuxNs2019 U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * AuxNs2517 ρ O * U = k • AuxNs2517 ρ O) :
    U = aux_sym_1455 U.toBlocks₁₁ (aux_sym_6889 U) (-((aux_sym_6889 U)ᵀ * O * U.toBlocks₁₁)) k (aux_sym_2387 U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ aux_sym_2387 U - (aux_sym_2387 U)ᵀ = -((aux_sym_6889 U)ᵀ * O * aux_sym_6889 U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (aux_sym_6889 U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (aux_sym_2387 U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, iff_of_matrix_lem_44] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, aux_sym_7858⟩, -, aux_sym_755, aux_sym_6595⟩ := e
  have aux_sym_7635 : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← aux_sym_7635, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at aux_sym_755
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right aux_sym_6595⟩
  rw [aux_sym_1455, ← aux_sym_755, ← p0, ← eq_neg_of_add_eq_zero_right aux_sym_7858]; exact h1
theorem eq_of_complex_lem_52 {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ aux_sym_1357 ρ) (ht : (N : ℂ) • t ∈ aux_sym_1357 ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [aux_eq_lem_3684, aux_eq_lem_3091, aux_sym_165, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, eq_of_ring_hom_complex_lem_13 h]; congr 1; ring
theorem zmod_eq_lem_16 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := eq_of_ring_hom_complex_lem_13 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := zmod_eq_lem_229 hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem aux_eq_lem_13100 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert eq_of_ring_hom_complex_lem_13 h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem aux_iff_lem_1830 {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    matrixDef_18 N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [matrixDef_18, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem aux_eq_lem_4576 (N : ℕ) (X : Matrix ι ι ℤ) : aux_sym_7793 N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem eq_of_matrix_ring_hom_lem_13 {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def aux_sym_5246 (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : aux_sym_7414 ι ρ ℤ := aux_sym_1455 a b (-(bᵀ * Ω * a)) k c
theorem eq_of_matrix_lem_55 (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    aux_sym_9701 (aux_sym_5246 Ω a b k c) = aux_sym_1455 (aux_sym_9701 a) (aux_sym_7331 b) (-((aux_sym_7331 b)ᵀ * aux_sym_9701 Ω * aux_sym_9701 a)) k (aux_sym_7331 c) :=
  (eq_of_matrix_ring_hom_lem_16 (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [eq_of_matrix_ring_hom_lem_13]; rfl)
theorem iff_of_matrix_complex_lem_17 (F : AuxNs781 Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ aux_sym_1357 ρ)
    (ht : (N : ℂ) • t ∈ aux_sym_1357 ρ) : σ (aux_sym_8373 Ω Θ v s (aux_decl_101 x t (-m))) = κ * aux_sym_8373 Ω aux_sym_2771 v' s' (aux_sym_9701 (aux_sym_5246 Ω a b k c) *ᵥ aux_decl_101 x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - aux_sym_7331 c) *ᵥ m + aux_sym_165 Ω (aux_sym_7331 b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (aux_sym_9701 a *ᵥ x) aux_sym_2771 ((v' - aux_sym_7331 b) *ᵥ m) := by
  rw [eq_of_matrix_lem_55, eq_of_matrix_complex_lem_51 F, eq_of_complex_lem_189, dotProduct_add, add_div, aux_lem_32162, map_mul, map_mul, eq_of_complex_lem_52 hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (aux_ne_zero_lem_866 _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (aux_ne_zero_lem_866 _)), mul_assoc κ, mul_comm (ex _)]

structure aux_sym_10006 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ aux_sym_2771 : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → aux_sym_7414 ι ρ ℤ) : Prop where
  am : AuxNs4148 (AuxNs2517 ρ Ω) σ (aux_sym_8373 Ω Θ v s) (aux_sym_8373 Ω aux_sym_2771 v' s') U
  row : ∀ N, AuxNs2019 (U N)
variable {U : ℕ → aux_sym_7414 ι ρ ℤ}
theorem aux_sym_10006.aux_sym_1319 (M : aux_sym_10006 Ω σ Θ aux_sym_2771 v v' s s' U) (F : AuxNs781 Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    aux_sym_2711 K (U K) (aux_sym_5246 Ω (U K).toBlocks₁₁ (aux_sym_6889 (U K)) k (aux_sym_2387 (U K))) ∧ aux_sym_2711 K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    matrixDef_18 K (aux_sym_2387 (U K) - (aux_sym_2387 (U K))ᵀ) (-((aux_sym_6889 (U K))ᵀ * Ω * aux_sym_6889 (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := eq_of_ring_hom_complex_lem_43 σ.symm hK
  rw [aux_iff_lem_1224, map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107, aux_eq_lem_4576 K (AuxNs2517 _ _), eq_of_matrix_ring_hom_lem_28] at h2
  obtain ⟨a, b, c⟩ := AuxNs6879.aux_sym_1319 (by rw [← aux_eq_lem_4576, ← map_mul, F.sq]; simp) ((M.row K).map _) (zmod_eq_lem_16 hK h1 h3) h2
  refine ⟨k, h1, aux_iff_lem_1224.2 ?_, aux_iff_lem_1224.2 ?_, aux_iff_lem_1830.2 ?_⟩
  · rw [aux_sym_5246, aux_eq_lem_4576 K (aux_sym_1455 _ _ _ _ _), eq_of_matrix_ring_hom_lem_16, eq_of_matrix_ring_hom_lem_13]; exact a
  · rw [map_mul, map_mul, aux_eq_lem_2107]; exact b
  · rw [eq_of_matrix_ring_hom_lem_13, Matrix.map_sub _ (map_sub _)]; exact c
theorem aux_sym_10006.aux_decl_389 (M : aux_sym_10006 Ω σ Θ aux_sym_2771 v v' s s' U) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (V : Val σ (aux_sym_8373 Ω Θ v s) (aux_sym_8373 Ω aux_sym_2771 v' s') U κ) :
    Val σ Θ aux_sym_2771 (fun N => (U N).toBlocks₁₁) κ ∧ AuxNs4148 Ω σ Θ aux_sym_2771 (fun N => (U N).toBlocks₁₁) ∧
      aux_sym_3872 Ω σ Θ aux_sym_2771 (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => aux_sym_6889 (U N)) fun N => aux_sym_2387 (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ aux_sym_1357 ρ := fun c => by simpa using zero_mem (aux_sym_1357 ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ aux_sym_1357 ι → (N : ℂ) • m ∈ aux_sym_1357 ρ → _ := fun N K hK hd x m hx hm =>
    (iff_of_matrix_complex_lem_17 D'.form hK hd (M.aux_sym_1319 D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (iff_of_complex_lem_11.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (eq_of_complex_lem_805 D' (M.row K) (of_matrix_lem_104 _ _ _ _ _) (M.aux_sym_1319 D'.form hK).choose_spec.2.1 hd (iff_of_complex_lem_11.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ aux_sym_2771 (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [eq_of_matrix_complex_lem, aux_lem_22036, aux_eq_lem_5043] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.aux_sym_6375 N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.aux_sym_1319 D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.eq_of_matrix_complex_lem_83 (c _ _ hK hd) dvd_rfl hx]⟩
theorem exists_of_matrix_lem_6 (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → matrixDef_18 N (B N) (B N') ∧ matrixDef_18 N (C N) (C N'))
    (sk : ∀ N, 0 < N → matrixDef_18 N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : aux_sym_3872 Ω σ Θ aux_sym_2771 u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, aux_sym_10006 Ω σ Θ aux_sym_2771 v v' s s' fun N => aux_sym_5246 Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => aux_iff_lem_1224.2 ?_, fun N hN => ⟨k N, h1 N hN, aux_iff_lem_1224.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => of_matrix_lem_104 _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := zmod_eq_lem_229 hN ((h1 N hN).symm.trans (aux_eq_lem_13100 a b (h1 N' a)))
    simp only [aux_sym_5246, aux_eq_lem_4576, eq_of_matrix_ring_hom_lem_16, eq_of_matrix_ring_hom_lem_13, aux_iff_lem_1830.1 (aux_sym_6375 N N' a b).1, aux_iff_lem_1830.1 (aux_sym_6375 N N' a b).2,
      aux_iff_lem_1830.1 (h.aux_sym_6375 N N' a b), eq_intCast, e]
  · have e1 := aux_iff_lem_1224.1 (h2 N hN)
    have e2 := aux_iff_lem_1830.1 (sk N hN)
    have aux_sym_7858 : (aux_sym_7793 N Ω)ᵀ = -aux_sym_7793 N Ω := by rw [← eq_of_matrix_lem_816, D'.form.aux_sym_3752, map_neg]
    rw [eq_of_matrix_ring_hom_lem_13, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107] at e1 ⊢
    simp only [aux_eq_lem_4576] at e1 aux_sym_7858
    simp only [aux_sym_5246, aux_eq_lem_4576, eq_of_matrix_ring_hom_lem_16, eq_of_matrix_ring_hom_lem_28, eq_of_matrix_ring_hom_lem_13, eq_intCast]
    rw [aux_sym_1455, iff_of_matrix_lem_44]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 aux_sym_7858 ⊢
    simp [e1, e2, aux_sym_7858, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := eq_of_complex_lem_798 y
    obtain ⟨a, b, c⟩ := iff_of_complex_lem_11.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (iff_of_matrix_complex_lem_17 D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem aux_sym_10006.aux_decl_130 (M : aux_sym_10006 Ω σ Θ aux_sym_2771 v v' s s' U) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) :
    ∃ W, aux_sym_10006 Ω σ.symm aux_sym_2771 Θ v' v s' s W ∧ ∀ N, 0 < N → aux_sym_7793 N (W N) * aux_sym_7793 N (U N) = 1 ∧ aux_sym_7793 N (U N) * aux_sym_7793 N (W N) = 1 := by
  have F := D'.form.aux_sym_2337 (ρ := ρ)
  have : ∀ N, ∃ w, AuxNs2019 w ∧ (0 < N → aux_sym_7793 N (U N) * aux_sym_7793 N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := eq_of_ring_hom_complex_lem_43 σ.symm hN
    rw [aux_iff_lem_1224, map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107] at hu
    have h1 : aux_sym_7793 N (U N) * aux_sym_7793 N ((-k') • (AuxNs2517 ρ Ω * ((U N)ᵀ * AuxNs2517 ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [aux_eq_lem_2107, map_mul, map_mul, eq_of_matrix_lem_816, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [zmod_eq_lem_16 hN hk hk'])
    generalize (-k') • (AuxNs2517 ρ Ω * ((U N)ᵀ * AuxNs2517 ρ Ω)) = w at h1
    refine ⟨Matrix.of (aux_decl_101 (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (aux_sym_7793 N w) i, ← aux_eq_lem_4576, h1]; simp [aux_eq_lem_10146, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → aux_sym_2711 N (U N * w N) 1 := fun N hN => aux_iff_lem_1224.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, aux_sym_6589⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := aux_iff_lem_1224.1 ((cg N' hN').aux_sym_339 hd)
    rw [map_mul, map_one, ← aux_iff_lem_1224.1 (M.am.aux_sym_6375 N N' hN' hd)] at h2
    rw [aux_iff_lem_1224, ← mul_one (aux_sym_7793 N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := eq_of_ring_hom_complex_lem_43 σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [aux_iff_lem_1224, map_mul, map_mul, eq_of_matrix_lem_816, aux_eq_lem_2107] at hu ⊢
    calc _ = (k' : ZMod N) • ((aux_sym_7793 N (w N))ᵀ * ((k : ZMod N) • aux_sym_7793 N (AuxNs2517 ρ Ω)) * aux_sym_7793 N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, zmod_eq_lem_16 hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((aux_sym_7793 N (U N) * aux_sym_7793 N (w N))ᵀ * aux_sym_7793 N (AuxNs2517 ρ Ω) * (aux_sym_7793 N (U N) * aux_sym_7793 N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := aux_sym_6589 N N' hN' hd _ (mem_of_matrix_complex_lem_14 (w N') hy)
    rw [mulVec_mulVec, ← map_mul, eq_of_complex_lem_805 D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem complex_eq_of_matrix_lem_88 (F : AuxNs781 Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * aux_sym_9701 Ω * γ = aux_sym_9701 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : aux_sym_7506 ι ρ → ℂ) : aux_sym_8373 Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * aux_sym_9701 Ω * b - bᵀ * aux_sym_9701 Ω * (γ * v))))
      (aux_sym_1455 γ b (-(bᵀ * aux_sym_9701 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * aux_sym_9701 Ω * b)) *ᵥ y) = aux_sym_8373 Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := eq_of_complex_lem_798 y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * aux_sym_9701 Ω * q) *ᵥ m = aux_sym_165 Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, aux_sym_165]
  rw [eq_of_matrix_complex_lem_51 F, eq_of_complex_lem_189, eq_of_matrix_complex_lem_94 hγ, add_sub_cancel_right, mulVec_mulVec, ← aux_lem_32162]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, aux_eq_lem_13934, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.aux_lem_290 (b *ᵥ m) ((γ * v) *ᵥ m)

end aux_sym_9078.AuxNs6879
