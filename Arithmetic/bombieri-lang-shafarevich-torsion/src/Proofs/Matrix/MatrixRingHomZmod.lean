import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs3418
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def aux_sym_178 (R : Type) [Ring R] (g : ℕ) : aux_sym_9078.AuxNs196 g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem aux_eq_lem_9521 (R : Type) [Ring R] : aux_sym_178 R g * aux_sym_178 R g = 1 := by
  unfold aux_sym_178; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem aux_sym_5698 (R : Type) [Ring R] : (aux_sym_178 R g)ᵀ = aux_sym_178 R g := diagonal_transpose _

theorem aux_sym_6821 (R : Type) [Ring R] : aux_sym_364 R (aux_sym_178 ℤ g) = aux_sym_178 R g := by
  unfold aux_sym_364 aux_sym_178; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem aux_eq_lem_3297 (R : Type) [CommRing R] : aux_sym_178 R g * J (Fin g) R * aux_sym_178 R g = -J (Fin g) R := by
  unfold aux_sym_178; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def aux_decl_311 (w : aux_sym_9078.aux_sym_6975 g → ℚ) : aux_sym_9078.aux_sym_6975 g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem aux_eq_lem_15509 (z : ℂ) : conj (aux_sym_9078.ex z) = aux_sym_9078.ex (-conj z) := by
  unfold aux_sym_9078.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem aux_eq_lem_14751 (z : ℂ) : aux_sym_9078.ex (-z) = (aux_sym_9078.ex z)⁻¹ := by
  unfold aux_sym_9078.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem eq_of_complex_lem_1056 {z : ℂ} (h : conj z = z) : conj (aux_sym_9078.ex z) = (aux_sym_9078.ex z)⁻¹ := by
  rw [aux_eq_lem_15509, h, aux_eq_lem_14751]

theorem aux_eq_lem_2555 (τ : aux_sym_9078.aux_sym_3628 g) (w : aux_sym_9078.aux_sym_6975 g → ℚ) : aux_sym_9078.aux_sym_5344 (-(τ.map conj)) (aux_decl_311 w) = conj (aux_sym_9078.aux_sym_5344 τ w) := by
  unfold aux_sym_9078.aux_sym_5344
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [aux_eq_lem_15509]
  congr 1
  simp only [aux_decl_311, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem aux_eq_lem_4533 (τ : aux_sym_9078.aux_sym_3628 g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem aux_eq_lem_3774 (τ : aux_sym_9078.aux_sym_3628 g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem aux_mem_lem_273 {τ : aux_sym_9078.aux_sym_3628 g} (h : τ ∈ aux_sym_9078.aux_sym_5808 g) : -(τ.map conj) ∈ aux_sym_9078.aux_sym_5808 g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [aux_eq_lem_3774]; exact h.2

theorem aux_eq_lem_13613 (τ : aux_sym_9078.aux_sym_3628 g) : aux_sym_9078.aux_sym_822 (-(τ.map conj)) = -(aux_sym_178 ℝ g * aux_sym_9078.aux_sym_822 τ * aux_sym_178 ℝ g) := by
  unfold aux_sym_9078.aux_sym_822; rw [aux_eq_lem_4533, aux_eq_lem_3774]
  unfold aux_sym_178
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem aux_sym_10034 {N : ℕ} {A B : aux_sym_9078.AuxNs196 g ℤ} (h : aux_sym_9078.AuxNs1940 N A B) (X Y : aux_sym_9078.AuxNs196 g ℤ) :
    aux_sym_9078.AuxNs1940 N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem aux_lem_10607 {N : ℕ} {A B : aux_sym_9078.AuxNs196 g ℤ} (h : aux_sym_9078.AuxNs1940 N A B) : aux_sym_9078.AuxNs1940 N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem aux_eq_lem_8067 (N : ℕ) (v : aux_sym_9078.aux_sym_6975 g → ℤ) :
    (fun i => (((aux_sym_178 ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = aux_decl_311 (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [aux_decl_311, aux_sym_178, mulVec_diagonal, neg_div]

theorem of_ring_hom_complex_lem_65 {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : aux_sym_9078.aux_sym_3628 g}
    {u : ℕ → aux_sym_9078.AuxNs196 g ℤ} (m : aux_sym_9078.AuxNs1714 σ₀ τ τ u) :
    aux_sym_9078.AuxNs1714 σ (-(τ.map conj)) (-(τ.map conj)) (fun N => aux_sym_178 ℤ g * u N * aux_sym_178 ℤ g) where
  src := aux_mem_lem_273 m.src
  tgt := aux_mem_lem_273 m.src
  aux_sym_6375 N N' h0 hd := aux_sym_10034 (m.aux_sym_6375 N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, eq_of_complex_lem_1056 (by simp), map_inv₀, hk, map_inv₀, eq_of_complex_lem_1056 (by simp), inv_inv]
    · have e1 : (aux_sym_178 ℤ g * u N * aux_sym_178 ℤ g)ᵀ * J (Fin g) ℤ * (aux_sym_178 ℤ g * u N * aux_sym_178 ℤ g) =
          -(aux_sym_178 ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * aux_sym_178 ℤ g) := by
        rw [transpose_mul, transpose_mul, aux_sym_5698]
        have e2 : aux_sym_178 ℤ g * ((u N)ᵀ * aux_sym_178 ℤ g) * J (Fin g) ℤ * (aux_sym_178 ℤ g * u N * aux_sym_178 ℤ g) =
            aux_sym_178 ℤ g * (u N)ᵀ * (aux_sym_178 ℤ g * J (Fin g) ℤ * aux_sym_178 ℤ g) * u N * aux_sym_178 ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, aux_eq_lem_3297]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have aux_sym_7858 : -(aux_sym_178 ℤ g * (k • J (Fin g) ℤ) * aux_sym_178 ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, aux_eq_lem_3297, smul_neg, neg_neg]
      rw [e1, ← aux_sym_7858]
      exact aux_lem_10607 (aux_sym_10034 hk' _ _)
  val := by
    obtain ⟨κ, hκ, aux_sym_6589⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = aux_sym_178 ℤ g *ᵥ (aux_sym_178 ℤ g *ᵥ y) := by rw [mulVec_mulVec, aux_eq_lem_9521, one_mulVec]
    have hu : (aux_sym_178 ℤ g * u N' * aux_sym_178 ℤ g) *ᵥ y = aux_sym_178 ℤ g *ᵥ (u N' *ᵥ (aux_sym_178 ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = aux_decl_311 (fun i => (((aux_sym_178 ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact aux_eq_lem_8067 N _
    rw [hu, aux_eq_lem_8067, l1, aux_eq_lem_2555, hs, Complex.conj_conj, aux_sym_6589 N N' hN' hd, map_mul, aux_eq_lem_2555]

theorem aux_eq_lem_5339 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι aux_sym_9716.aux_sym_6885) (b : Matrix ι μ aux_sym_9716.aux_sym_6885) :
    aux_sym_9716.aux_sym_3555 n (a * b) = aux_sym_9716.aux_sym_3555 n a * aux_sym_9716.aux_sym_3555 n b := by
  ext i j; simp [aux_sym_9716.aux_sym_3555, mul_apply]

theorem zmod_eq_of_matrix_lem_7 {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : aux_sym_9716.aux_sym_3555 n (aux_sym_364 aux_sym_9716.aux_sym_6885 a) = aux_sym_364 (ZMod n) a := by
  ext i j; simp [aux_sym_9716.aux_sym_3555, aux_sym_364]

end aux_sym_9716.P.AuxNs3418

open Matrix ComplexConjugate aux_sym_9716.P.AuxNs3418 in
theorem aux_sym_9716.P.aux_sym_8773 : aux_sym_9716.auxDef_493 := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, aux_sym_5952, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * aux_sym_178 ℤ h, hh, aux_mem_lem_273 hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (aux_sym_9716.aux_sym_364 ℚ (φ i * aux_sym_178 ℤ h))ᵀ * -E * aux_sym_9716.aux_sym_364 ℚ (φ i * aux_sym_178 ℤ h) =
        -(aux_sym_178 ℚ h * ((aux_sym_9716.aux_sym_364 ℚ (φ i))ᵀ * E * aux_sym_9716.aux_sym_364 ℚ (φ i)) * aux_sym_178 ℚ h) := by
      intro i; rw [aux_sym_9716.aux_sym_1428, aux_sym_6821, transpose_mul, aux_sym_5698]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, aux_sym_5952,
      aux_eq_lem_3297, neg_neg]
  · intro i
    dsimp only
    rw [show (L.aux_sym_2528 c).j = -L.j from rfl]
    rw [aux_sym_9716.aux_sym_1428, aux_sym_6821, aux_eq_lem_13613, neg_neg]
    have e := hj i
    calc aux_sym_9716.aux_sym_364 ℝ (φ i) * aux_sym_178 ℝ h * (aux_sym_178 ℝ h * aux_sym_9078.aux_sym_822 τ * aux_sym_178 ℝ h)
        = -(aux_sym_9716.aux_sym_364 ℝ (φ i) * -aux_sym_9078.aux_sym_822 τ) * aux_sym_178 ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (aux_sym_9716.aux_sym_364 ℝ (φ i)) (aux_sym_178 ℝ h) (aux_sym_178 ℝ h), aux_eq_lem_9521, Matrix.mul_one]
      _ = -L.j * (aux_sym_9716.aux_sym_364 ℝ (φ i) * aux_sym_178 ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', aux_sym_1068, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 (aux_sym_178 ℤ h) * u * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 (aux_sym_178 ℤ h), ⟨fun N => aux_sym_178 ℤ h * u' N * aux_sym_178 ℤ h, of_ring_hom_complex_lem_65 (hc σ) aux_sym_1068, ?_⟩, ?_⟩
    · intro N
      rw [aux_eq_lem_5339, aux_eq_lem_5339, zmod_eq_of_matrix_lem_7, hrd N]
      dsimp only
      rw [aux_sym_9716.aux_sym_1428, aux_sym_9716.aux_sym_1428]
    · intro i
      dsimp only
      rw [show (L.aux_sym_2528 c).ρ σ = L.ρ (c σ) from rfl]
      rw [aux_sym_9716.aux_sym_1428, aux_sym_6821]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 (φ i)) (aux_sym_178 aux_sym_9716.aux_sym_6885 h) (aux_sym_178 aux_sym_9716.aux_sym_6885 h), aux_eq_lem_9521, Matrix.mul_one, hu i]
