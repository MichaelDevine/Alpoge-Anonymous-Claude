import Proofs.Matrix.MatrixTraceLinearMapEqZero
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem aux_lem_7522 {X Y : Matrix ι ι ℝ} (h : aux_sym_267 X = aux_sym_267 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem aux_lem_1339 {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → aux_sym_7793 K (X K) = 1) : aux_sym_10453 fun K => aux_sym_9701 (X K) - 1 :=
  (aux_lem_5135 (B := fun _ => 1) fun K hK => aux_iff_lem_1224.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one aux_sym_9701]; rfl
theorem aux_sym_10453.aux_sym_79 {X : ℕ → Matrix ρ ρ ℂ} (h : aux_sym_10453 X) : aux_sym_10453 fun K => aux_sym_10342 (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨aux_sym_10342 Z, by ext; simp [e, aux_sym_10342, aux_sym_7331, trace, Finset.mul_sum]⟩⟩
theorem matrix_trace_eq_zero_lem_3 (D : aux_sym_2482 Ω χ J Θ) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) {π : Matrix ι ι ℂ}
    (h_step_50153 : aux_sym_5701 fun _ => π) (h1 : π * π = π) (h2 : πᵀ * aux_sym_9701 Ω = aux_sym_9701 Ω * π) (h3 : π * aux_sym_267 J = aux_sym_267 J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ aux_sym_1372 A * J = J * aux_sym_1372 A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → aux_sym_2711 N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • aux_sym_9701 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • aux_sym_9701 A' ∧ (aux_sym_5701 fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * aux_sym_9701 Ω = aux_sym_9701 Ω * π' ∧ π' * aux_sym_267 J' = aux_sym_267 J' * π' ∧ (aux_sym_10453 fun K => aux_sym_9701 (u K) * π - π' * aux_sym_9701 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (aux_sym_5701 fun _ => X) → (aux_sym_10453 fun K => X * aux_sym_9701 (u K)) → X = 0 := by
  have aux_sym_8407 : aux_sym_5701 fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using aux_sym_8341 fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (h_step_50153.add h_step_50153).aux_sym_60 aux_sym_8407
  obtain ⟨A, hA⟩ := hA 0
  replace hA : aux_sym_9701 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := aux_lem_16628 (by
    rw [map_mul, map_mul, eq_of_matrix_lem_410, hA, complex_eq_of_matrix_lem_94]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : aux_sym_1372 A * J = J * aux_sym_1372 A := aux_lem_7522 (by
    simp only [map_mul, aux_eq_lem_13068, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, aux_sym_6438⟩ := aux_sym_110 D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.aux_decl_130 D'
  have aux_sym_6707 : aux_sym_10453 fun K => aux_sym_9701 (u K) * aux_sym_9701 (w K) - 1 :=
    (aux_lem_1339 fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have aux_sym_4892 : aux_sym_10453 fun K => aux_sym_9701 (w K) * aux_sym_9701 (u K) - 1 :=
    (aux_lem_1339 fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (aux_sym_5701 fun _ => X) → (aux_sym_10453 fun K => X * aux_sym_9701 (u K)) → X = 0 := fun X a b =>
    (((b.mul (aux_sym_8341 w)).aux_sym_60 (a.aux_lem_33492 aux_sym_6707)).congr fun _ _ => by noncomm_ring).aux_sym_256
  have sβ := complex_eq_of_matrix_lem_8 hd a3
  have cβ : (d : ℂ)⁻¹ • aux_sym_9701 A' * aux_sym_267 J' = aux_sym_267 J' * (d : ℂ)⁻¹ • aux_sym_9701 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_6438]
  have h_step_33307 := (aux_sym_8341 fun _ => A').aux_decl_448 hd
  have e₁ : aux_sym_10453 fun K => aux_sym_9701 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • aux_sym_9701 A' * aux_sym_9701 (u K) :=
    ((aux_lem_5135 link).aux_decl_448 hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, aux_lem_4235, aux_lem_4235, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • aux_sym_9701 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • aux_sym_9701 A' = β at *
  have h_step_25521 : β * β = 1 := sub_eq_zero.1 (can _ ((h_step_33307.mul h_step_33307).aux_sym_60 aux_sym_8407)
    (((h_step_33307.aux_lem_33492 e₁).add (e₁.mul ((h_step_50153.add h_step_50153).aux_sym_60 aux_sym_8407))).aux_sym_191.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have h_step_18317 : βᵀ * aux_sym_9701 Ω = aux_sym_9701 Ω * β := by rw [← mul_one (βᵀ * _), ← h_step_25521, ← mul_assoc, sβ]
  have h_step_13387 := (aux_sym_8407.add h_step_33307).aux_decl_448 two_pos
  have e : aux_sym_10453 fun K => aux_sym_9701 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * aux_sym_9701 (u K) := (e₁.aux_decl_448 two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, h_step_13387, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, h_step_25521, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, h_step_18317]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((h_step_50153.aux_lem_33492 aux_sym_4892).aux_sym_60 (e.mul (aux_sym_8341 w))).aux_sym_60 (h_step_13387.aux_lem_33492 aux_sym_6707)).aux_sym_79.congr (X' := fun _ => aux_sym_10342 (π' - π))
      fun K _ => by
        ext
        simp only [aux_sym_10342, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (aux_sym_9701 (u K))]
        ring).aux_sym_256
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem aux_lem_2442 {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def aux_sym_10087 {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem eq_of_matrix_lem_675 {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : aux_sym_5049 (X * μ) = aux_sym_10087 ι μ * aux_sym_5049 X := by
  ext ⟨i, j⟩ k; simp [aux_sym_5049, aux_sym_10087, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem eq_of_matrix_lem_212 {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : aux_sym_10087 ι μ * aux_sym_2926 ρ X = aux_sym_2926 ρ X * aux_sym_10087 ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [aux_sym_2926, aux_sym_10087, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem aux_eq_lem_1134 {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : aux_sym_2926 ρ X * aux_sym_5049 Y = aux_sym_5049 (X * Y) := by
  ext ⟨i, j⟩ k; simp [aux_sym_2926, aux_sym_5049, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem aux_eq_lem_5330 {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (aux_sym_5049 X)ᵀ * aux_sym_5049 Y = aux_sym_10342 (Xᵀ * Y) := by
  ext; simp [aux_sym_5049, aux_sym_10342, mul_apply, trace, Fintype.sum_prod_type_right]
theorem matrix_trace_eq_zero_lem_5 (D : aux_sym_2482 Ω χ J Θ) (D' : aux_sym_2482 Ω χ' J' aux_sym_2771) (S : AuxNs3281 Ω σ Θ aux_sym_2771 u κ) (l : aux_sym_3872 Ω σ Θ aux_sym_2771 u κ v v' s s' B C)
    (aux_sym_9299 : aux_sym_2331 v) (h_step_11071 : aux_sym_2331 v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (h_step_50153 : aux_sym_5701 fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) = aux_sym_2926 ρ (aux_sym_9701 Ω) * π) (h3 : π * aux_sym_2926 ρ (aux_sym_267 J) = aux_sym_2926 ρ (aux_sym_267 J) * π) (h4 : π * aux_sym_5049 v = aux_sym_5049 v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (aux_sym_5701 fun _ => π') ∧ (aux_sym_5701 fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) = aux_sym_2926 ρ (aux_sym_9701 Ω) * π' ∧ π' * aux_sym_2926 ρ (aux_sym_267 J') = aux_sym_2926 ρ (aux_sym_267 J') * π' ∧
      (aux_sym_10453 fun K => aux_sym_2926 ρ (aux_sym_9701 (u K)) * π - π' * aux_sym_2926 ρ (aux_sym_9701 (u K))) ∧ π'.trace = π.trace ∧ aux_sym_5049 b₀ = (1 - π') * aux_sym_5049 v' ∧
      (aux_sym_10453 fun K => aux_sym_5049 b₀ - (1 - π') * aux_sym_5049 (aux_sym_7331 (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * aux_sym_10087 ι (aux_sym_7331 μ) * π = 0 →
        (s * aux_sym_7331 μ).trace = 0 → π' * aux_sym_10087 ι (aux_sym_7331 μ) * π' = 0 ∧
          aux_sym_10453 fun K => aux_sym_10342 ((s' - aux_sym_7331 (C K) + b₀ᵀ * aux_sym_9701 Ω * (v' - aux_sym_7331 (B K))) * aux_sym_7331 μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, h_step_13387, p1, p2, aux_sym_838, e, aux_sym_2364, can⟩ :=
    matrix_trace_eq_zero_lem_3 D.pow D'.pow S.h.pow h_step_50153 h1 (by rwa [eq_of_matrix_lem_415]) (by rwa [eq_of_matrix_lem_543])
  simp only [eq_of_matrix_lem_415, eq_of_matrix_lem_543] at p2 aux_sym_838 e can
  choose! k hk using fun K (hK : 0 < K) => eq_of_ring_hom_complex_lem_43 σ hK
  have aux_sym_3389 : ∀ {a b : Type}, aux_sym_5701 fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [aux_sym_7331]⟩⟩
  have aux_sym_8407 : aux_sym_5701 fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using aux_sym_8341 fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : aux_sym_7331 (1 : Matrix ρ ρ ℤ) = 1 := map_one aux_sym_9701
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), aux_sym_5049 (X * aux_sym_7331 (1 + μ)) = (1 + aux_sym_10087 ι (aux_sym_7331 μ)) * aux_sym_5049 X := fun X μ => by
    rw [eq_of_matrix_lem_582, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← eq_of_matrix_lem_675]; rfl
  have aux_sym_10539 : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), aux_sym_5049 (X * aux_sym_7331 (1 - μ)) = (1 - aux_sym_10087 ι (aux_sym_7331 μ)) * aux_sym_5049 X := fun X μ => by
    rw [eq_of_matrix_lem_92, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← eq_of_matrix_lem_675]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → aux_sym_10342 ((aux_sym_7331 (1 + μ))ᵀ * X * aux_sym_7331 (1 + μ)) =
      aux_sym_10342 ((aux_sym_7331 (1 - μ))ᵀ * X * aux_sym_7331 (1 - μ)) + (4 : ℂ) • aux_sym_10342 (X * aux_sym_7331 μ) := fun X μ h => by
    ext
    simp only [← eq_of_matrix_lem_948, transpose_add, transpose_sub, transpose_one, h.eq, eq_of_matrix_lem_582, eq_of_matrix_lem_92, m1, aux_sym_10342, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (aux_sym_7331 μ) X]
    ring
  have aux_sym_5985 : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), aux_sym_2331 X → aux_sym_2331 (aux_sym_5049 (X * aux_sym_7331 μ)) := fun μ h p _ => by
    simp [aux_sym_5049, mul_apply, aux_sym_7331, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * aux_sym_10087 ι (aux_sym_7331 μ) * π = 0) (aux_sym_10106 : (s * aux_sym_7331 μ).trace = 0) =>
    aux_lem_8010 D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.aux_lem_31521 hd a1 a2 a3 link hγ hβ (aux_sym_5985 _ h_step_11071) (aux_sym_5985 _ aux_sym_9299)
      (aux_sym_5985 _ h_step_11071) aux_sym_3389 aux_sym_3389 (by
        rw [vp, aux_sym_10539, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show aux_sym_10342 (s * aux_sym_7331 μ) = 0 by ext; exact aux_sym_10106]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have aux_sym_6612 : aux_sym_10087 ι (aux_sym_7331 (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [aux_sym_10087, aux_sym_7331]
  have aux_sym_529 : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), aux_sym_7331 (aux_sym_5049 (X * μ)) = aux_sym_5049 (aux_sym_7331 X * aux_sym_7331 μ) := fun X μ => by rw [← aux_lem_4235]; rfl
  have ε : aux_sym_10453 fun K => (1 - π') * aux_sym_5049 v' - (1 - π') * aux_sym_5049 (aux_sym_7331 (B K)) :=
    ((main 0 isSymm_zero (by simp [aux_sym_6612]) (by simp [aux_sym_7331])).1.aux_decl_448 two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show aux_sym_7331 (aux_sym_5049 (B K)) = aux_sym_5049 (aux_sym_7331 (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have aux_sym_1749 := of_matrix_complex_lem_73 ε ((aux_sym_8407.aux_sym_60 h_step_13387).mul (of_matrix_lem_231 fun K => aux_sym_5049 (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, aux_sym_5049 b₀ = (1 - π') * aux_sym_5049 v' := ⟨Matrix.of fun i j => ((1 - π') * aux_sym_5049 v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, h_step_13387, (hb ▸ aux_sym_1749).aux_sym_10448 (fun i j => (i, j)) fun _ _ => (), p1, p2, aux_sym_838, e, aux_sym_2364, hb, hb ▸ ε,
    fun μ hμ h5 aux_sym_10106 => ?_⟩
  have h_step_33566 : aux_sym_5701 fun _ : ℕ => aux_sym_10087 ι (aux_sym_7331 μ) := ⟨1, one_pos, fun _ => ⟨aux_sym_10087 ι μ, by ext; simp [aux_sym_10087, aux_sym_7331]⟩⟩
  have q : π' * aux_sym_10087 ι (aux_sym_7331 μ) * π' = 0 := can _ ((h_step_13387.mul h_step_33566).mul h_step_13387)
    ((((e.mul h_step_33566).mul h_step_50153).add ((h_step_13387.mul h_step_33566).aux_lem_33492 e)).aux_sym_191.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (aux_sym_2926 _ _), ← eq_of_matrix_lem_212]
      noncomm_ring)
  have aux_sym_6895 : (aux_sym_10087 ι (aux_sym_7331 μ))ᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) = aux_sym_2926 ρ (aux_sym_9701 Ω) * aux_sym_10087 ι (aux_sym_7331 μ) := by
    rw [← eq_of_matrix_lem_212]; congr 1; ext p q; simp [aux_sym_10087, aux_sym_7331, eq_comm, hμ.apply p.2 q.2]
  have aux_sym_7225 : aux_sym_5701 fun _ : ℕ => aux_sym_2926 ρ (aux_sym_9701 Ω) := by simpa only [eq_of_matrix_lem_415] using aux_sym_8341 fun _ => aux_sym_2926 ρ Ω
  have bN := ((aux_sym_8407.aux_sym_60 (h_step_33566.mul h_step_13387)).mul (((h_step_13387.add h_step_13387).aux_sym_60 aux_sym_8407).mul (aux_sym_8407.add h_step_33566))).aux_sym_128 fun _ => 2
  have h_step_30130 := ((main μ hμ h5 aux_sym_10106).2.aux_decl_448 two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((aux_sym_1749.T.mul aux_sym_7225).mul (bN.add (h_step_33566.aux_sym_128 fun _ => 4))).aux_lem_33492 ε).aux_sym_60 h_step_30130).aux_decl_448 four_pos).congr fun K _ => ?_⟩
  have aux_sym_9820 : ∀ ν : Matrix ρ ρ ℤ, aux_sym_7331 (aux_sym_10342 (νᵀ * C K * ν)) = aux_sym_10342 ((aux_sym_7331 ν)ᵀ * aux_sym_7331 (C K) * aux_sym_7331 ν) := fun ν => by
    rw [← eq_of_matrix_lem_948, ← aux_lem_4235, ← aux_lem_4235]; ext; simp [aux_sym_10342, aux_sym_7331, trace]
  have t1 : aux_sym_10342 ((s' - aux_sym_7331 (C K) + b₀ᵀ * aux_sym_9701 Ω * (v' - aux_sym_7331 (B K))) * aux_sym_7331 μ) = aux_sym_10342 (s' * aux_sym_7331 μ) - aux_sym_10342 (aux_sym_7331 (C K) * aux_sym_7331 μ) +
      (aux_sym_5049 b₀)ᵀ * aux_sym_2926 ρ (aux_sym_9701 Ω) * aux_sym_10087 ι (aux_sym_7331 μ) * (aux_sym_5049 v' - aux_sym_5049 (aux_sym_7331 (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (aux_sym_10087 _ _), show aux_sym_5049 v' - aux_sym_5049 (aux_sym_7331 (B K)) = aux_sym_5049 (v' - aux_sym_7331 (B K)) from rfl, ← eq_of_matrix_lem_675,
      Matrix.mul_assoc (aux_sym_5049 b₀)ᵀ, aux_eq_lem_1134, aux_eq_lem_5330]
    ext; simp [aux_sym_10342, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, aux_sym_529, aux_sym_529, vp, vp, aux_sym_10539, aux_sym_9820, aux_sym_9820, tr _ _ hμ, tr _ _ hμ, eq_of_matrix_lem_415, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := aux_lem_2442 p1 q
  generalize aux_sym_10087 ι (aux_sym_7331 μ) = r at *
  generalize aux_sym_2926 ρ (aux_sym_9701 Ω) = O at *
  generalize aux_sym_5049 v' - aux_sym_5049 (aux_sym_7331 (B K)) = W
  have c1 : ((1 - π') * aux_sym_5049 v')ᵀ * O = (aux_sym_5049 v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * aux_sym_5049 v' - (π' + π' - 1) * ((1 + r) * aux_sym_5049 v'))ᵀ * O =
      (aux_sym_5049 v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have h_step_7678 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, aux_sym_6895, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, aux_sym_6895, h_step_7678, one_mul, mul_one]
    abel
  have aux_sym_9222 := congrArg (fun z => (aux_sym_5049 v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at aux_sym_9222 ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • aux_sym_9222

end aux_sym_9078.AuxNs6879
