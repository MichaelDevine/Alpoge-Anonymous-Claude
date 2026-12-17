import Proofs.MvPolynomial.MvpolyMatrixSubmodule38

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : AuxNs852 g q m C Γ} {Y' : AuxNs852 g q m' C' Γ}

private theorem eq_of_matrix_complex_lem_95 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : aux_sym_4990 Ω) (β : aux_sym_6119 (Fin g) 2) (l) :
    aux_sym_79 1 (16 • aux_sym_5846 l) (aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω)) = aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := aux_sym_9272 β
  have e : 16 • aux_sym_5846 l = aux_sym_5846 ((16 : ℤ) • l) := by
    rw [aux_eq_lem_10001, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [aux_sym_79, e, complex_eq_lem_250 h_step_54887, ← aux_lem_5761, ← aux_lem_32162, ← aux_lem_32162, ← mul_assoc, ← aux_lem_32162, ← aux_eq_lem_6377,
    show (2 : ℝ) • aux_sym_283 β = aux_sym_5846 w from hw, aux_eq_lem_5543]
  refine (congrArg (· * _) ((eq_of_complex_lem_13 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans aux_eq_lem_5043)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem AuxNs852.AuxNs6401.exists_of_matrix_linear_map_lem {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.AuxNs6401 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : aux_sym_4990 Ω) (linear : ∀ a, aux_sym_5201 Ω (W a) = T *ᵥ aux_sym_5201 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = aux_sym_5846 l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.auxDef_8468 Y' (4 ^ j) (Y.aux_sym_38 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h_step_54887 even_two two_ne_zero 0)
  rw [aux_eq_lem_13289 h_step_54887] at hβ
  replace hβ : aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have aux_sym_7140 (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [aux_eq_lem_6377, aux_eq_lem_9227, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.aux_sym_2293.mvpoly_complex_eq_lem_22 j (F := fun x => Y'.ψ i (r • U x) * aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) (r • W x)) ?_ fun l hl => ?_
    · have aux_sym_5811 := aux_sym_8435.aux_decl_100 (k := 1) Y.cover.aux_sym_5808 (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.aux_sym_5808, h_step_54887⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.aux_sym_2293.isTheta i).1, h_step_54887.aux_sym_5811.aux_sym_79 h_step_54887 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [complex_eq_lem_304, linear', smul_mulVec],
          fun a => by simp [complex_eq_lem_304, linear, smul_mulVec]⟩)
        fun a b => by simpa using aux_sym_7140 a b
      simpa using aux_sym_5811
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.aux_sym_2293.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (eq_of_matrix_complex_lem_95 h_step_54887 β l') (r • W x)
      rw [← p, ← p', aux_sym_79, aux_sym_79.eq_1 1 (16 • U l), aux_sym_79.eq_1 1 (16 • aux_sym_5846 l'), ← aux_sym_7140, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, aux_lem_32162]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.aux_sym_9165 a) (Q i) = aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) (W (16 • a)) * Y'.aux_sym_9165 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.aux_ne_zero_lem_1044 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := complex_iff_lem_5.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := complex_iff_lem_5.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (aux_sym_79 1 (aux_sym_283 β) (aux_sym_4578 Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.aux_sym_9165 a = fun i => c * Y.aux_sym_9165 b i from funext hc, eval_of_mvpoly_lem_5 (hQ i),
      value', hc']
    ring

end AuxNs4304
