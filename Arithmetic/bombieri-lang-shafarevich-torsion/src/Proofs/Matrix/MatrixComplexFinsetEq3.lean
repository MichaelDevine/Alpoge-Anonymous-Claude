import Proofs.Matrix.MatrixComplexEq6
import Proofs.Measure.MeasureMatrixDetLe4
import Proofs.Matrix.MatrixComplexCompact

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

theorem AuxNs3304.aux_lem_9833 : ∃ s : AuxNs3304 g M, s.AuxNs90 ∧ s.aux_sym_6674 = complexDerivDef_40 M := by
  let s : AuxNs3304 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.aux_sym_6674 = complexDerivDef_40 M := by
    funext P r
    simp [AuxNs3304.aux_sym_6674, s]
  have k (P) : s.aux_sym_9908 P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, AuxNs6727.aux_sym_62, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem AuxNs3304.aux_exists_lem_533 (r s : AuxNs3304 g M) :
    ∃ u : AuxNs3304 g M, ∀ P Q R, r.aux_sym_9908 P Q → s.aux_sym_9908 Q R → u.aux_sym_9908 P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.fld_289.comp r.fld_289, s.fld_493.comp r.fld_493,
    fun x => by rw [mul_pow, r.aux_sym_757, s.aux_sym_757, one_mul], fun χ h => s.aux_sym_6206 _ (r.aux_sym_6206 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_step_5013, h_step_42966, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_step_5013 c0, mul_ne_zero h_step_42966 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, AuxNs3304.aux_sym_6674, h', AuxNs3304.aux_sym_6674, AuxNs3304.aux_sym_6674, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem AuxNs3304.AuxNs90.aux_exists_lem_533 {r s : AuxNs3304 g M} (hr : r.AuxNs90) (hs : s.AuxNs90) :
    ∃ u : AuxNs3304 g M, u.AuxNs90 ∧ ∀ P Q R, r.aux_sym_9908 P Q → s.aux_sym_9908 Q R → u.aux_sym_9908 P R := by
  obtain ⟨u, hu⟩ := r.aux_exists_lem_533 s
  refine ⟨u, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, aux_sym_5944, e'⟩ := hs.1 Y hY
    exact ⟨Z, aux_sym_5944, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z aux_sym_5944
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem aux_le_lem_5554 {K : ℕ} (h : AuxNs4698 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, sumDef_36 P (fun i => n i / M) ≤ sumDef_36 P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | sumDef_36 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * sumDef_36 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [sumDef_36, mul_add] at h2
    have aux_sym_10106 : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at aux_sym_10106
      exact aux_sym_10106.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : sumDef_36 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [sumDef_36, matrixComplexDef_105]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => sumDef_36 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : sumDef_36 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem eq_of_complex_lem_666 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    sumDef_36 (Ω, z + aux_sym_5201 Ω a) x = sumDef_36 (Ω, z) (x + a.1) - sumDef_36 (Ω, z) a.1 := by
  have e (i) : (aux_sym_5201 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← aux_eq_lem_14910]; simp [aux_sym_5201, aux_sym_822]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [sumDef_36, matrixComplexDef_105, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem AuxNs143.aux_lem_27341 (h : AuxNs143 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, AuxNs5380 M (Ω, w) ∧ z = w + aux_sym_5201 Ω (aux_decl_185 M l) := by
  obtain ⟨n, hn⟩ := aux_le_lem_5554 (P := (Ω, z)) h.aux_sym_325 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ aux_sym_822 x) i).re
  refine ⟨(-n, fun i => M * m i), z + aux_sym_5201 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + aux_sym_5201 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ aux_sym_822 x) i).re - m i := by
      simp [aux_sym_5201, aux_sym_822]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [eq_of_complex_lem_666 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : aux_decl_185 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [aux_decl_185, aux_sym_5846, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.aux_sym_5808.aux_lem_29120
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem aux_exists_lem_389 (hM : M ≠ 0) (h₂ : Even M) (h : aux_sym_4990 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen AuxNs57 Ω W) (z : Fin g → ℂ) :
    ∃ (s : AuxNs3304 g M) (w : Fin g → ℂ), s.AuxNs90 ∧ s.aux_sym_9908 (Ω, z) (W, w) := by
  have aux_sym_625 {Z : Matrix (Fin g) (Fin g) ℂ} (k : aux_sym_4990 Z) (w) : ∃ a, aux_sym_5201 Z a = w := by
    obtain ⟨E, hE⟩ := k.aux_lem_29120
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := AuxNs3304.aux_lem_9833 (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, AuxNs6727.aux_sym_62, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_complex_eq_lem_49
    obtain ⟨s, hs⟩ := T.aux_exists_lem_389 hM h₂
    have k (Z) (aux_sym_5944 : aux_sym_4990 Z) (a) : s.aux_sym_9908 (Z, aux_sym_5201 Z a) (f Z, aux_sym_5201 (f Z) (T.map a)) :=
      (hf Z aux_sym_5944).2.2.elim fun κ => hs _ _ κ a aux_sym_5944 (hf Z aux_sym_5944).1
    have mod : s.AuxNs90 := by
      constructor
      · rintro ⟨Z, v⟩ aux_sym_5944
        obtain ⟨a, rfl⟩ := aux_sym_625 (Z := Z) aux_sym_5944 v
        exact ⟨_, (hf Z aux_sym_5944).1, k Z aux_sym_5944 a⟩
      · rintro ⟨Z, v⟩ aux_sym_5944
        obtain ⟨a, rfl⟩ := aux_sym_625 (Z := Z) aux_sym_5944 v
        obtain ⟨Y, hY, rfl⟩ := (hf Z aux_sym_5944).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.aux_exists_lem_533 mod
    obtain ⟨a, rfl⟩ := aux_sym_625 (aux_lem_30932 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (aux_lem_30932 c h) a)⟩

theorem aux_lem_27341 (hM : M ≠ 0) (h₂ : Even M) (h : aux_sym_4990 P.1) :
    ∃ (s : AuxNs3304 g M) (Q : matrixComplexDef_67 g), s.AuxNs90 ∧ AuxNs5380 M Q ∧ s.aux_sym_9908 P Q := by
  obtain ⟨W, hW, c⟩ := aux_lem_15611 h
  obtain ⟨r, v, r₁, r₂⟩ := aux_exists_lem_389 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.aux_lem_27341 hM v
  obtain ⟨s, hs⟩ := aux_lem_14754 (g := g) hM l
  have mod : s.AuxNs90 := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - aux_sym_5201 X.1 (aux_decl_185 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + aux_sym_5201 X.1 (aux_decl_185 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - aux_sym_5201 X.1 (aux_decl_185 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.aux_exists_lem_533 mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.aux_sym_5808)⟩

end AuxNs4304
