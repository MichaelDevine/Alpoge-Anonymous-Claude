import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.Matrix.MatrixMod15
import Proofs.Matrix.MatrixComplexDist

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (aux_sym_6119 (Fin g) r → ℂ)}

theorem aux_sym_5412.aux_sym_62 : aux_sym_5412 (1 : End ℂ (aux_sym_6119 (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem aux_sym_5412.mul (h : aux_sym_5412 M) (h' : aux_sym_5412 M') : aux_sym_5412 (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem aux_sym_5412.norm (z : r ≠ 0) (h : aux_sym_5412 M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem aux_sym_5412.aux_sym_8905 (h : aux_sym_5412 M) {y} (k : aux_sym_3755 (M y · ≠ 0)) : aux_sym_3755 (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem complex_le_lem_46 (z : r ≠ 0) : {M : End ℂ (aux_sym_6119 (Fin g) r → ℂ) | aux_sym_5412 M}.Finite ∧
    {M : End ℂ (aux_sym_6119 (Fin g) r → ℂ) | aux_sym_5412 M}.ncard ≤ (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (aux_sym_6119 (Fin g) r → aux_sym_6119 (Fin g) r × Fin (2 * r ^ 2)) → End ℂ (aux_sym_6119 (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (aux_sym_6119 (Fin g) r → ℂ) | aux_sym_5412 M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem aux_sym_5412.aux_decl_130 (z : r ≠ 0) (h : aux_sym_5412 M) : ∃ M', aux_sym_5412 M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, aux_sym_5412 (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ aux_sym_5412.aux_sym_62
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (complex_le_lem_46 z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem aux_lem_25076 (z : r ≠ 0) {b b' : aux_sym_6119 (Fin g) r} (h : aux_sym_9366 b' - aux_sym_9366 b ∈ AuxStruct291 (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := aux_iff_lem_1005.1 h
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem aux_mem_lem_1380 (b : aux_sym_6119 (Fin g) r) (z : r ≠ 0) : r • aux_sym_9366 b ∈ AuxStruct291 (Fin g) := by
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine aux_iff_lem_1005.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [auxDef_6564, aux_sym_9366] <;> field_simp

theorem aux_eq_lem_8155 (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) : ex q ^ (2 * m) = 1 := by
  rw [← aux_eq_lem_6007 k, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem of_complex_lem_463 (d : 2 ∣ r) (z : r ≠ 0) (T : aux_sym_9092 (Fin g) → aux_sym_9092 (Fin g)) (φ : aux_sym_9092 (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ AuxStruct291 _ ↔ m • (T a' - T a) ∈ AuxStruct291 _) (h₂ : 2 • T 0 ∈ AuxStruct291 _)
    (h₃ : ∀ a, r • a ∈ AuxStruct291 _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, aux_sym_4990 Ω → ∃ (Ω' : _) (c : ℂ), aux_sym_4990 Ω' ∧ c ≠ 0 ∧ ∀ a, aux_sym_4578 Ω' (aux_sym_152 a) = c * ex (φ a) * aux_sym_4578 Ω (aux_sym_152 (T a))) :
    ∃ M : End ℂ (aux_sym_6119 (Fin g) r → ℂ), aux_sym_5412 M ∧ ∀ Ω Ω' (c : ℂ), aux_sym_4990 Ω →
      (∀ a, aux_sym_4578 Ω' (aux_sym_152 a) = c * ex (φ a) * aux_sym_4578 Ω (aux_sym_152 (T a))) → aux_sym_8261 r Ω' = c • M (aux_sym_8261 r Ω) := by
  have t : ∀ b : aux_sym_6119 (Fin g) r, r • T (aux_sym_9366 b) ∈ AuxStruct291 (Fin g) := fun b => by
    have e1 := (h₁ 0 (aux_sym_9366 b) r).1 (by rw [sub_zero]; exact aux_mem_lem_1380 b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ AuxStruct291 (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => aux_eq_lem_5893 z (t b)
  have k : ∀ b b' (m : ℕ), m • (aux_sym_9366 b' - aux_sym_9366 b) ∈ AuxStruct291 _ ↔ m • (aux_sym_9366 (π b') - aux_sym_9366 (π b)) ∈ AuxStruct291 _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (aux_iff_lem_1005.2 ⟨_, rfl⟩) (aux_iff_lem_1005.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => aux_lem_25076 z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : aux_sym_6119 (Fin g) r → ℚ := fun b =>
    φ (aux_sym_9366 b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - aux_sym_4960 (auxDef_6564 (l b)) (aux_sym_9366 (π b)))
  let M : End ℂ (aux_sym_6119 (Fin g) r → ℂ) := LinearMap.pi fun b => ex (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), aux_sym_4990 Ω → (∀ a, aux_sym_4578 Ω' (aux_sym_152 a) = c * ex (φ a) * aux_sym_4578 Ω (aux_sym_152 (T a))) →
      aux_sym_8261 r Ω' = c • M (aux_sym_8261 r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (aux_sym_8261 r Ω) b = ex (ψ b) * aux_sym_8261 r Ω (π b) := rfl
    rw [Pi.smul_apply, this, aux_sym_8261, aux_sym_8261, h, hl, aux_eq_lem_15161, aux_eq_lem_16112, aux_eq_lem_395 s, ← aux_eq_lem_16112, aux_eq_lem_1589]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, eq_of_complex_lem_376]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => ex (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (aux_mem_lem_1380 b z)
    obtain ⟨v, aux_sym_6589⟩ := aux_iff_lem_1005.1 (aux_mem_lem_1380 (π b) z)
    have : r * aux_sym_4960 (auxDef_6564 (l b)) (aux_sym_9366 (π b)) = ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * aux_sym_4960 (auxDef_6564 (l b)) (aux_sym_9366 (π b)) = aux_sym_4960 (auxDef_6564 (l b)) (r • aux_sym_9366 (π b)) := by
        rw [aux_sym_4960, aux_sym_4960, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, aux_sym_6589]
      simp [aux_sym_4960, auxDef_6564, dotProduct]
    refine aux_eq_lem_8155 _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r * ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end aux_sym_4240.K.aux_sym_2504

end
