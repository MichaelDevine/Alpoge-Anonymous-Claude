import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Matrix.MatrixRingHomComplexEq5

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs aux_sym_4240.K

def auxDef_10726 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def auxDef_9068 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def listSumDef (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def listSumDef_13 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * auxDef_10726 N g B i
  let u' := fun i => M / N * auxDef_9068 N g B i
  let l := auxDef_10726 (N * M) g L
  let l' := auxDef_9068 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (listSumDef (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem list_sum_eq_lem_12 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem aux_eq_lem_12669 (b : aux_sym_6119 (Fin g) s) (i : Fin g) :
    auxDef_10726 s g (auxDef_12421 b) i = b.1 i ∧ auxDef_9068 s g (auxDef_12421 b) i = b.2 i :=
  ⟨congrArg (fun c : aux_sym_6119 (Fin g) s => (c.1 i : ℕ)) ((aux_sym_9982 g s).symm_apply_apply b),
    congrArg (fun c : aux_sym_6119 (Fin g) s => (c.2 i : ℕ)) ((aux_sym_9982 g s).symm_apply_apply b)⟩

theorem aux_eq_lem_1191 {f f' : ℕ → ℕ} (b : aux_sym_6119 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    listSumDef s g f f' = auxDef_12421 b := by
  simp [listSumDef, list_sum_eq_lem_12, auxDef_12421, finFunctionFinEquiv_apply, h]

theorem iff_of_matrix_complex_lem [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) {W : ℕ → ℕ → ℂ}
    (aux_sym_7892 : ∀ r : aux_sym_6119 (Fin g) M, aux_sym_1156 M Ω r = W (listSumDef (N * M) g (auxDef_10726 M g (auxDef_12421 r))
      (auxDef_9068 M g (auxDef_12421 r))) 0) (l : aux_sym_6119 (Fin g) (N * M)) (b : aux_sym_6119 (Fin g) N) :
    listSumDef_13 g N M (ex (1 / M ^ 2)) W (auxDef_12421 l) (auxDef_12421 b) ↔
      aux_sym_296 N Ω (aux_decl_185 M (up l)) b = W (auxDef_12421 l) (auxDef_12421 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : aux_sym_6119 (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have aux_sym_4111 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [aux_sym_4111, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : aux_decl_185 M (up l) + aux_sym_283 b = aux_sym_283 r + aux_sym_5846 q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := aux_sym_7892 r
  simp only [listSumDef, list_sum_eq_lem_12, aux_eq_lem_12669] at col
  simp only [listSumDef_13, listSumDef, list_sum_eq_lem_12, aux_eq_lem_12669, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (ne_zero_of_complex_lem_37 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (ne_zero_of_complex_lem_37 _)), aux_eq_lem_13289 h, aux_sym_79, e, complex_eq_lem_355 h, ← aux_lem_5761, ← aux_lem_32162, ← mul_assoc,
    ← aux_lem_32162, mul_right_comm, power, power, ← aux_lem_32162, aux_sym_1156]
  congr 2
  simp only [sym, dotProduct, aux_sym_283, aux_sym_4111, aux_decl_185, aux_sym_5846, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem ring_hom_complex_iff_lem [NeZero M] {ζ : aux_sym_4014} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : aux_sym_4014 →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem computable_iff_lem_3 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → aux_sym_4014) (y : ℕ → aux_sym_4014),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (listSumDef (N * M) g (auxDef_10726 M g j) (auxDef_9068 M g j)) 0) →
    (ringHomComplexDef (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (auxDef_12421 l) (auxDef_12421 b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((aux_sym_3755 fun b => y (aux_sym_9982 g M b) ≠ 0) ∧
        AuxNs2290 ζ (D (g + M)) (T (g + M)) fun b => y (aux_sym_9982 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, listSumDef_13 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := ring_hom_complex_ne_zero_lem
  obtain ⟨A, hA, -, aux_sym_9358⟩ := aux_sym_2504.complex_computable_ne_zero_lem_2
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ h_step_21241 hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : aux_sym_6119 (Fin g) M) : aux_sym_4578 Ω (aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 c)) = aux_sym_1156 M Ω c :=
    congrArg _ (by ext <;> simp [aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366])
  have rule {e : aux_sym_4014 →+* ℂ} {κ ζ} (aux_sym_6518 : κ ≠ 0) (L B) :
      listSumDef_13 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ listSumDef_13 g N M ζ W L B := by
    simp only [listSumDef_13]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' aux_sym_6518, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, aux_sym_6518, w⟩ => ?_, fun ⟨ζ, p, ⟨aux_sym_8905, aux_sym_2835⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := eq_of_ring_hom_complex_lem_32 e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : aux_sym_6119 (Fin g) M) : aux_sym_1156 M Ω r = κ * e (W (listSumDef (N * M) g (auxDef_10726 M g (auxDef_12421 r))
        (auxDef_9068 M g (auxDef_12421 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [aux_eq_lem_13289 h, aux_sym_79, show aux_sym_283 (0 : aux_sym_6119 (Fin g) N) = 0 by ext <;> simp [aux_sym_283], ← aux_eq_lem_1191 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (aux_eq_lem_12669 r),
        ← aux_eq_lem_1191 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (aux_sym_4578 Ω) (aux_sym_10726 r)).trans (.trans (b := aux_sym_4578 Ω (aux_decl_185 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, listSumDef, ex] using this
    have v (r : aux_sym_6119 (Fin g) M) : aux_sym_4578 Ω (aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 r)) = κ * e (y (aux_sym_9982 g M r)) := by
      rw [val, hy _ (aux_sym_9982 g M r).2]
      exact col r
    refine ⟨_, ring_hom_complex_iff_lem.2 ⟨e, z⟩, ⟨fun b => (aux_sym_2504.ne_zero_of_matrix_complex_lem_17 (h_step_21241.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := aux_sym_9358 g M l (.trans (by decide) (h_step_21241.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, aux_sym_4240.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [aux_sym_2504.aux_sym_8261, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => aux_sym_6518))
    · obtain ⟨l, hl⟩ := (aux_sym_9982 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (aux_sym_9982 g N).surjective ⟨B, hB⟩
      obtain rfl : auxDef_12421 l = L := congrArg Fin.val hl
      obtain rfl : auxDef_12421 b = B := congrArg Fin.val hb
      exact (rule aux_sym_6518 _ _).1 (z ▸ (iff_of_matrix_complex_lem hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := ring_hom_complex_iff_lem.1 p
  obtain ⟨κ, Ω, aux_sym_6518, h, v⟩ := null g M aux_sym_4014 e ζ z (h_step_21241.trans hM) M₀ _ aux_sym_8905 fun l le x hx => aux_sym_2835 l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, aux_sym_6518, fun l b => (iff_of_matrix_complex_lem (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (aux_sym_9982 g M r).2)))) l b).1 (z ▸ (rule aux_sym_6518 _ _).2 (w _ (aux_sym_9982 g _ l).2 _ (aux_sym_9982 g _ b).2))⟩

end AuxNs4304
