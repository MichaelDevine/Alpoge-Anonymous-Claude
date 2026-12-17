import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_7320 (AuxNs222 aux_sym_8878 AuxNs6370 auxDef_751 AuxNs85)

theorem aux_eq_lem_16341 (A B : AuxNs196 g ℤ) : aux_sym_345 (A + B) = aux_sym_345 A + aux_sym_345 B := by ext i j; simp [aux_sym_345]
theorem aux_eq_lem_1809 (A B : AuxNs196 g ℤ) : aux_sym_345 (A - B) = aux_sym_345 A - aux_sym_345 B := by ext i j; simp [aux_sym_345]
theorem aux_eq_lem_4649 (n : ℤ) (A : AuxNs196 g ℤ) : aux_sym_345 (n • A) = (n : ℚ) • aux_sym_345 A := by
  ext i j; simp only [aux_sym_345, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_7875 (A B : AuxNs196 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem aux_sym_7332 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem trace_eq_lem_14 (A : AuxNs196 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem trace_eq_lem_38 (A : AuxNs196 g ℤ) : (aux_sym_345 A).trace = (A.trace : ℤ) := by simp [aux_sym_345, Matrix.trace]
theorem trace_eq_lem_68 (N : ℕ) (A : AuxNs196 g ℤ) : (aux_sym_3555 N A).trace = (A.trace : ℤ) := by simp [aux_sym_3555, Matrix.trace]
theorem aux_iff_lem_1915 {τ : aux_sym_3628 g} {Y : AuxNs196 g ℝ} : Y ∈ aux_sym_19 τ ↔ aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := Iff.rfl

theorem eq_of_trace_lem_2 (l1 : AuxNs382) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_3490 : aux_sym_1764) (aux_sym_9088 : AuxNs5361) {𝔥 𝔩 : Lie g} {τ : aux_sym_3628 g}
    (a : auxDef_751 𝔥 τ) (hl : AuxNs85 𝔩 τ) {C : AuxNs196 g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    aux_sym_822 τ * toR C = toR C * aux_sym_822 τ := by
  have aux_sym_2033 := ((l1 g).1 τ a.1.1).1
  have am := ((aux_sym_3490 g).2.2.2.2 τ a.1.1).1
  have aux_sym_8407 : ∀ Z ∈ aux_sym_4713 𝔥, Z * toR C - toR C * Z ∈ aux_sym_4713 (aux_decl_364 τ) := fun Z aux_sym_5944 => by
    induction aux_sym_5944 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := aux_sym_7332 (a.2 A hA C hC)
      rwa [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have aux_sym_6691 : aux_sym_822 τ * toR C - toR C * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
    refine (((aux_sym_5791 g _ τ ((aux_sym_9088 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨aux_sym_8407 _ a.1.2.2, aux_iff_lem_1915.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), aux_sym_2033]; noncomm_ring
  have o' : ∀ Z ∈ aux_sym_4713 𝔩, (toR C * Z).trace = 0 := fun Z aux_sym_5944 => by
    induction aux_sym_5944 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (aux_eq_lem_4133 C A)).symm.trans (by rw [trace_eq_lem_14, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((aux_sym_10256 g 𝔩 τ hl.1.1).2.1 _ aux_sym_6691 fun Z aux_sym_5944 => ?_)
  induction aux_sym_5944 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem aux_lem_25299 {D N : ℕ} (h : 0 < D) {A B : AuxNs196 g ℤ} (c : AuxNs1940 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    AuxNs1940 N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem of_ring_hom_complex_lem_35 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) (c0 : AuxNs195) (g2 : AuxNs222) (aux_sym_8244 : aux_sym_8878)
    (aux_sym_421 : AuxNs6370) {σ : ℂ ≃+* ℂ} {τ : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (mk : AuxNs1714 σ τ τ u)
    (h4 : AuxNs1940 4 (u 4) 1 ∨ AuxNs1940 4 (u 4) (-1)) {𝔥 : Lie g} (a : auxDef_751 𝔥 τ) : AuxNs339 u 𝔥 𝔥 := by
  intro N aux_sym_3759 A hA
  obtain ⟨𝔩, hl⟩ := (aux_sym_421 g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((aux_sym_3490 g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, aux_sym_1531, hD⟩ := (aux_sym_10256 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have aux_sym_2158 : aux_sym_345 ((D : ℤ) • A - B) = (D : ℚ) • aux_sym_345 A - aux_sym_345 B := by rw [aux_eq_lem_1809, aux_eq_lem_4649, Int.cast_natCast]
  have aux_sym_10237 : aux_sym_345 ((D : ℤ) • A - B) ∈ 𝔥 := aux_sym_2158 ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have aux_sym_6769 : AuxNs1940 (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := eq_of_trace_lem_2 l1 aux_sym_10256 aux_sym_5791 aux_sym_3490 aux_sym_9088 a hl aux_sym_10237 (aux_sym_2158 ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', aux_sym_519⟩ := (aux_sym_8244 g σ τ u _ mk p).2 𝔩 hl B hB
  replace aux_sym_519 : AuxNs1940 (D * N) _ _ := aux_sym_519
  have c1 : AuxNs1940 (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [aux_sym_4059] at aux_sym_519 aux_sym_6769 ⊢
    rw [add_mul, map_add, ← aux_sym_519, ← aux_sym_6769, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := aux_sym_10034 (aux_sym_7878 _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := aux_sym_7137 (Dvd.intro N rfl) (aux_sym_10467 (aux_sym_10034 c1 (aux_sym_7878 _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have aux_sym_801 : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : aux_sym_345 (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := aux_eq_lem_16341 B' _ ▸ add_mem (le hB') aux_sym_10237
    rw [aux_sym_801, aux_eq_lem_4649] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [aux_sym_801, smul_mul_assoc] at c1
    have co := mk.aux_sym_6375 N (D * N) p (Dvd.intro_left D rfl)
    exact aux_sym_10467 (aux_sym_10034 co (aux_sym_7878 _ A))
      (aux_sym_10467 (aux_lem_25299 aux_sym_1531 c1) (aux_sym_10034 (aux_sym_7878 _ _) (aux_lem_27892 co)))

theorem trace_eq_lem_31 {𝔥 : Lie g} {D : ℕ} {v : aux_decl_822 g ℤ} (p : AuxNs244 𝔥 D v) (A : AuxNs196 g ℤ) {Y : AuxNs196 g ℤ} (h : aux_sym_345 Y ∈ 𝔥) :
    (aux_sym_387 v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← aux_sym_2869, ← aux_sym_2869, trace_eq_lem_38, trace_eq_lem_38, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem aux_sym_9442 {N : ℕ} (v : aux_decl_822 g ℤ) {A B : AuxNs196 g ℤ} (h : AuxNs1940 N A B) : AuxNs1940 N (aux_sym_387 v A) (aux_sym_387 v B) := fun i j => by
  simp only [aux_sym_387, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem aux_lem_8073 {u u' : ℕ → AuxNs196 g ℤ} (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N'))
    (inv : ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1 ∧ AuxNs1940 N (u N * u' N) 1) {𝔥 h_step_36266 : Lie g} (k : AuxNs339 u 𝔥 h_step_36266)
    (k' : AuxNs339 u' h_step_36266 𝔥) {D : ℕ} {v v' : aux_decl_822 g ℤ} (p : AuxNs244 𝔥 D v) (p' : AuxNs244 h_step_36266 D v') {N : ℕ} (aux_sym_3759 : 0 < N)
    {A B : AuxNs196 g ℤ} (h : AuxNs1940 N (u N * A) (B * u N)) : AuxNs1940 N (u N * aux_sym_387 v A) (aux_sym_387 v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 aux_sym_3759
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := aux_sym_6375 N _ q d
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := inv _ q
  obtain ⟨E, hE, aux_sym_9789⟩ := k _ q (aux_sym_387 v A) (p.2 A).1
  have aux_sym_5555 := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have aux_sym_519 : AuxNs1940 N (U * A * U') B := by
    have a := aux_sym_4059.1 h
    have b := aux_sym_4059.1 (aux_sym_7137 d aux_sym_4725)
    rw [aux_sym_4059] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : aux_sym_345 (E - aux_sym_387 v' (U * A * U')) ∈ h_step_36266 := aux_eq_lem_1809 E _ ▸ sub_mem hE (p'.2 _).1
  have aux_sym_6010 : AuxNs1940 N E (aux_sym_387 v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', aux_sym_2906⟩ := aux_sym_5555 _ (p'.2 (single j i 1)).1
    have t1 := trace_eq_lem_31 p' (single j i 1) mZ
    have t2 := trace_eq_lem_31 p' (U * A * U') (p'.2 (single j i 1)).1
    have aux_sym_9222 := trace_eq_lem_31 p A hY'
    generalize aux_sym_387 v' (single j i 1) = Y at *
    have aux_sym_8421 : ((D * N : ℕ) : ℤ) ∣ (Y * (E - aux_sym_387 v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : AuxNs196 g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← trace_eq_lem_68, ← trace_eq_lem_68, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, aux_sym_4059.1 aux_sym_2906, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', aux_sym_4059.1 aux_sym_7635, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * aux_sym_387 v A * U' * Y).trace : ℤ) := by
        rw [← trace_eq_lem_68, ← trace_eq_lem_68, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', aux_sym_4059.1 aux_sym_9789, map_mul, mul_assoc _ (aux_sym_3555 _ U),
          ← map_mul _ U, aux_sym_4059.1 aux_sym_4725, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, aux_sym_9222, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at aux_sym_8421
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) aux_sym_8421
  exact aux_sym_10467 (aux_sym_10034 co (aux_sym_7878 _ _)) (aux_sym_10467 (aux_sym_7137 d aux_sym_9789)
    (aux_sym_10034 (aux_sym_10467 aux_sym_6010 (aux_sym_9442 v' aux_sym_519)) (aux_lem_27892 co)))

theorem aux_lem_2973 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) (c0 : AuxNs195) (g2 : AuxNs222) (aux_sym_8244 : aux_sym_8878)
    (aux_sym_421 : AuxNs6370) {σ : ℂ ≃+* ℂ} {τ : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (mk : AuxNs1714 σ τ τ u)
    (h4 : AuxNs1940 4 (u 4) 1 ∨ AuxNs1940 4 (u 4) (-1)) {𝔥 : Lie g} (a : auxDef_751 𝔥 τ) {D : ℕ} {v : aux_decl_822 g ℤ} (p : AuxNs244 𝔥 D v)
    {N : ℕ} (aux_sym_3759 : 0 < N) {A B : AuxNs196 g ℤ} (h : AuxNs1940 N (u N * A) (B * u N)) :
    AuxNs1940 N (u N * aux_sym_387 v A) (aux_sym_387 v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine aux_lem_8073 mk.aux_sym_6375 (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (of_ring_hom_complex_lem_35 l1 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_9088 c0 g2 aux_sym_8244 aux_sym_421 mk h4 a)
    (of_ring_hom_complex_lem_35 l1 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_9088 c0 g2 aux_sym_8244 aux_sym_421 mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p aux_sym_3759 h
  all_goals
    have e := aux_sym_4059.1 (hu 4 (by norm_num)).1
    rw [aux_sym_4059] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end aux_sym_9078.AuxNs2418
