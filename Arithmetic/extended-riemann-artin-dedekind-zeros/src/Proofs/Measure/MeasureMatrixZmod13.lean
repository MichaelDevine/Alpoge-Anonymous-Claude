module

public import Proofs.ZMod.ZmodNnreal7
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem aux_lem_10652 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (matrixDef_314 r s) := by
  have hU : (matrixDef_314 r s).IsUpperTriangular := by
    intro i l hli
    simp only [matrixDef_314]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [matrixDef_314]

theorem of_zmod_lem_269 {m : ℕ} [NeZero m] (s : ZMod m) {Z : aux_sym_1797 → Fin (r + 1) → ZMod m} (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs2909 fun o => aux_sym_8814 s (Z o) := by
  have hs : Function.Surjective (matrixDef_314 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (aux_lem_10652 r s)
  exact aux_sym_5944.comp (aux_lem_30302 (Matrix.mulVecLin (matrixDef_314 r s)).toAddMonoidHom hs)


theorem aux_lem_22160 {m : ℕ} [NeZero m] {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} (hE : AuxNs2909 E) (φ : Φ) :
    AuxNs2909 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (aux_lem_30302 f hf)

theorem of_zmod_lem_105 {m : ℕ} [NeZero m] {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} (hE : AuxNs2909 E) (φ : Φ) :
    AuxNs2909 fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (aux_lem_22160 hE φ).comp (aux_lem_30302 f hf)

theorem zmod_lem_134 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : aux_decl_584 r)
    (Z : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).aux_decl_62 (zmodDef_159 (w.sys P h) n b Z (some u)) =
      w.aux_decl_413 P n b (fun i o => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [zmodDef_159, zmodDef_34, Cone.aux_decl_413, AuxNs1686.aux_decl_413, AuxNs1686.aux_decl_194, h, ↓reduceDIte]
  exact aux_sym_9833.eq_of_finset_lem_235 (w.core P) _ _

theorem eq_of_zmod_lem_271 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : aux_decl_584 r)
    (Z : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).aux_decl_62 (zmodDef_159 (w.sys P h) n b Z none) = w.aux_decl_413 P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [zmodDef_159, zmodDef_173, Cone.aux_decl_413, AuxNs1686.aux_decl_413, AuxNs1686.aux_decl_194, h, ↓reduceDIte]
  exact aux_sym_9833.eq_of_finset_lem_235 (w.core P) _ _

theorem dist_log_le_of_zmod_lem_17 (P : Nat.Primes) (n : ℕ) (v : AuxNs269) (a : Φ → aux_decl_584 r)
    (ha : ∀ φ i, AuxNs5949 n (a φ i)) {ϱ : ℝ} (h_step_2350 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') {t : ℝ} (aux_sym_9449 : 0 ≤ t)
    (aux_sym_799 : (r + 1) * t ≤ 1) (ht : ∀ α, aux_sym_297 (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).aux_decl_62 (zmodFinsetDef_11 (w := w) P n a E v)) ((w.core P).aux_decl_62 (zmodFinsetDef_11 (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * aux_sym_406 ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ aux_sym_406 s h := fun _ _ => Real.sqrt_nonneg _
  have h_step_31000 : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * aux_sym_406 ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (h_step_2350 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * aux_sym_406 ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * aux_sym_406 ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [zmodFinsetDef_11, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => h_step_31000 φ
  simp only [zmodFinsetDef_11, h, ↓reduceDIte, aux_sym_9833.eq_of_finset_lem_235 (w.core P)]
  refine (dist_sum_le_of_finset_lem_2 _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), aux_sym_297 (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have aux_sym_3246 : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      aux_sym_297 (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (AuxNs325.aux_le_lem_3747 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((sum_le_lem_174 _ _).trans ?_)
    · by_contra aux_sym_8036
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact aux_sym_8036 ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), aux_sym_297 (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have h_step_47576 : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [eq_of_zmod_lem_271 P h, eq_of_zmod_lem_271 P h]
    have := w.dist_log_le_of_zmod_lem P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => h_step_2350 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (aux_lem_22160 hE φ) (aux_lem_22160 h_step_42058 φ) h_step_47576 aux_sym_799
      (fun i => aux_sym_3246 (fun z => z) i)
    simpa using this
  | some u =>
    rw [zmod_lem_134 P h, zmod_lem_134 P h]
    have := w.dist_log_le_of_zmod_lem P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => h_step_2350 φ i m μ)
      (E := fun i o => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (of_zmod_lem_269 _ (aux_lem_22160 hE φ)) (of_zmod_lem_269 _ (aux_lem_22160 h_step_42058 φ)) h_step_47576 aux_sym_799
      (fun i => aux_sym_3246 (fun z => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem aux_le_lem_2898 {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hx
  linarith

theorem aux_lem_16462 {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := aux_le_lem_2898 hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add aux_sym_4786]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg aux_sym_4786.le _)

theorem aux_le_lem_8252 {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg aux_sym_4786.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ aux_sym_4786, ← Real.rpow_add_one aux_sym_4786.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le aux_sym_4786.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul aux_sym_4786.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add aux_sym_4786]; norm_num
    rw [e2] at hs
    have aux_sym_7858 : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub aux_sym_4786, Real.rpow_add aux_sym_4786, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [aux_sym_7858]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add aux_sym_4786, ← ha]; exact hW
  have aux_sym_8407 := aux_lem_16462 (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have aux_sym_6691 := aux_lem_16462 (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg aux_sym_4786.le (-(4 : ℝ))
  linarith

theorem aux_le_lem_2934 {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ aux_sym_4786, ← Real.rpow_add_one aux_sym_4786.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le aux_sym_4786.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul aux_sym_4786.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem aux_le_lem_3600 {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (h_step_31128 : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := aux_le_lem_2934 hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub aux_sym_4786, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add aux_sym_4786]
    field_simp
    ring
  have b := aux_lem_16462 (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 h_step_31128.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem aux_le_lem_791 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have aux_sym_6595 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [aux_sym_6595]
  have aux_sym_8407 := aux_lem_16462 (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem aux_le_lem_3633 {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (aux_sym_9449 : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (aux_sym_8602 : 0 ≤ h) (hh : h ≤ a) : aux_sym_406 t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold aux_sym_406
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow aux_sym_9449 ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul aux_sym_4786.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh aux_sym_8602 (Real.rpow_nonneg aux_sym_4786.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add aux_sym_4786]
  have aux_sym_8407 := aux_lem_16462 (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have aux_sym_6691 := aux_lem_16462 (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg aux_sym_4786.le (-(42 : ℝ))
  linarith

theorem aux_le_lem_8829 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_6595 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [aux_sym_6595]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add aux_sym_4786, Real.rpow_sub aux_sym_4786, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, mul_assoc, ← Real.rpow_add aux_sym_4786]
    norm_num
  have aux_sym_8407 := aux_lem_16462 (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have aux_sym_6691 := aux_lem_16462 (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have aux_sym_5404 := aux_lem_16462 (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end aux_sym_10207.Pair
