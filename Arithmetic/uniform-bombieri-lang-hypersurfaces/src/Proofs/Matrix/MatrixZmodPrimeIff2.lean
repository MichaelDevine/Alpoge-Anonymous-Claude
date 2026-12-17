import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

namespace AuxNs3019.AuxNs6114.AuxNs3489

open Matrix
open scoped Classical

namespace AuxNs4264

variable {p : ℕ}

theorem zmod_iff_of_prime_lem [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (w : Fin 2 → ZMod p) :
    (∃ t : ZMod p, w = t • ν) ↔ ν 0 * w 1 - ν 1 * w 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases h0 : ν 0 = 0
    · have h1 : ν 1 ≠ 0 := by
        intro h1
        exact hν (funext fun i => by fin_cases i <;> simp [h0, h1])
      have hw : w 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h1
      refine ⟨w 1 / ν 1, funext fun i => ?_⟩
      fin_cases i <;> simp [hw, h0, div_mul_cancel₀ _ h1]
    · refine ⟨w 0 / ν 0, funext fun i => ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h

theorem matrix_zmod_eq_of_prime_lem_3 [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (w : Fin 2 → ZMod p) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), ν ᵥ* M = w := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hν
  refine ⟨fun r c => if r = k then (ν k)⁻¹ * w c else 0, funext fun c => ?_⟩
  simp [vecMul, dotProduct, mul_ite, ← mul_assoc, mul_inv_cancel₀ hk]

noncomputable def auxDef_618 (ν : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
  AddMonoidHom.mk' (fun a => ν 0 * (ν ᵥ* a) 1 - ν 1 * (ν ᵥ* a) 0) fun a b => by
    simp only [vecMul_add, Pi.add_apply]
    ring

theorem matrix_zmod_eq_of_prime_lem_2 [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) :
    matrixZmodDef_41 ν = ((auxDef_618 ν).ker : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  ext a
  simp only [matrixZmodDef_41, Set.mem_ofPred_eq, SetLike.mem_coe, AddMonoidHom.mem_ker]
  exact zmod_iff_of_prime_lem hν _

theorem surjective_of_zmod_prime_lem [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) :
    Function.Surjective (auxDef_618 ν) := by
  obtain ⟨M, hM⟩ := matrix_zmod_eq_of_prime_lem_3 hν (Pi.single 1 1)
  have h1 : auxDef_618 ν M = ν 0 := by
    simp [auxDef_618, hM]
  have h2 : ∀ (s : ZMod p) (a : Matrix (Fin 2) (Fin 2) (ZMod p)), auxDef_618 ν (s • a) = s * auxDef_618 ν a := by
    intro s a
    simp only [auxDef_618, AddMonoidHom.mk'_apply, vecMul_smul, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨N, hN⟩ := matrix_zmod_eq_of_prime_lem_3 hν (Pi.single 0 1)
  have h3 : auxDef_618 ν N = -ν 1 := by
    simp [auxDef_618, hN]
  intro y
  by_cases h0 : ν 0 = 0
  · have h_step_48525 : ν 1 ≠ 0 := by
      intro h_step_48525
      exact hν (funext fun i => by fin_cases i <;> simp [h0, h_step_48525])
    refine ⟨(-y / ν 1) • N, ?_⟩
    rw [h2, h3]
    field_simp
  · refine ⟨(y / ν 0) • M, ?_⟩
    rw [h2, h1]
    field_simp

theorem eq_of_zmod_prime_lem_10 [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) : (matrixZmodDef_41 ν).ncard = p ^ 3 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcard := (auxDef_618 ν).ker.card_mul_index
  rw [AddSubgroup.index_ker, (auxDef_618 ν).range_eq_top.2 (surjective_of_zmod_prime_lem hν), AddSubgroup.card_top,
    Nat.card_zmod] at hcard
  have hM : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 3 * p := by
    simp [Nat.card_eq_fintype_card, Matrix]
    ring
  rw [hM] at hcard
  rw [matrix_zmod_eq_of_prime_lem_2 hν, ← Nat.card_coe_set_eq]
  exact Nat.eq_of_mul_eq_mul_right hp hcard

noncomputable def matrixZmodPrimeDef_16 [Fact p.Prime] (ν : Fin 2 → ZMod p) (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => a ≠ 0 ∧ ∃ t : ZMod p, a = (c : ZMod p) • (ν ᵥ* m) + t • ν

theorem zmod_iff_of_matrix_prime_lem [Fact p.Prime] {ν : Fin 2 → ZMod p} {c : (ZMod p)ˣ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p)} {a : Fin 2 → ZMod p} :
    a ∈ matrixZmodPrimeDef_16 ν c m ↔ a ≠ 0 ∧ ∃ t : ZMod p, a = (c : ZMod p) • (ν ᵥ* m) + t • ν := by
  simp [matrixZmodPrimeDef_16]

theorem eq_of_matrix_zmod_lem_63 [Fact p.Prime] {ν : Fin 2 → ZMod p} (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixZmodDef_41 ν) :
    matrixZmodPrimeDef_16 ν c (m + a) = matrixZmodPrimeDef_16 ν c m := by
  obtain ⟨s, hs⟩ := ha
  ext x
  simp only [zmod_iff_of_matrix_prime_lem, vecMul_add, hs]
  constructor
  · rintro ⟨hx, t, rfl⟩
    exact ⟨hx, c * s + t, by module⟩
  · rintro ⟨hx, t, rfl⟩
    exact ⟨hx, t - c * s, by module⟩

theorem eq_of_matrix_zmod_lem_86 [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZmodDef_41 ν)
    (hu : IsUnit g) : matrixZmodPrimeDef_16 ν c (m * g) = (matrixZmodPrimeDef_16 ν c m).image (· ᵥ* g) := by
  obtain ⟨s, hs⟩ := hg
  obtain ⟨G, rfl⟩ := hu
  have hinv : ∀ v : Fin 2 → ZMod p, v ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p)) ᵥ* ↑G⁻¹ = v := by
    intro v
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hν
    rw [← hinv ν, hs, zero_smul, zero_vecMul]
  ext y
  simp only [Finset.mem_image, zmod_iff_of_matrix_prime_lem, ← vecMul_vecMul]
  constructor
  · rintro ⟨hy, t, rfl⟩
    have hx : ((c : ZMod p) • (ν ᵥ* m) + (t * s⁻¹) • ν) ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        (c : ZMod p) • (ν ᵥ* m ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p))) + t • ν := by
      rw [add_vecMul, smul_vecMul, smul_vecMul, hs, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    refine ⟨_, ⟨?_, t * s⁻¹, rfl⟩, hx⟩
    intro h0
    rw [h0, zero_vecMul] at hx
    exact hy hx.symm
  · rintro ⟨x, ⟨hx, t, rfl⟩, rfl⟩
    refine ⟨?_, t * s, ?_⟩
    · intro h0
      apply hx
      rw [← hinv (_ + _), h0, zero_vecMul]
    · rw [add_vecMul, smul_vecMul, smul_vecMul, hs, smul_smul]

end AuxNs4264

theorem aux_lem_20781 : AuxNs4264 := by
  intro p _ ν _ hν he
  choose X hX using fun h : (ZMod p)ˣ =>
    AuxNs4264.matrix_zmod_eq_of_prime_lem_3 hν (((h⁻¹ : (ZMod p)ˣ) : ZMod p) • zmodDef_9 p)
  refine ⟨AuxNs4264.matrixZmodPrimeDef_16 ν, X, AuxNs4264.eq_of_zmod_prime_lem_10 hν,
    fun i m h => (AuxNs4264.zmod_iff_of_matrix_prime_lem.1 h).1 rfl,
    fun i m a ha => AuxNs4264.eq_of_matrix_zmod_lem_63 i m ha,
    fun i m g hg hu => AuxNs4264.eq_of_matrix_zmod_lem_86 hν i m hg hu, ?_, ?_⟩
  · intro i j k hjk
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [AuxNs4264.zmod_iff_of_matrix_prime_lem, hX] at ha hb
    obtain ⟨-, t, rfl⟩ := ha
    obtain ⟨-, t', h⟩ := hb
    set d : ZMod p := (i : ZMod p) * ↑j⁻¹ - i * ↑k⁻¹ with h_step_42880
    have hd : d ≠ 0 := by
      intro hd
      apply hjk
      have h1 : ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) = ((i * k⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [Units.val_mul, Units.val_mul]
        exact sub_eq_zero.1 hd
      exact inv_inj.1 (mul_left_cancel (Units.ext h1))
    have h2 : d • zmodDef_9 p = (t' - t) • ν := by
      rw [h_step_42880]
      simp only [smul_smul] at h
      linear_combination (norm := module) h
    apply he (d⁻¹ * (t' - t))
    rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro i
    ext a
    simp only [AuxNs4264.zmod_iff_of_matrix_prime_lem, zmodFinsetDef_8, Finset.mem_filter, Finset.mem_univ, true_and, hX,
      smul_smul, Units.mul_inv, one_smul]
    constructor
    · exact And.right
    · rintro ⟨t, rfl⟩
      refine ⟨fun h => he (-t) ?_, t, rfl⟩
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h

end AuxNs3019.AuxNs6114.AuxNs3489
