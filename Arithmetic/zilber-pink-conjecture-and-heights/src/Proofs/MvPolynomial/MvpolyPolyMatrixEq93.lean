import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix
open AuxNs6498 (aux_decl_38)

section
variable {n : ℕ} (L : MatrixSumStruct n) {R : Type} [CommRing R]

theorem aux_eq_lem_1649 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_8203 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem aux_eq_lem_14240 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_lem_143 (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem sum_eq_lem_824 {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem aux_eq_lem_518 (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have aux_sym_7858 : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, aux_sym_7858]
  rw [sum_eq_lem_824 (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    sum_eq_lem_824 (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    sum_eq_lem_824 (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, sum_lem_143]
end

section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem aux_eq_zero_lem_2091 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem of_complex_lem_541 (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.AuxNs120 L (Lie.aux_sym_1440 L Z) := by
  unfold Lie.aux_sym_1440
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have h_step_5109 : ∀ X : aux_sym_5046 n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have h_step_27276 : D * D * D = 0 := by rw [mul_assoc, d3]
  have aux_sym_6589 : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => aux_eq_lem_518 L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, h_step_5109, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, h_step_27276, zero_mulVec, aux_eq_zero_lem_2091]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, h_step_27276, zero_mul, zero_mulVec, aux_eq_zero_lem_2091]
    rw [aux_sym_6589, aux_sym_6589, aux_sym_6589] at h0
    rw [aux_sym_6589, aux_sym_6589, aux_sym_6589, aux_sym_6589] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_step_5109, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have aux_sym_5663 : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_step_5109, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have aux_sym_5889 : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [aux_sym_5889, aux_eq_lem_1649, aux_eq_lem_1649, aux_eq_lem_14240, aux_sym_6589, aux_sym_6589, aux_sym_6589]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, h_step_5109, aux_sym_5663, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem aux_lem_5002 {N : ℕ} (L : MatrixSumStruct N) {R : Type} [CommRing R] (g : aux_sym_5046 N R) (hg : Lie.AuxNs120 L g) :
    Lie.AuxNs120 L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem subring_complex_lem (m : ℕ) : aux_sym_5566.AuxNs149 m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem complex_finset_eq_lem_15 (hR : aux_sym_5566.auxDef_3761) (hA : aux_sym_5566.auxDef_11238) {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) :
    ∃ S : Finset (aux_sym_5046 N ℚ), ∀ g : aux_sym_5046 N ℂ, Lie.AuxNs120 H.L g → ∃ δ ∈ S, ∃ k ∈ aux_sym_5566.G H ⊤ ⊤, g = k * aux_decl_38 δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, h_step_24746⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (h_step_24746 ℂ (subring_complex_lem c') g⁻¹).mp (aux_lem_5002 H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (subring_complex_lem c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have h_step_9388 : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set h_step_27949 : aux_sym_5046 N ℚ := δ.map (Int.cast : ℤ → ℚ) with h_step_35677
  have hC : h_step_27949.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [h_step_35677]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have aux_sym_706 : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have h_step_33330 : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ aux_sym_706 this.symm
  have h_step_12521 : IsUnit h_step_27949.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => h_step_33330 ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) h_step_27949
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • h_step_27949⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : aux_decl_38 ((c'.factorial : ℚ) • h_step_27949⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr h_step_33330
    have h2 : δ.map (Int.cast : ℤ → ℂ) * aux_decl_38 ((c'.factorial : ℚ) • h_step_27949⁻¹) = f • 1 := by
      have : aux_decl_38 ((c'.factorial : ℚ) • h_step_27949⁻¹) = f • (h_step_27949⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [aux_decl_38, hf]
      have hmul : (h_step_27949 * h_step_27949⁻¹).map (Rat.castHom ℂ) = h_step_27949.map (Rat.castHom ℂ) * (h_step_27949⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ h_step_12521, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc aux_decl_38 ((c'.factorial : ℚ) • h_step_27949⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * aux_decl_38 ((c'.factorial : ℚ) • h_step_27949⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, h_step_9388, one_mul]
end

section
variable {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def auxDef_13741 (g : aux_sym_5046 N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem aux_lem_9080 {g h : aux_sym_5046 N R} (hg : auxDef_13741 H μ g) (hh : auxDef_13741 H μ h) : auxDef_13741 H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem aux_lem_9762 {g h : aux_sym_5046 N R} (hg : auxDef_13741 H μ g) (hh : auxDef_13741 H μ h) : auxDef_13741 H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem aux_lem_9593 (a : R) {g : aux_sym_5046 N R} (hg : auxDef_13741 H μ g) : auxDef_13741 H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem aux_lem_24923 (d : Fin N → R) : auxDef_13741 H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem aux_lem_23823 : auxDef_13741 H μ (1 : aux_sym_5046 N R) := by
  rw [← diagonal_one]; exact aux_lem_24923 _

theorem aux_eq_lem_1637 (L : MatrixSumStruct N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem aux_lem_2160 (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : auxDef_13741 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [aux_eq_lem_1637, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.aux_sym_8744 i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def submonoidDef_11 : Submonoid (aux_sym_5046 N R) where
  carrier := {g | auxDef_13741 H μ g}
  one_mem' := aux_lem_23823
  mul_mem' := aux_lem_9080

theorem le_of_subring_lem_4 (Λ : aux_sym_5566.AuxStruct24 l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    aux_sym_5566.G H Λ A ≤ submonoidDef_11 H R μ := by
  unfold aux_sym_5566.G aux_sym_5566.T aux_sym_5566.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold aux_sym_7836.AuxNs4060.aux_sym_9569
    exact aux_lem_24923 _
  · rintro g ⟨i, -, h_step_31167, a, -, rfl⟩
    have h0 := aux_lem_2160 (R := R) i (hΛ _ h_step_31167)
    unfold aux_sym_5566.x
    exact aux_lem_9762 (aux_lem_9762 aux_lem_23823 (aux_lem_9593 _ h0)) (aux_lem_9593 _ (show auxDef_13741 H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact aux_lem_9080 h0 h0))

theorem le_of_subring_lem_5 {Λ Λ' : aux_sym_5566.AuxStruct24 l} (h : Λ ≤ Λ') (A : Subring R) : aux_sym_5566.G H Λ A ≤ aux_sym_5566.G H Λ' A := by
  unfold aux_sym_5566.G aux_sym_5566.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, aux_sym_5108⟩
  exact ⟨i, h1, h h2, aux_sym_5108⟩

theorem ne_zero_of_subring_lem (A : Subring R) (g : aux_sym_5046 N R) (hg : g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) A) :
    g ∈ aux_sym_5566.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨le_of_subring_lem_5 le_top A hg, le_of_subring_lem_4 (aux_sym_5566.aux_sym_1389 ⊤ μ) A ?_ hg⟩
  intro v aux_sym_6589
  have := (AddSubgroup.mem_inf.mp aux_sym_6589).2
  simpa using this
end

section
theorem mvpoly_aeval_eq_lem_56 {N : ℕ} {k : Type} [CommRing k] (g : aux_sym_5046 N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (aux_sym_6682 (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold aux_sym_6682
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem mvpoly_aeval_iff_lem_10 {N : ℕ} {k : Type} [Field k] [Infinite k] (g : aux_sym_5046 N k) (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← mvpoly_aeval_eq_lem_56, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [mvpoly_aeval_eq_lem_56, hm, h]

theorem of_subring_lem_12 {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : aux_sym_5566.AuxNs149 c' A) : aux_sym_5566.AuxNs149 c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem mvpoly_subring_eq_lem (hR : aux_sym_5566.auxDef_3761) (hI : aux_sym_5566.auxDef_10987) {N l : ℕ} (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], aux_sym_5566.AuxNs149 c (⊤ : Subring k) →
      ∀ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k), Lie.AuxNs120 H.L g ∧
        ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, aux_sym_514⟩ := hI N l H hs
  obtain ⟨𝒬, aux_sym_4563⟩ := aux_sym_514 ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ h_step_6258 g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (of_subring_lem_12 (le_max_left _ _) h_step_6258)
  refine ⟨(hG g hg).1, fun Q hQ => (mvpoly_aeval_iff_lem_10 g Q).mpr fun y => ?_⟩
  exact (aux_sym_4563 k (of_subring_lem_12 (le_max_right _ _) h_step_6258)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : aux_sym_7836.AuxNs4060 N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def auxDef_10213 (X : aux_sym_5046 N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem aux_lem_20104 : auxDef_10213 H μ (0 : aux_sym_5046 N R) := fun _ _ h => absurd rfl h

theorem aux_lem_9334 {X Y : aux_sym_5046 N R} (hX : auxDef_10213 H μ X) (hY : auxDef_10213 H μ Y) : auxDef_10213 H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem aux_lem_8449 (a : R) {X : aux_sym_5046 N R} (hX : auxDef_10213 H μ X) : auxDef_10213 H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem aux_lem_772 {X Y : aux_sym_5046 N R} (hX : auxDef_10213 H μ X) (hY : auxDef_10213 H μ Y) : auxDef_10213 H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem aux_lem_1234 {g X : aux_sym_5046 N R} (hg : auxDef_13741 H μ g) (hX : auxDef_10213 H μ X) : auxDef_10213 H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem aux_lem_12935 {g X : aux_sym_5046 N R} (hX : auxDef_10213 H μ X) (hg : auxDef_13741 H μ g) : auxDef_10213 H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem aux_lem_22916 (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : auxDef_10213 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [aux_eq_lem_1637, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.aux_sym_8744 i j k hc, add_dotProduct]; linarith

theorem of_subring_lem_14 (A : Subring R) (Λ : aux_sym_5566.AuxStruct24 l) (ν : Fin l → ℤ) (u : aux_sym_5046 N R) (hu : u ∈ aux_sym_5566.aux_sym_10408 H Λ A ν) :
    auxDef_10213 H ν (u - 1) := by
  unfold aux_sym_5566.aux_sym_10408 aux_sym_5566.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := aux_lem_22916 (R := R) (μ := ν) (H := H) i hpos
    unfold aux_sym_5566.x
    rw [show ∀ (X : aux_sym_5046 N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact aux_lem_9334 (aux_lem_8449 _ h0) (aux_lem_8449 _ (aux_lem_772 h0 h0))
  | one => simpa using (aux_lem_20104 : auxDef_10213 H ν (0 : aux_sym_5046 N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact aux_lem_9334 (aux_lem_9334 hx hy) (aux_lem_772 hx hy)

theorem eq_of_subring_lem_9 (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, aux_sym_5566.x H i a * aux_sym_5566.x H i b = aux_sym_5566.x H i (a + b))
    (A : Subring R) (Λ : aux_sym_5566.AuxStruct24 l) (ν : Fin l → ℤ) (u : aux_sym_5046 N R) (hu : u ∈ aux_sym_5566.aux_sym_10408 H Λ A ν) :
    ∃ v ∈ aux_sym_5566.aux_sym_10408 H Λ A ν, v * u = 1 := by
  unfold aux_sym_5566.aux_sym_10408 aux_sym_5566.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨aux_sym_5566.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [aux_sym_5566.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, aux_sym_3543, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem aux_sym_3543 hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem of_det_lem_13 (ν : Fin l → ℤ) (g : aux_sym_5046 N R) (hg : auxDef_13741 H ν g) (hu : IsUnit g.det) :
    IsUnit (aux_sym_5566.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem subring_mem_lem_6 (hR : aux_sym_5566.auxDef_3761) (hB : aux_sym_5566.auxDef_10264) (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : aux_sym_5046 N k),
      g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) → auxDef_13741 H μ g → g ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, aux_sym_514⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ h_step_6258 μ g hg hgr => ?_⟩
  have aux_sym_7427 := of_subring_lem_12 (le_max_left _ _) h_step_6258
  have h_step_52206 := of_subring_lem_12 (le_max_right _ _) h_step_6258
  obtain ⟨-, aux_sym_4939, hx1⟩ := hc1 ⊤ k ⊤ aux_sym_7427
  obtain ⟨-, h_step_7652, -⟩ := hc1 (aux_sym_5566.aux_sym_1389 ⊤ μ) k ⊤ aux_sym_7427
  obtain ⟨h_step_42889, -, g', -, hgg'⟩ := aux_sym_4939 g hg
  have aux_sym_6395 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_step_31969⟩ := (aux_sym_514 ⊤ k h_step_52206 μ g h_step_42889).2 inferInstance hg (of_det_lem_13 μ g hgr aux_sym_6395)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, aux_sym_5566.x H i a * aux_sym_5566.x H i b = aux_sym_5566.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, aux_sym_6589, h_step_23203⟩ := eq_of_subring_lem_9 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_step_23203
  obtain ⟨-, -, m', hm', hmm'⟩ := h_step_7652 m hm
  have h_step_38891 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_step_8234 : auxDef_13741 H μ m' := (ne_zero_of_subring_lem ⊤ m' hm').2
  have h_step_32599 : auxDef_10213 H (-μ) (u - 1) := of_subring_lem_14 ⊤ ⊤ (-μ) u hu
  have h_step_22719 : auxDef_10213 H μ (v - 1) := of_subring_lem_14 ⊤ ⊤ μ v aux_sym_6589
  have h_step_53755 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_step_31969]; simp only [mul_assoc]
  have h_step_31703 : auxDef_10213 H μ (g * (v - 1) * m') := aux_lem_12935 (aux_lem_1234 hgr h_step_22719) h_step_8234
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_step_53755]; noncomm_ring
  have hg' : auxDef_13741 H μ (g * m') := aux_lem_9080 hgr h_step_8234
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_step_32599 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_step_31703 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_step_38891, mul_one]
  rw [this]; exact hm
end

def subringDef_19 : Prop := ∀ N l (H : aux_sym_7836.AuxNs4060 N l), aux_sym_5566.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ ψ : aux_sym_5046 N k, Lie.AuxNs120 H.L ψ → (∀ y, aux_sym_5566.AuxStruct67 H y → ψ *ᵥ y = y) → ψ ∈ aux_sym_5566.G H ⊤ ⊤

section
variable {N l : ℕ} {H : aux_sym_7836.AuxNs4060 N l}

theorem aux_lem_4062 {R : Type} [CommRing R] {g h : aux_sym_5046 N R} (hg : Lie.AuxNs120 H.L g) (hh : Lie.AuxNs120 H.L h) :
    Lie.AuxNs120 H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem aux_eq_zero_lem_1981 (hs : aux_sym_5566.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem aux_lem_13698 (hs : aux_sym_5566.Std H) {R : Type} [CommRing R] (φ : aux_sym_5046 N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : aux_sym_3583 N R) (hy : aux_sym_5566.AuxStruct67 H y) : aux_sym_5566.AuxStruct67 H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h_step_52459 : y j = 0
  · rw [h_step_52459, mul_zero]
  · have h_step_10780 : H.wt j = 0 := by by_contra h; exact h_step_52459 (hy j h)
    by_cases h_step_39836 : φ i j = 0
    · rw [h_step_39836, zero_mul]
    · exact absurd (aux_eq_zero_lem_1981 hs i     (by rw [hφ i j h_step_39836, h_step_10780, zero_dotProduct])) hi

theorem eq_of_subring_lem_4 {R : Type} [CommRing R] (A : Subring R) (t : aux_sym_5046 N R) (ht : t ∈ aux_sym_5566.T H A) (y : aux_sym_3583 N R)
    (hy : aux_sym_5566.AuxStruct67 H y) : t *ᵥ y = y := by
  unfold aux_sym_5566.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold aux_sym_7836.AuxNs4060.aux_sym_9569
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem mvpoly_subring_iff_lem (hR : aux_sym_5566.auxDef_3761) (hA : aux_sym_5566.auxDef_11238) (hI : aux_sym_5566.auxDef_10987) (h_step_46061 : aux_sym_5566.subringFinsetCardDef) (hF : subringDef_19)
    (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], aux_sym_5566.AuxNs149 c (⊤ : Subring k) → ∀ g : aux_sym_5046 N k,
        (g ∈ aux_sym_5566.G H ⊤ ⊤ ↔ Lie.AuxNs120 H.L g ∧ ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, aux_sym_514⟩ := hA N l H hs
  obtain ⟨aux_sym_10146, -, hc3⟩ := hI N l H hs
  obtain ⟨aux_sym_10046, -, h_step_8279⟩ := h_step_46061 N l H hs
  obtain ⟨aux_sym_4544, h_step_21260⟩ := hF N l H hs
  obtain ⟨𝒟, h_step_11014, h_step_24746⟩ := aux_sym_514 ⊤
  obtain ⟨𝒬, aux_sym_4563⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max aux_sym_10146 aux_sym_10046)) aux_sym_4544, 𝒬, fun k _ _ h_step_6258 g => ?_⟩
  have aux_sym_7427 : aux_sym_5566.AuxNs149 c1 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_52206 : aux_sym_5566.AuxNs149 c2 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_48555 : aux_sym_5566.AuxNs149 aux_sym_10146 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have h_step_27938 : aux_sym_5566.AuxNs149 aux_sym_10046 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  have aux_sym_9483 : aux_sym_5566.AuxNs149 aux_sym_4544 (⊤ : Subring k) := of_subring_lem_12 (by omega) h_step_6258
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ aux_sym_7427
  obtain ⟨h_step_21179, h_step_17581⟩ := aux_sym_4563 k h_step_48555
  have h_step_10104 : ∀ h ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_step_21179 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (mvpoly_aeval_iff_lem_10 g Q).mpr (h_step_10104 g hg Q hQ)⟩
  rintro ⟨h_step_42889, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (mvpoly_aeval_iff_lem_10 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, aux_sym_2730, h_step_3248, e⟩, -⟩ := (h_step_24746 k h_step_52206 g).mp h_step_42889
  rw [hKG] at h_step_3248
  obtain ⟨-, -, h_step_25357, hkk', h_step_34427⟩ := hG aux_sym_2730 h_step_3248
  have h_step_9388 : h_step_25357 * aux_sym_2730 = 1 := mul_eq_one_comm.mp h_step_34427
  set φ := g * h_step_25357 with hφ
  have hφg : φ * aux_sym_2730 = g := by rw [hφ, mul_assoc, h_step_9388, mul_one]
  have h_step_48399 : Lie.AuxNs120 H.L φ := aux_lem_4062 h_step_42889 (hG h_step_25357 hkk').1
  have h_step_55423 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_step_30683 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_step_30683, h_step_10104 h_step_25357 hkk' Q h_step_30683]
  obtain ⟨b, -, hb⟩ := h_step_52206
  have h_step_44662 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_step_34427, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_step_39335 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_step_44662] at hij
    refine h_step_11014 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_step_4116, h_step_34408⟩ := (h_step_8279 ⊤ k h_step_27938).2.2
  have aux_sym_2202 : ∀ y, aux_sym_5566.AuxStruct67 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_step_35341, hw⟩ := h_step_17581 y (φ *ᵥ y) hy (aux_lem_13698 hs φ h_step_39335 y hy) fun P hP => (h_step_55423 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_step_34408 w h_step_35341
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, eq_of_subring_lem_4 ⊤ t ht y hy]⟩
  set P : aux_sym_5046 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, aux_sym_5566.AuxStruct67 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_step_33559 : ∀ y, aux_sym_5566.AuxStruct67 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_step_49072⟩ : ∃ w ∈ 𝒩, ∀ y, aux_sym_5566.AuxStruct67 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_step_48803⟩ := aux_sym_8036 w.1 w.2
      apply h_step_48803
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_step_33559 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := aux_sym_2202 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_step_28197 : w₀ ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) := (h_step_4116 hw₀).1
  obtain ⟨h_step_6891, -, w₀', h_step_32066, h_step_10640⟩ := hG w₀ h_step_28197
  have h_step_20679 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_step_10640
  have hψ : w₀' * φ ∈ aux_sym_5566.G H ⊤ (⊤ : Subring k) := by
    refine h_step_21260 k aux_sym_9483 (w₀' * φ) (aux_lem_4062 (hG w₀' h_step_32066).1 h_step_48399) fun y hy => ?_
    rw [← mulVec_mulVec, h_step_49072 y hy, mulVec_mulVec, h_step_20679, one_mulVec]
  have : g = w₀ * (w₀' * φ) * aux_sym_2730 := by rw [← mul_assoc, h_step_10640, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_step_28197 hψ) h_step_3248
end

section
variable {N l : ℕ}

theorem mvpoly_aeval_eq_of_poly_lem_5 (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem complex_eq_zero_lem_16 (hR : aux_sym_5566.auxDef_3761) (hA : aux_sym_5566.auxDef_11238) (hI : aux_sym_5566.auxDef_10987) (h_step_46061 : aux_sym_5566.subringFinsetCardDef) (hF : subringDef_19)
    (H : aux_sym_7836.AuxNs4060 N l) (hs : aux_sym_5566.Std H) : ∀ Z : aux_sym_3583 N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.aux_sym_1440 H.L Z ∈ aux_sym_5566.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := mvpoly_subring_iff_lem hR hA hI h_step_46061 hF H hs
  obtain ⟨S, hS⟩ := complex_finset_eq_lem_15 hR hA H hs
  intro Z aux_sym_5944
  have hiff := hsep ℂ (subring_complex_lem c)
  refine (hiff _).mpr ⟨of_complex_lem_541 H.L Z aux_sym_5944, fun Q hQ => (mvpoly_aeval_iff_lem_10 _ Q).mpr fun y => ?_⟩
  have h_step_10104 : ∀ h ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (mvpoly_aeval_iff_lem_10 h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with aux_sym_6589
  set F := MvPolynomial.aeval v Q with h_step_29193
  have aux_sym_398 : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.aux_sym_1440 H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [h_step_29193, mvpoly_aeval_eq_of_poly_lem_5]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [aux_sym_6589, Lie.aux_sym_1440, aux_eq_lem_14240, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have aux_sym_1515 : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (aux_decl_38 δ *ᵥ y) Q := by
    intro t
    have h_step_42889 : Lie.AuxNs120 H.L (Lie.aux_sym_1440 H.L (t • Z)) :=
      of_complex_lem_541 H.L (t • Z) (by rw [aux_eq_lem_14240, smul_pow, aux_sym_5944, smul_zero])
    obtain ⟨δ, hδ, aux_sym_2730, h_step_3248, e⟩ := hS _ h_step_42889
    rw [aux_sym_398, e, ← mulVec_mulVec, h_step_10104 aux_sym_2730 h_step_3248]
    exact Finset.mem_image_of_mem _ hδ
  have aux_sym_8200 : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (aux_decl_38 δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (aux_sym_1515 t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp aux_sym_8200
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := aux_sym_398 1
  have h0 := aux_sym_398 0
  rw [one_smul] at h1
  have e0 : Lie.aux_sym_1440 H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.aux_sym_1440, aux_eq_zero_lem_2091]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem aux_lem_32007 (hR : aux_sym_5566.auxDef_3761) (hB : aux_sym_5566.auxDef_10264) (h_step_46061 : aux_sym_5566.subringFinsetCardDef) (hA : aux_sym_5566.auxDef_11238) (hI : aux_sym_5566.auxDef_10987) (hF : subringDef_19) :
    auxDef_13993 := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := mvpoly_subring_iff_lem hR hA hI h_step_46061 hF H hs
  obtain ⟨c', h_step_2902⟩ := subring_mem_lem_6 hR hB H hs
  obtain ⟨S, hS⟩ := complex_finset_eq_lem_15 hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ h_step_6258 g => ⟨hsep k (of_subring_lem_12 (le_max_left _ _) h_step_6258) g, fun μ =>
    ⟨fun h => ne_zero_of_subring_lem ⊤ g h, fun h => h_step_2902 k (of_subring_lem_12 (le_max_right _ _) h_step_6258) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, complex_eq_zero_lem_16 hR hA hI h_step_46061 hF H hs⟩
end

end aux_sym_6671.aux_sym_7961
