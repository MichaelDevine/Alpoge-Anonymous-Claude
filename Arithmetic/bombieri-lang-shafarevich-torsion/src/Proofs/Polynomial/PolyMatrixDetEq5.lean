module

public import Proofs.Polynomial.PolyMatrixDetLe4

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)

private theorem aux_eq_lem_15231 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (aux_sym_3244 A) = aux_sym_3244 (M := N) fun j => φ.app Unit (A j) := by
  rw [aux_sym_3244, aux_sym_3244, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.eq_of_finset_lem_359 _ _).trans (congrArg _ (funext fun _ => φ.matrix_fld_24 _ _))

private theorem i_sup_eq_lem_71 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.eq_of_finset_lem_314 _ _

theorem aux_eq_lem_7584 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c' : AuxNs66 N)
    (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') :
    (𝔟.hom φ).auxDef_6872 g c' = φ.app Unit (𝔟.auxDef_6872 g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have aux_sym_10834 : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : AuxNs2652 c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.aux_eq_lem_15408], by rw [step, c.int.2.2, φ.aux_sym_7875]⟩
  rw [← eq_of_det_lem_43 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.aux_sym_2786, int⟩) rfl rfl, AuxNs4727.auxDef_6872, AuxNs4727.auxDef_6872, i_sup_eq_lem_71]
  simp only [AuxNs4727.aux_decl_164, step, aux_sym_10834, φ.aux_eq_lem_2067, φ.aux_sym_1511, φ.aux_sym_2216, aux_eq_lem_15231, 𝔟.eq_of_matrix_lem_504 φ hφ]
end Hom

private theorem nnreal_le_lem_57 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : aux_sym_212 ((q : ℝ≥0) • z) k ≤ aux_sym_212 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [aux_sym_212, aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine aux_lem_13597 z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem aux_eq_lem_538 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : aux_sym_47 M.W (aux_sym_357 K q r e) x j = x k := by
  rw [aux_sym_9294, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), aux_sym_357, ite_eq_left h, one_smul]
  rw [aux_sym_357, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem mem_of_det_lem_3 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (AuxStruct302.pull q (𝔟.aux_sym_3864 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.aux_sym_3864 g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.aux_eq_lem_2829 hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.aux_sym_3864 g _).aux_sym_254 (aux_sym_357 K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [aux_sym_6670 le]
  exact funext fun i => aux_eq_lem_538 x _ _ (hf i)

theorem aux_lem_19983 (𝔟 : AuxNs4727 M) (c : AuxNs66 M) (Λ : AuxNs1460 K) (s : OnePoint K) :
    (𝔟.pull Λ).auxDef_6872 (aux_sym_439 s) (c.smul Λ.q) = 𝔟.auxDef_6872 (aux_sym_439 (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (aux_sym_439 s).det ≠ 0 := fun s => by rw [det_eq_lem_43]; exact one_ne_zero
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (by rw [aux_eq_lem_5322 (hg _), aux_eq_lem_5322 (hg _), (𝔟.aux_lem_3952 Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [i_sup_eq_of_matrix_lem_2, i_sup_eq_of_matrix_lem_2]
  refine iSup_le fun j' => aux_le_lem_9455 fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have h_step_35353 : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, h_step_35353⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := aux_iff_lem_1234.1 hw.1
    rw [𝔟.aux_eq_lem_2784] at hx
    refine aux_lem_11169 (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.aux_decl_164 (aux_sym_439 (Λ.up 1 s)) c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j))) ⟨j, h_step_35353⟩) (aux_iff_lem_830.2 ⟨aux_iff_lem_1234.2
        ⟨_, mem_of_det_lem_3 (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine aux_lem_11169 (nnreal_le_lem_57 c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine aux_lem_11169 (nnreal_le_lem_57 c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine aux_lem_11169 (nnreal_le_lem_57 c.aux_sym_3811 Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [aux_eq_zero_lem_322 (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (aux_lem_11169 (nnreal_le_lem_57 c.int Λ.q_pos (by linarith)) (aux_lem_11169 (aux_le_lem_5037 _ _ _ j') hw.1))
      (aux_lem_11169 (nnreal_le_lem_57 c.aux_sym_3811 Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end aux_sym_10033.AuxNs1315
end aux_sym_4249
