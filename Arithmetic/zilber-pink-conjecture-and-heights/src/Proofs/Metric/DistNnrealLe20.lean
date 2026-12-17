module

public import Proofs.Metric.DistNnrealLe17
public import Proofs.Metric.DistNnreal7
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {A : aux_sym_279}

theorem le_of_nnreal_lem_54 (hI : distDef_18 A) (ℓ : Nat.Primes) {Γ Δ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E)
    {Z : aux_sym_1797 → Δ} (hi : Indep E Z) {q y : A.M.F} (hq : aux_sym_34 Z q) (aux_sym_2439 : q.aux_sym_181 = 0) (hy : aux_sym_34 Z y)
    (hy0 : y.aux_sym_181 = 0) (t : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (q ⊞₂ t • aux_sym_9505 A.toAuxStruct53 E)) ≤ (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 q) := by
  classical
  obtain ⟨B, h_step_31046, h_step_10233⟩ := AuxNs2909.aux_lem_17258 hE hi
  have hFE : aux_sym_9505 A.toAuxStruct53 E = B.top A.toAuxStruct53 := by
    unfold aux_sym_9505 aux_sym_788.top
    rw [h_step_31046]
  rw [hFE]
  set 𝒦 : Set A.M.F := {x | x.aux_sym_181 = 0 ∧ B.aux_sym_7508 x} with h_step_25303
  have h_step_11735 : AuxNs5943 𝒦 := by
    refine ⟨⟨aux_sym_6440.aux_sym_8397, (aux_sym_6925 (X := A.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨by rw [aux_sym_6440.aux_sym_1080, hx.1, mul_zero], (aux_sym_6925 (X := A.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨by rw [aux_sym_6440.aux_eq_lem_2289, hx.1, hx'.1, add_zero], (aux_sym_6925 (X := A.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_step_9823 : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x := fun x hx => ⟨aux_lem_17726 hx.1, hx.2⟩
  have h_step_473 : (B.top A.toAuxStruct53).aux_sym_181 = 0 := (B.aux_sym_3123 (W := A.toAuxStruct53)).1.aux_sym_181
  have h_step_17697 : (B.aux_sym_191 A.toAuxStruct53).aux_sym_181 = 0 := (B.aux_sym_3123 (W := A.toAuxStruct53)).2.aux_sym_181
  have h_step_38652 : t • B.top A.toAuxStruct53 ∈ 𝒦 := h_step_11735.smul t _ ⟨h_step_473, (aux_sym_788.aux_lem_7423 (W := A.toAuxStruct53) B).1⟩
  have h_step_48873 : t • B.aux_sym_191 A.toAuxStruct53 ∈ 𝒦 := h_step_11735.smul t _ ⟨h_step_17697, (aux_sym_788.aux_lem_7423 (W := A.toAuxStruct53) B).2⟩
  have h_step_17033 : B.aux_sym_10349 A.toAuxStruct53 q := aux_sym_34.aux_sym_90 hq h_step_10233
  have h_step_5338 : B.aux_sym_10349 A.toAuxStruct53 y := aux_sym_34.aux_sym_90 hy h_step_10233
  have h_step_50867 : B.aux_sym_10349 A.toAuxStruct53 (0 : A.M.F) := aux_sym_34.aux_sym_90 ((aux_lem_5172 Z).1.zero) h_step_10233
  have aux_sym_8200 := dist_eq_lem_41 h_step_11735 h_step_9823 h_step_38652 h_step_48873 h_step_17033 h_step_50867
  have h_step_38865 := dist_eq_lem_41 h_step_11735 h_step_9823 h_step_38652 h_step_38652 h_step_17033 h_step_50867
  have hnt : B.aux_sym_191 A.toAuxStruct53 ⊞₂ B.top A.toAuxStruct53 = 0 := AuxNs2796.aux_eq_zero_lem_9 (W := A.toAuxStruct53) B
  have hsq : aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) ^ 2 + aux_sym_2804 (B.top A.toAuxStruct53) ^ 2 + 2 * aux_sym_6129 (B.aux_sym_191 A.toAuxStruct53) (B.top A.toAuxStruct53) = 0 := by
    rw [← aux_eq_lem_15214, hnt, aux_eq_zero_lem_2150]; ring
  have h_step_25989 : |aux_sym_6129 (B.aux_sym_191 A.toAuxStruct53) (B.top A.toAuxStruct53)| ≤ aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) * aux_sym_2804 (B.top A.toAuxStruct53) := aux_le_lem_2748 _ _
  have hnn : aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) = aux_sym_2804 (B.top A.toAuxStruct53) := by
    have aux_sym_1561 : -(aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) * aux_sym_2804 (B.top A.toAuxStruct53)) ≤
        aux_sym_6129 (B.aux_sym_191 A.toAuxStruct53) (B.top A.toAuxStruct53) := by
      linarith [neg_abs_le (aux_sym_6129 (B.aux_sym_191 A.toAuxStruct53) (B.top A.toAuxStruct53))]
    have aux_sym_4200 : (aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) - aux_sym_2804 (B.top A.toAuxStruct53)) ^ 2 =
        aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) ^ 2 + aux_sym_2804 (B.top A.toAuxStruct53) ^ 2 -
          2 * (aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) * aux_sym_2804 (B.top A.toAuxStruct53)) := by ring
    have h1 : (aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) - aux_sym_2804 (B.top A.toAuxStruct53)) ^ 2 ≤ 0 := by
      rw [aux_sym_4200]; linarith [hsq, aux_sym_1561]
    have h2 : aux_sym_2804 (B.aux_sym_191 A.toAuxStruct53) - aux_sym_2804 (B.top A.toAuxStruct53) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_step_18036 : aux_sym_6129 (B.top A.toAuxStruct53) (B.aux_sym_191 A.toAuxStruct53) = -aux_sym_2804 (B.top A.toAuxStruct53) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [aux_sym_876]; linarith
  have hsum : t • B.aux_sym_191 A.toAuxStruct53 ⊞₂ t • B.top A.toAuxStruct53 = 0 := by rw [← aux_sym_7451, hnt, aux_sym_10020.eq_zero_of_nnreal_lem]
  have hx0 : (q ⊞₂ t • B.top A.toAuxStruct53).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_2439, aux_sym_6440.aux_sym_1080, h_step_473]; ring
  have hu0 : (t • B.aux_sym_191 A.toAuxStruct53).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_17697, mul_zero]
  have h_step_19278 : (t • B.top A.toAuxStruct53).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_473, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((A.pl ℓ).aux_sym_344 (c • t • B.aux_sym_191 A.toAuxStruct53)) ((A.pl ℓ).aux_sym_344 (c • t • B.top A.toAuxStruct53)) =
      c * dist (t • B.aux_sym_191 A.toAuxStruct53) (t • B.top A.toAuxStruct53) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.aux_sym_191 A.toAuxStruct53) (t • B.top A.toAuxStruct53) =
        dist ((c * t) • B.aux_sym_191 A.toAuxStruct53) ((c * t) • B.top A.toAuxStruct53) := by
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, aux_sym_10020.zero_smul', aux_sym_10020.zero_smul', dist_self, dist_self]
    · have h_step_39571 : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (aux_sym_1917.F (Setoid.ker E)).AuxNs392 := aux_lem_15041 hE.1
      have hxn : ((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1).AuxNs392 := (of_finset_lem_193 B.I).move B.g.2
      have h_step_22890 : B.top A.toAuxStruct53 = A.F (aux_sym_1917.F (Setoid.ker E)) := by
        unfold aux_sym_788.top; rw [h_step_31046]
      have h_step_29528 : B.aux_sym_191 A.toAuxStruct53 = A.F ((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1) := by
        unfold aux_sym_788.aux_sym_191 finsetDef_215
        rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_11722 _ _ (of_finset_lem_193 B.I)]
      obtain ⟨AuxStruct101, hIn⟩ := hxn
      obtain ⟨aux_sym_8743, h_step_55217⟩ := hxt
      have hpn : (((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1).aux_sym_226 ((c * t : ℝ≥0) : ℝ)).AuxNs392 := ⟨AuxStruct101, hIn.aux_sym_226 h_step_39571⟩
      have aux_sym_2202 : ((aux_sym_1917.F (Setoid.ker E)).aux_sym_226 ((c * t : ℝ≥0) : ℝ)).AuxNs392 := ⟨aux_sym_8743, h_step_55217.aux_sym_226 h_step_39571⟩
      have hsn : (c * t) • B.aux_sym_191 A.toAuxStruct53 = A.F (((aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1).aux_sym_226 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_29528, A.toAuxStruct53.scale (c * t) _ ha ⟨AuxStruct101, hIn⟩]
      have hst : (c * t) • B.top A.toAuxStruct53 = A.F ((aux_sym_1917.F (Setoid.ker E)).aux_sym_226 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_22890, A.toAuxStruct53.scale (c * t) _ ha ⟨aux_sym_8743, h_step_55217⟩]
      have hm1 : ((c * t) • B.aux_sym_191 A.toAuxStruct53).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_17697, mul_zero]
      have aux_sym_3668 : ((c * t) • B.top A.toAuxStruct53).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_473, mul_zero]
      have key := hI ℓ _ _ hpn aux_sym_2202
      rw [← hsn, ← hst, aux_eq_lem_12444 hm1, aux_eq_lem_12444 aux_sym_3668] at key
      exact key
  have hip : aux_sym_6129 (q ⊞₂ t • B.top A.toAuxStruct53) (t • B.aux_sym_191 A.toAuxStruct53) + aux_sym_6129 (q ⊞₂ t • B.top A.toAuxStruct53) (t • B.top A.toAuxStruct53) = 0 := by
    have e1 : aux_sym_6129 (q ⊞₂ t • B.top A.toAuxStruct53) (t • B.aux_sym_191 A.toAuxStruct53) = aux_sym_6129 (t • B.top A.toAuxStruct53) (t • B.aux_sym_191 A.toAuxStruct53) + aux_sym_6129 q 0 := by
      rw [aux_sym_7494 q, ← aux_sym_8200.2.1, aux_sym_4274]
    have e2 : aux_sym_6129 (q ⊞₂ t • B.top A.toAuxStruct53) (t • B.top A.toAuxStruct53) = aux_sym_6129 (t • B.top A.toAuxStruct53) (t • B.top A.toAuxStruct53) + aux_sym_6129 q 0 := by
      rw [aux_sym_7494 q, ← h_step_38865.2.1, aux_sym_4274]
    have e0 : aux_sym_6129 q (0 : A.M.F) = 0 := by
      have := aux_sym_3973 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, aux_sym_10020.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, aux_sym_3973, aux_sym_3973, h_step_18036, aux_sym_2604]; ring
  have h_step_241 : aux_sym_6129 y (t • B.aux_sym_191 A.toAuxStruct53) = 0 := by
    rw [aux_sym_876]; exact aux_sym_9868 (aux_lem_17726 hu0) (h_step_11735.smul t _ ⟨h_step_17697, (aux_sym_788.aux_lem_7423 (W := A.toAuxStruct53) B).2⟩).2 h_step_5338
  have h_step_14939 : (q ⊞₂ t • B.top A.toAuxStruct53) ⊞₂ t • B.aux_sym_191 A.toAuxStruct53 = q := by
    have := aux_sym_8200.2.2
    rw [aux_sym_4274, aux_sym_4274] at this
    rw [aux_sym_7494 q, this, aux_sym_7494 (t • B.top A.toAuxStruct53), hsum, aux_sym_3680]
  have key := aux_lem_12011 (A.pl ℓ) hx0 hu0 h_step_19278 hy0 hsum hiso hip
  rw [h_step_241, add_zero, h_step_14939] at key
  exact key

end aux_sym_9833
