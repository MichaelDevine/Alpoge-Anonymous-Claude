module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Metric.DistNnrealFinset23
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Metric.DistLogNnrealLe25
public import Proofs.ZMod.ZmodNnrealLe3
public import Proofs.Measure.MeasureZmodPrime178

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.AuxNs3805.dist_le_lem_210 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep X Z) (hH : H Z ≤ sc.G)
    (aux_sym_6518 : Δ → ℤ) (hκ : ∀ c, |(aux_sym_6518 c : ℝ)| ≤ sc.τ * q / 4) :
    dist (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ 50 * sc.e := by
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_6518 ∘ Z)) :=
    (Indep.aux_sym_4519 hX hXZ fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, h_step_50981, h_step_26938, hE, h_step_42058⟩ := zmod_le_lem_22 hX hXZ aux_sym_6518 hκ ((P : ℕ) ^ sc.n)
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J.hat]
    have h_step_29080 : AuxNs2068 sc.τ E (aux_sym_1850 X) := ⟨h_step_50981, by linarith⟩
    have h_step_4168 : AuxNs2068 sc.τ (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) := by
      refine ⟨(Indep.aux_sym_4519 h_step_50981 h_step_26938 fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_step_4168
    have d₂ := h₂ _ h_step_29080
    have hcone : w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        aux_sym_9505 (w.A.res P) Z = w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) Z := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun c => ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_50981 h_step_26938
      simpa only [one_smul] using this
    rw [aux_eq_lem_6944 P aux_sym_5944]
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_50292
  linarith

theorem AuxNs1686.AuxNs3805.dist_le_lem_268 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    (J' : w.AuxNs3805 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : aux_sym_1797 → ZMod q} {Y' : aux_sym_1797 → ZMod q'}
    (hXY : AuxNs2909 (aux_sym_352 X Y')) (hq : (q' : ℝ) ≤ sc.τ * q / 4) :
    dist (J.Y (aux_sym_76 X (aux_sym_1850 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_1850 Y')) :=
    (Indep.aux_sym_4519 hX h_step_103 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₃ : sc.ω.AuxNs6603 sc.e _ := J'.names Y' hY
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    obtain ⟨E, h_step_34624, h_step_266, hE, h_step_38122, hsum⟩ := zmod_le_lem_9 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_step_50981, h_step_30030, h_step_53596⟩ := aux_sym_3104.1 h_step_266
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast; linarith only [h_step_43576, J.hat]
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]; push_cast; linarith only [h_step_43576, J'.hat]
    have h_step_55426 : (q' : ℝ) / q ≤ sc.τ / 4 := by rw [div_le_iff₀ aux_sym_2439]; linarith
    have d₁ := h₁ (fun ω => E ω + h_step_34624 ω)
      ⟨(Indep.aux_sym_4519 h_step_30030 h_step_53596.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have d₃ := h₃ h_step_34624 ⟨h_step_30030, by linarith⟩
    have hcone : w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624 =
        w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624 := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.zmod_lem_72 (w.sys P h7) J.aux_sym_3831 J'.aux_sym_3831 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_266
      simpa using this
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
          (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_1850 Y'))) ⊞₂ w.A.auxDef_6224 P (J'.Y Y'))
            (w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624) +
          dist (w.aux_decl_194 P sc.n a (fun ω => E ω + h_step_34624 ω) ⊞₂ w.aux_decl_194 P sc.n a' h_step_34624)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_lem_19 _ _ _ _) ?_
          rw [dist_comm (w.aux_decl_194 P sc.n a E), dist_comm (w.aux_decl_194 P sc.n a' h_step_34624)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have h_step_23409 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_step_50292
  linarith

theorem AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (aux_sym_6518 : Δ → ℤ) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(aux_sym_6518 c : ℝ)| ≤ τ₀ * q) :
    dist (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤
      50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : AuxNs2909 (aux_sym_76 X (aux_sym_6518 ∘ Z)) :=
    (Indep.aux_sym_4519 hX hXZ fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.fld_2523]
  have h_step_705 : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := AuxNs1686.AuxNs3805.aux_sym_9458 w J hX'
    have hn₂ := AuxNs1686.AuxNs3805.aux_sym_9458 w J hX
    have hd : dist (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change aux_sym_2804 _ + aux_sym_2804 _ ≤ _
      linarith
    have aux_sym_3785 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_step_24100 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) aux_sym_3785
    have hs : √(sc.T / 4) ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_step_24100, hε, hT])
    have h_step_6837 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_step_53037 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z))
        (w.A.auxDef_6224 P (J.Y X) ⊞₂ w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 Z)) ≤
          2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, h_step_50981, h_step_26938, hE, h_step_42058⟩ := zmod_le_lem_22 hX hXZ aux_sym_6518 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_step_311⟩ := aux_lem_4050 (m := ((P : ℕ) ^ sc.n)) hX'
    have aux_sym_1714 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      linarith only [h_step_43576, J.hat]
    have h_step_40079 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_step_40079] at h_step_42058
    have h_step_44198 : AuxNs2909 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.aux_sym_4519 h_step_50981 h_step_26938 fun c => Equiv.addRight ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_step_311.1, by linarith [h_step_311.2]⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have hcone : w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        aux_sym_9505 (w.A.res P) Z = w.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) Z := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun c => ((aux_sym_6518 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_50981 h_step_26938
      simpa only [one_smul] using this
    have hp : aux_sym_297 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := AuxNs325.aux_sym_9130 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω)
      have : aux_sym_297 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          aux_sym_297 (fun ω => E'' ω ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω) +
            aux_sym_297 (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (aux_sym_76 X (aux_sym_6518 ∘ Z))) ω) :=
        AuxNs325.aux_le_lem_2945 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_311.2]
    have h_step_27957 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_43370
      have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_fld_46, mul_le_mul_of_nonneg_left h_step_660 aux_sym_1930]
    have h_step_7412 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_le_lem_33 (AuxNs325.aux_sym_9630 h_step_311.1.1 h_step_44198.1 (fun a b => a - b)) 0
    have hp0 := AuxNs325.aux_sym_9130 (fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_step_24100 : Real.binEntropy (aux_sym_297 fun ω => E'' ω - (E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_step_27957 h_step_7412 (by linarith)
    have aux_sym_3024 : dist (w.aux_decl_194 P sc.n a E'') (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7]
      rw [(w.core P).aux_lem_6748.dist_eq]
      refine le_trans (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) J.aux_sym_3831 (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_311.1 h_step_44198) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [aux_eq_lem_6944 P aux_sym_5944]
    calc dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.A.auxDef_6224 P (J.Y (aux_sym_76 X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_decl_194 P sc.n a (fun ω => E ω + ((aux_sym_6518 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.A.auxDef_6224 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) (le_trans (dist_lem_19 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add aux_sym_3024 le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have hF0 : (aux_sym_9505 w.A.toAuxStruct53 Z).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_le_lem_228 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_50292
  linarith

end aux_sym_9833
