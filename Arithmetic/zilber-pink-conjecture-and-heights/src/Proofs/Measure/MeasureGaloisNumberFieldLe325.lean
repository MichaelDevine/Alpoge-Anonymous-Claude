module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Galois.GaloisNumberFieldDistLe40
public import Proofs.Galois.GaloisNumberFieldAlgHomLe60
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Measure.MeasureZmodPrime178

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L}

private theorem le_of_card_lem_29 {G : ℝ} (aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.aux_sym_9065 * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans aux_sym_1538 w.card_le_lem_138)) (by linarith)

private theorem le_of_card_lem_22 {G : ℝ} (aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.aux_sym_9065 * (√G + 1) ≤ 3000 * w.aux_sym_9065 * G := by
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (by norm_num) (le_trans aux_sym_1538 w.card_le_lem_138)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb h_step_35407
  linarith

private theorem le_of_card_lem_7 {G : ℝ} (aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.aux_sym_9065 * G := by
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := le_trans aux_sym_1538 w.card_le_lem_138
  nlinarith

theorem AuxNs1686.AuxNs3805.dist_le_lem_210 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    (hc : w.aux_sym_9065 ≤ sc.T) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (aux_sym_6518 : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * finsetDef_86 (w.aux_decl_33 β) (aux_sym_6518 c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.W Z) (J.Y X ⊞₂ aux_sym_9505 w.W Z) ≤ 50 * sc.e := by
  have hω : w.AuxStruct101 sc.ω := J.aux_sym_1790
  have hX' : AuxNs2909 (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) :=
    (Indep.aux_sym_4519 hX hXZ fun c => Equiv.addRight (zmodDef_268 (w.aux_decl_33 β) q (aux_sym_6518 c))).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z))
        (w.aux_sym_27 P (J.Y X) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.aux_sym_5458 := hω hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, h_step_50981, h_step_26938, hE, h_step_42058⟩ := zmod_le_lem_22 w hX hXZ aux_sym_6518 hκ hSp sc.n
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]
      push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      have h_step_53363 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_step_43576) aux_sym_1538
      linarith only [h_step_43576, J.hat, h_step_53363]
    have h_step_29080 : w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) := ⟨h_step_50981, by linarith⟩
    have h_step_4168 : w.AuxNs4512 P sc.n sc.τ (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o)))
        (fun o => aux_sym_1850 (w.aux_decl_33 β) (w.auxDef_6287 β X (aux_sym_6518 ∘ Z) o)) := by
      refine ⟨(Indep.aux_sym_4519 h_step_50981 h_step_26938 fun c => Equiv.addRight (w.aux_sym_3555 P sc.n (aux_sym_6518 c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_step_4168
    have d₂ := h₂ _ h_step_29080
    have hcone : w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂
        aux_sym_9505 (w.A.res P) Z = w.aux_sym_345.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) Z := by
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      simp only [AuxNs1686.aux_sym_345]
      rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944]
      erw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun c => w.aux_sym_3555 P sc.n (aux_sym_6518 c)) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_50981 h_step_26938
      simpa only [one_smul] using this
    rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
    calc dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.aux_sym_27 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_27 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have hF0 : (aux_sym_9505 w.W Z).aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have key := w.dist_le_lem_228 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (le_of_card_lem_29 w aux_sym_1538 hsq) (le_of_card_lem_22 w aux_sym_1538 hG) h_step_50292
  linarith

theorem AuxNs1686.AuxNs3805.dist_le_lem_268 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    (hc : w.aux_sym_9065 ≤ sc.T) (J' : w.AuxNs3805 sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {Y' : aux_sym_1797 → aux_sym_8728 w.D q'} (hXY : AuxNs2909 (aux_sym_352 X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.auxDef_6287 β X (w.algHomDef_175 β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.AuxStruct101 sc.ω := J.aux_sym_1790
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  have hX' : AuxNs2909 (w.auxDef_6287 β X (w.algHomDef_175 β Y')) :=
    (Indep.aux_sym_4519 hX h_step_103 fun c => Equiv.addRight (zmodDef_268 (w.aux_decl_33 β) q (aux_sym_1850 (w.aux_decl_33 β) c))).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_20504 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_50292 : sc.ω.AuxNs6603 (1 / 2) fun P =>
      dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (w.algHomDef_175 β Y'))) ⊞₂ w.aux_sym_27 P (J'.Y Y'))
        (w.aux_sym_27 P (J.Y X) ⊞₂ w.aux_sym_27 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    have n₃ : sc.ω.AuxNs6603 sc.e _ := J'.names Y' hY
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.aux_sym_5458 := hω hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    have h_step_53363 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) h_step_43576) aux_sym_1538
    obtain ⟨E, h_step_34624, h_step_266, hE, h_step_38122, hsum⟩ := zmod_le_lem_9 w (β := β) hXY hSp sc.n
    obtain ⟨h_step_50981, h_step_30030, h_step_53596⟩ := aux_sym_3104.1 h_step_266
    have aux_sym_1714 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast; linarith only [h_step_43576, J.hat, h_step_53363]
    have h_step_5074 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_20504]; push_cast; linarith only [h_step_43576, J'.hat, h_step_53363]
    have h_step_55426 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ aux_sym_2439]; linarith
    have d₁ := h₁ (fun o => E o + h_step_34624 o)
      ⟨(Indep.aux_sym_4519 h_step_30030 h_step_53596.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have d₃ := h₃ h_step_34624 ⟨h_step_30030, by linarith⟩
    have hcone : w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + h_step_34624 o) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a' h_step_34624 =
        w.aux_sym_345.aux_decl_194 P sc.n a E ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a' h_step_34624 := by
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      simp only [AuxNs1686.aux_sym_345]
      erw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.zmod_lem_72 (w.sys P h7) J.aux_sym_3831 J'.aux_sym_3831 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_step_266
      simpa using this
    calc dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (w.algHomDef_175 β Y'))) ⊞₂ w.aux_sym_27 P (J'.Y Y'))
          (w.aux_sym_27 P (J.Y X) ⊞₂ w.aux_sym_27 P (J'.Y Y'))
        ≤ dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (w.algHomDef_175 β Y'))) ⊞₂ w.aux_sym_27 P (J'.Y Y'))
            (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + h_step_34624 o) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a' h_step_34624) +
          dist (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + h_step_34624 o) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a' h_step_34624)
            (w.aux_sym_27 P (J.Y X) ⊞₂ w.aux_sym_27 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_lem_19 _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_lem_19 _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have he : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := le_trans sc.aux_sym_2272 (by rw [div_le_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])
  have h_step_23409 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.dist_le_lem_228 sc hω hc (J.approx _ hX') (J.approx X hX) (J'.aux_sym_3123 Y' hY).aux_sym_181
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (le_of_card_lem_7 w aux_sym_1538 hG) h_step_50292
  linarith

theorem AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_54 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    (hc : w.aux_sym_9065 ≤ sc.T) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (aux_sym_6518 : Δ → 𝓞 L) {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * finsetDef_86 (w.aux_decl_33 β) (aux_sym_6518 c) ≤ τ₀ * q) :
    dist (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.W Z) (J.Y X ⊞₂ aux_sym_9505 w.W Z) ≤
      50 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.AuxStruct101 sc.ω := J.aux_sym_1790
  have hX' : AuxNs2909 (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) :=
    (Indep.aux_sym_4519 hX hXZ fun c => Equiv.addRight (zmodDef_268 (w.aux_decl_33 β) q (aux_sym_6518 c))).1
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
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
    have hd : dist (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) ⊞₂ aux_sym_9505 w.W Z) (J.Y X ⊞₂ aux_sym_9505 w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (dist_lem_19 _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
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
      dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z))
        (w.aux_sym_27 P (J.Y X) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤
          2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.AuxNs6603 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.AuxNs6603 sc.e _ := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω n₁ n₂)
      (by linarith [le_trans sc.aux_sym_2272 (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.aux_sym_5458 := hω hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    obtain ⟨E, h_step_50981, h_step_26938, hE, h_step_42058⟩ := zmod_le_lem_22 w hX hXZ aux_sym_6518 hκ hSp sc.n
    obtain ⟨E'', h_step_311⟩ := w.aux_lem_4050 hSp (n := sc.n) hX'
    have aux_sym_1714 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ aux_sym_2439]; push_cast
      have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      have h_step_53363 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_step_43576) aux_sym_1538
      linarith only [h_step_43576, J.hat, h_step_53363]
    have h_step_40079 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_step_40079] at h_step_42058
    have h_step_44198 : AuxNs2909 (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) :=
      (Indep.aux_sym_4519 h_step_50981 h_step_26938 fun c => Equiv.addRight (w.aux_sym_3555 P sc.n (aux_sym_6518 c))).1
    have d₁ := h₁ E'' ⟨h_step_311.1, by linarith [h_step_311.2]⟩
    have d₂ := h₂ E ⟨h_step_50981, by linarith⟩
    have hcone : w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂
        aux_sym_9505 (w.A.res P) Z = w.aux_sym_345.aux_decl_194 P sc.n a E ⊞₂ aux_sym_9505 (w.A.res P) Z := by
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      simp only [AuxNs1686.aux_sym_345]
      rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944]
      erw [← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073]
      congr 1
      have := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) (fun c => w.aux_sym_3555 P sc.n (aux_sym_6518 c)) J.aux_sym_3831
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_50981 h_step_26938
      simpa only [one_smul] using this
    have hp : aux_sym_297 (fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := AuxNs325.aux_sym_9130 (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o)) ≠
        w.aux_sym_3555 P sc.n (w.algHomDef_175 β (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) o))
      have : aux_sym_297 (fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0) ≤
          aux_sym_297 (fun o => E'' o ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) o)) +
            aux_sym_297 (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o)) ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) o)) :=
        AuxNs325.aux_le_lem_2945 (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_step_311.2]
    have h_step_24488 : aux_sym_297 (fun o => E'' o ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := h_step_311.2
    have h_step_27957 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_43370
      have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_fld_46, mul_le_mul_of_nonneg_left h_step_660 aux_sym_1930]
    have h_step_7412 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o)))) ≤
        Real.binEntropy (aux_sym_297 fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0) +
          (aux_sym_297 fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      log_card_le_lem_33 (AuxNs325.aux_sym_9630 h_step_311.1.1 h_step_44198.1 (fun a b => a - b)) 0
    have hp0 := AuxNs325.aux_sym_9130 (fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0)
    have h_step_24100 : Real.binEntropy (aux_sym_297 fun o => E'' o - (E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_step_27957 h_step_7412 (by linarith)
    have aux_sym_3024 : dist (w.aux_sym_345.aux_decl_194 P sc.n a E'')
        (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o)))) ≤
        4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
      simp only [AuxNs1686.aux_sym_345]
      erw [(w.core P).aux_lem_6748.dist_eq]
      refine le_trans (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) J.aux_sym_3831 (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        h_step_311.1 h_step_44198) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
    calc dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.aux_sym_27 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z)
        ≤ dist (w.aux_sym_27 P (J.Y (w.auxDef_6287 β X (aux_sym_6518 ∘ Z))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_345.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_sym_345.aux_decl_194 P sc.n a E'' ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂ aux_sym_9505 (w.A.res P) Z) +
          dist (w.aux_sym_345.aux_decl_194 P sc.n a (fun o => E o + w.aux_sym_3555 P sc.n (aux_sym_6518 (Z o))) ⊞₂ aux_sym_9505 (w.A.res P) Z)
            (w.aux_sym_27 P (J.Y X) ⊞₂ aux_sym_9505 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_lem_19 _ _ _ _) ?_) (le_trans (dist_lem_19 _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add aux_sym_3024 le_rfl
          · rw [hcone]
            refine le_trans (dist_lem_19 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.aux_sym_5686 sc.aux_sym_10381
  have hF0 : (aux_sym_9505 w.W Z).aux_sym_181 = 0 := (w.W.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_step_51979 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := aux_lem_15272 w aux_sym_5944 hsq he he1 (by rw [h_step_51979]; exact hH)
  rw [h_step_51979] at hFa
  have key := w.dist_le_lem_228 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (le_of_card_lem_29 w aux_sym_1538 hsq) (le_of_card_lem_22 w aux_sym_1538 hG) h_step_50292
  linarith

end aux_sym_9833.Field.AuxNs305
