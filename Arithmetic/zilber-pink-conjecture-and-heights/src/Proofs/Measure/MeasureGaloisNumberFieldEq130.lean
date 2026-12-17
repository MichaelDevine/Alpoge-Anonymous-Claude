module
public import Proofs.Measure.MeasureGaloisNumberField370
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Measure.MeasureMatrixSubgroupEq3
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureIntegralPolyEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace MeasureGaloisNs209

open Classical in
theorem finset_eq_of_prime_lem {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    aux_sym_10283 p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      aux_sym_10283 p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have h_step_23577 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, h_step_23577]
    simp
  have key := aux_eq_lem_11481 (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply aux_eq_lem_12947
  intro v aux_sym_6589
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end MeasureGaloisNs209

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup auxDef_4947} [Fintype G]

theorem of_zmod_nnreal_lem_76 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 (aux_sym_352 (E 0) (E 1))) :
    w.aux_sym_345.aux_decl_413 P n ![a, c] E =
      (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n c (T.aux_sym_3736 P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.aux_sym_10288 P n * (T.aux_sym_260 P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.zmod_eq_lem_241 hIn hP hn).1.mul ?_
    have h := T.aux_lem_22583 (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.aux_sym_260 P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.aux_sym_3736 P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6106.aux_sym_3736, hu']
  rw [h2, aux_sym_9833.Cone.eq_of_zmod_lem_334 (w.sys P h7) hc u (AuxNs2909.snd hE)]
  simp only [aux_sym_9833.AuxNs1686.aux_decl_413, AuxNs2796.finset_eq_lem_94, aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem of_number_field_alg_hom_lem_4 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : AuxNs5949 n om)
    {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 (aux_sym_352 (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_step_6378 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_step_31698 : ∀ b : Bool × (w.D → Fin H'), T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (h_step_52168 : (T.numberFieldMatrixAlgHomDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8606 P) :
    (T.numberFieldMatrixAlgHomDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8408 P (w.A.res P)
        (w.aux_sym_345.aux_decl_413 P n ![om, om] E) =
      (w.core P).aux_decl_62 (((k : ℝ) * t).toNNReal⁻¹ •
        (finsetDef_241 (P : ℕ) (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G)
          (AuxStruct27.subgroupZmodNnrealDef_2 (w.sys P h7) n om (E 0) (T.aux_sym_3736 P n (E 1)) t e (w.finsetDef_213 Y N') G (T.AuxNs34 β N' ∘ w.auxDef_10354 β))
          (T.algHomDef_110 β hk x)).aux_sym_347 ((0 : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ)))) := by
  set D := T.numberFieldMatrixAlgHomDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x with h_step_7547
  set x' := T.algHomDef_110 β hk x with hx'
  have h_step_32314 : P ∈ w.aux_sym_5458 := hIn hP
  set c : Fin k → ℤ := fun j => T.aux_sym_120 P n (w.auxDef_10354 β (x' j).1) with hc
  set h_step_33436 : aux_sym_7243 P := (((T.aux_sym_10288 P n).val : ℕ) : aux_sym_7243 P) with h_step_30057
  have h_step_5611 : ∀ j, D.aux_sym_9587 j = !![1, -T.aux_sym_118 (w.auxDef_10354 β (x' j).1); 0, 1] := fun j => rfl
  have aux_sym_10268 : ∀ j, D.aux_sym_118 P j = ((h_step_33436 * ((c j : ℤ) : aux_sym_7243 P) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    intro j
    simp [AuxNs966.aux_sym_118, h_step_5611, AuxNs1686.auxDef_1775, h_step_32314, T.aux_eq_lem_2407 hIn hP hn, h_step_30057, hc]
  have h_step_18868 : h_step_33436 ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.zmod_eq_lem_241 hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [h_step_30057, CharP.cast_eq_zero_iff (aux_sym_7243 P) (P : ℕ)] at h0
    have h_step_48520 : Nat.Coprime (T.aux_sym_10288 P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd h_step_48520.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply h_step_52168.1
    rw [aux_sym_10268 a, aux_sym_10268 b]
    exact congrArg (fun y : aux_sym_7243 P => ((h_step_33436 * y : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) hab
  have h_step_22216 : ∀ j, AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G (x' j) =
      (((c j : ℤ) : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ))) := by
    intro j
    simp [AuxStruct27.subgroupZmodPrimeDef, aux_sym_138, hc]
  have hu := T.of_zmod_nnreal_lem_76 h7 hIn hP hn hom hom hE
  have h_step_14683 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_step_6544 : ∀ j, (w.A.res P).F (D.fld_1515 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : auxDef_4947) • finsetDef_215 (w.A.res P) (w.finsetDef_213 Y N')) := by
    intro j
    show (w.A.res P).F (((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : auxDef_4947).1) = _
    obtain ⟨I, hI⟩ := of_finset_lem_193 (w.finsetDef_213 Y N')
    have hps : ((aux_sym_1917.aux_sym_8411 ⊤ (w.finsetDef_213 Y N')).aux_sym_226 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).AuxNs392 := ⟨I, hI.aux_sym_226 h_step_14683⟩
    rw [← AuxStruct53.aux_eq_lem_11722 _ _ hps, AuxStruct53.scale _ _ _ hθ.ne' ⟨I, hI⟩, AuxStruct53.eq_of_nnreal_lem_290,
      AuxStruct53.aux_eq_lem_22]
    rfl
  have aux_sym_5181 : ∀ l, Setoid.ker (T.AuxNs34 β N' l) = Setoid.ker (T.aux_sym_2277 β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (numberFieldDef_21 L).injective.eq_iff
  have h_step_39879 : ∀ l, (w.core P).aux_decl_62 (aux_sym_9505 (w.core P).W' (T.AuxNs34 β N' l)) =
      (w.A.res P).F (aux_sym_1917.F (Setoid.ker (T.aux_sym_2277 β N' l))) := by
    intro l
    have h := Core.aux_eq_lem_12468 (w.core P) (T.of_alg_hom_lem_167 β (N' := N') l)
    unfold aux_sym_9505 at h ⊢
    rw [aux_sym_5181]
    exact h
  have hpj : ∀ j, D.aux_sym_8746 j = aux_sym_1917.F (Setoid.ker (T.aux_sym_2277 β N' (w.auxDef_10354 β (x' j).1))) := fun j => rfl
  have aux_sym_9320 : (fun j => t.toNNReal • ((w.aux_sym_345.aux_decl_413 P n ![om, om] E ⊞₂ (w.A.res P).F (D.aux_sym_8746 j)) ⊞₂
      (w.A.res P).F (D.fld_1515 j))) = fun j => (w.core P).aux_decl_62
        (AuxStruct27.subgroupZmodNnrealDef_2 (w.sys P h7) n om (E 0) (T.aux_sym_3736 P n (E 1)) t e (w.finsetDef_213 Y N') G (T.AuxNs34 β N' ∘ w.auxDef_10354 β)
          (x' j)) := by
    funext j
    rw [h_step_6544 j, hu, hpj j, ← h_step_39879]
    simp only [AuxStruct27.subgroupZmodNnrealDef_2, zmodNnrealDef_28, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_1073, Core.aux_sym_5140, eq_of_finset_lem_386, Function.comp]
    rfl
  have h_step_14664 : D.aux_sym_118 P = fun j => ((h_step_33436 * ((c j : ℤ) : aux_sym_7243 P) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := funext aux_sym_10268
  unfold AuxNs966.aux_sym_8408 finsetDef_241
  rw [aux_eq_lem_14502, Core.eq_of_nnreal_lem_250]
  congr 1
  rw [h_step_14664]
  refine (MeasureGaloisNs209.finset_eq_of_prime_lem (P : ℕ) h_step_33436 h_step_18868 (fun j => ((c j : ℤ) : aux_sym_7243 P)) hinj
    (fun j => t.toNNReal • ((w.aux_sym_345.aux_decl_413 P n ![om, om] E ⊞₂ (w.A.res P).F (D.aux_sym_8746 j)) ⊞₂
      (w.A.res P).F (D.fld_1515 j)))).trans ?_
  refine (aux_sym_9833.finset_eq_lem_88 (P : ℕ) (fun j => (((c j : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.aux_sym_345.aux_decl_413 P n ![om, om] E ⊞₂ (w.A.res P).F (D.aux_sym_8746 j)) ⊞₂
      (w.A.res P).F (D.fld_1515 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).aux_decl_62 (aux_sym_9833.finset_eq_lem_88 (P : ℕ)
    (fun j => AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G (x' j)) c h_step_22216 fun j =>
      AuxStruct27.subgroupZmodNnrealDef_2 (w.sys P h7) n om (E 0) (T.aux_sym_3736 P n (E 1)) t e (w.finsetDef_213 Y N') G (T.AuxNs34 β N' ∘ w.auxDef_10354 β)
        (x' j))).symm
  rw [eq_of_zmod_lem_85 (w.core P) c hinj]
  exact congrArg (fun z => aux_sym_5944 (P : ℕ) c z 0) aux_sym_9320

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
