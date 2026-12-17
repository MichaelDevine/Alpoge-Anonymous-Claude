import Proofs.NumberField.NumberFieldMatrixLog10
import Proofs.NumberField.NumberFieldRingHomZmod3
import Proofs.Measure.MeasurePolyZmodEq2
import Proofs.Measure.MeasureIntegrableIntegralLe2

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033 AuxStruct26.Sub

namespace AuxNs603
variable (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_8166 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toAuxStruct53.AuxNs457 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 A.F e) x = fun k => x (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) fun k i hi => by
      simp only [aux_sym_2775, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aux_eq_lem_16641 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem aux_eq_zero_lem_1715 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aux_eq_lem_16641 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toAuxStruct53.AuxNs457 S := eq S ▸ AuxStruct26.AuxNs457.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (AuxStruct26.AuxNs457.aux_sym_6126 hS hS)
  rw [eq (AuxStruct26.Sub.map _ _), ← eq S, A.dg.aux_sym_6126 S S hS hS] at h
  linarith

theorem sum_eq_lem_175 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toAuxStruct53.AuxNs457 (S j)) →
    A.dg.deg (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toAuxStruct53.AuxNs457 (S j)) → A.dg.deg (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine aux_eq_lem_8166 A ((Equiv.refl ι).prodCongr e) (AuxStruct26.AuxNs457.aux_decl_151 fun j => hS (e j)) fun x => ?_
    rw [aux_sym_46, aux_sym_46]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (aux_eq_zero_lem_1715 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toAuxStruct53.AuxNs457 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.aux_sym_6126 _ _ (hS none) (AuxStruct26.AuxNs457.aux_decl_151 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine aux_eq_lem_8166 A e (AuxStruct26.AuxNs457.aux_sym_6126 (hS none) (AuxStruct26.AuxNs457.aux_decl_151 hS')) fun x => ?_
    rw [aux_sym_46, aux_iff_lem_1132, aux_sym_46, Option.forall]
    rfl

theorem sum_eq_lem_266 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toAuxStruct53.AuxNs457 (U j)) :
    A.dg.deg (aux_sym_10033.aux_sym_3244 U) = ∑ j, A.dg.deg (U j) := by
  rw [← sum_eq_lem_175 A ι U h]
  refine aux_eq_lem_8166 A (Equiv.uniqueProd ι Unit) (AuxStruct26.AuxNs457.aux_decl_151 h) fun x => ?_
  rw [aux_sym_46, aux_sym_10033.aux_iff_lem_857]
  rfl

theorem sum_eq_lem_127 (y : A.M.F) {R : ℕ} (hy : AuxNs2652 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.aux_sym_377 (y.step ((R : ℝ) - j)) := by
  rw [AuxStruct6.D, hy.integral_lem_8 A.aux_sym_377 A.aux_lem_32774 A.aux_eq_zero_lem_858,
    AuxNs6798.finset_sum_eq_lem_166 R fun a => A.aux_sym_377 (y.step a)]

end AuxNs603

open AuxNs603 in
theorem aux_lem_13374 : AuxNs603 := by
  intro A k E
  rw [AuxNs6798.lam, sum_eq_lem_266 A (U :=
      fun i : AuxNs6798.AuxNs5479 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_eq_lem_127 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4232

theorem le_of_matrix_det_lem_41 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ aux_sym_109 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold aux_sym_109 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem aux_sym_90 {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z)
    {s : A.AuxStruct4}
    (hs : ∀ v, s ≠ N v) : C.E.aux_sym_10349 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.aux_sym_378 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, C.E.cast v, C.aux_sym_9587 v, aux_sym_9362, AuxNs2799.aux_sym_118, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem log_finset_le_lem_47 (step : AuxNs3802.AuxNs3790) (zero : AuxNs3802.auxDef_1260) {A : AuxStruct6} {k : ℕ}
    (E : A.B.AuxNs3693 k)
    (s : A.AuxStruct4) (hp : E.aux_sym_10349 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.aux_sym_377 ((E.aux_decl_973 (j + 1)).map (aux_sym_8762 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (AuxNs3802.auxDef_12954 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_le_lem_782 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end AuxNs4232

open AuxNs4232 in
theorem aux_decl_491 : AuxNs3802.AuxNs1164 → AuxNs3802.AuxNs3749 → AuxNs3802.auxDef_1260 →
    AuxNs3802.AuxNs3790 →
    AuxNs3802.AuxNs4483 → AuxNs3802.logFinsetSumDef_4 → AuxNs4232 := by
  intro fiber sum zero step taylor aux_sym_9676 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := aux_sym_90 C hs
  have hR : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  have hx : (C.E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast hR
  rw [AuxStruct6.AuxStruct209.aux_sym_347, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.aux_sym_3481 (C.aux_sym_5829 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.aux_sym_5734 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, aux_sym_10964, hk]
    simpa using hD
  · have aux_sym_3364 := log_finset_le_lem_47 step zero C.E s hp (2 * C.E.aux_sym_5734)
    have hw : A.B.toAuxStruct53.AuxNs457 (C.E.aux_decl_973 (2 * C.E.aux_sym_5734)) :=
      (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) (2 * C.E.aux_sym_5734) (2 * C.E.aux_sym_5734)).2
    have aux_sym_8814 := taylor A s (2 * C.E.aux_sym_5734) (C.E.aux_decl_973 (2 * C.E.aux_sym_5734)) hw
    have aux_sym_7426 := aux_sym_9676 A C.E (2 * C.E.aux_sym_5734) ∅ h1 (by omega)
    simp only [C.aux_sym_5829, C.aux_sym_7207, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at aux_sym_7426
    unfold AuxNs3802.auxDef_12954 at aux_sym_3364
    push_cast at aux_sym_3364 aux_sym_8814 aux_sym_7426
    rw [hx] at aux_sym_3364 aux_sym_8814 aux_sym_7426
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra aux_sym_8036
      rw [not_nonempty_iff] at aux_sym_8036
      simp [aux_sym_10033.AuxStruct29.aux_sym_5734] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (le_of_matrix_det_lem_41 (C.E.one v)).trans (C.aux_sym_7207 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have aux_sym_7560 := Real.log_two_gt_d9
    have aux_sym_5417 := log_le_lem_782 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold aux_sym_10964
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5047

theorem aux_lem_16317 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem zmod_injective_lem_13 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine aux_lem_16317 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end AuxNs5047

open AuxNs5047 in
theorem aux_lem_31022 : AuxNs5047 := by
  intro A k R H N z C π hP
  have aux_sym_8036 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    aux_lem_16317 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => aux_sym_9362 _ (C.E.aux_sym_9587 v), fun v => ?_, fun v w hvw e => aux_sym_8036 hvw ?_,
    fun v => A.auxDef_6224 π (C.E.z v), C.E.R, fun v => A.aux_lem_9393 π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    zmod_injective_lem_13 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (aux_sym_7243 π.1) (π.1 : ℕ)]
    simp only [aux_sym_9362, Matrix.map_apply, C.aux_sym_9587, AuxNs2799.aux_sym_118] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs2286
variable {A : AuxStruct6}

theorem le_of_matrix_lem_131 (π : A.aux_sym_7730) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4)
    (S : A.M.Sub κ) :
    A.B.red π (S.aux_sym_254 (aux_sym_137 t)) ≤ (A.B.red π S).aux_sym_254 (t.map π.aux_sym_81) := by
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_2]
  exact (A.B.matrix_fld_2 π t _).trans ((A.B.red π).monotone (AuxStruct26.Sub.le_of_matrix_lem_3 _ _))

theorem aux_le_lem_5376 (π : A.aux_sym_7730) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (AuxNs6798.lam z R) ≤ AuxNs6798.lam (fun v => A.auxDef_6224 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := le_of_matrix_lem_131 π (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : aux_sym_137 (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [aux_sym_137, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0) π.aux_sym_81 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem aux_le_lem_9334 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k}
    (h : E.AuxNs3959 π E') (e : ℕ) :
    A.B.red π (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := by
  rw [AuxNs6798.aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one, AuxNs6798.aux_eq_lem_5943 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := le_of_matrix_lem_131 π (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)) (AuxNs6798.lam E.z E.R)
  have e₁ : aux_sym_137 (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)) =
      aux_sym_9362 A.F (AuxNs6798.co E.aux_sym_9587 E.R e) := by
    ext i j
    simp [aux_sym_137, aux_sym_9362]
  have e₂ : (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)).map π.aux_sym_81 =
      aux_sym_9362 _ (AuxNs6798.co E.aux_sym_9587 E.R e) := by
    ext i j
    simp [aux_sym_9362]
  rw [e₁, e₂] at h₁
  exact h₁.trans (AuxStruct26.Sub.aux_lem_427 _ (aux_le_lem_5376 π E.z E.R))

theorem aux_le_lem_2621 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k}
    (h : E.AuxNs3959 π E') (s : A.AuxStruct4)
    (e : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 e).map (aux_sym_8762 (π.aux_sym_81 s, 1) e) : (A.aux_sym_81 π).M.Sub Unit)
      (A.aux_sym_27 π ((E.aux_decl_973 e).map (aux_sym_8762 ((s : A.F), 1) e))) ≤
          aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
  have low := A.B.matrix_fld_2 π (aux_sym_8762 (s, 1) e) (E.aux_decl_973 e)
  rw [aux_sym_10033.eq_of_ring_hom_lem_368, aux_sym_137, aux_sym_10033.eq_of_ring_hom_lem_368, map_one, map_one] at low
  refine (AuxStruct315.aux_le_lem_9646 _ low).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490, ← A.B.aux_sym_9838 π (E.aux_decl_973 e), ← aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_9334 E h e)]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ _ _ _)

theorem aux_sym_90 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E')
    {s : A.AuxStruct4}
    (hs : E'.aux_sym_10349 (π.aux_sym_81 s, 1)) : E.aux_sym_10349 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.aux_sym_9587 v 0 0 : A.AuxStruct4) * s + (E.aux_sym_9587 v 0 1 : A.AuxStruct4) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, aux_sym_9362] using h₀
  simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h.1 v, aux_sym_9362] using congrArg π.aux_sym_81 int

end AuxNs2286

open AuxNs2286 in
theorem aux_lem_11009 : AuxNs2286 := by
  intro A k E π E' s h hs'
  have hp := aux_sym_90 E h hs'
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by rw [aux_sym_10033.AuxStruct29.aux_sym_5734, h.2.2, aux_sym_10033.AuxStruct29.aux_sym_5734]
  have hx : AuxNs3783 (E'.aux_sym_347 (π.aux_sym_81 s, 1)) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (h_step_10213 ▸ E'.aux_eq_lem_13012 hs' ▸ E'.aux_lem_3719 hs'.1)
  have hy : AuxNs3783 (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (AuxStruct6.aux_lem_9393 π (E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1))
  have mean : (E'.aux_sym_347 (π.aux_sym_81 s, 1)).aux_sym_181 = (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).aux_sym_181 := by
    rw [AuxStruct6.aux_eq_lem_3563, ← E.aux_eq_lem_13012 hp, ← E'.aux_eq_lem_13012 hs', E.sum_eq_lem_765 hp.1, E'.sum_eq_lem_765 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact AuxStruct6.aux_eq_lem_3563 π (E.z v)
  have l1 : ∫ a, AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, 1)).step a)
      ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := by
    rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hy.aux_sym_7862.low a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact
                                                    le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hx.2.2 a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [AuxNs6798.finset_sum_eq_lem_166 _
      fun a => AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, 1)).step a) ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [AuxStruct6.aux_sym_4084, AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 hp, ← h_step_10213,
        AuxNs6798.aux_eq_lem_7220 E' hs']
    exact aux_le_lem_2621 E h s _
  have law := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  rw [aux_sym_6440.integral_eq_lem_40 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.aux_sym_5734.cast_nonneg (α := ℝ))]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4662

theorem aux_lem_15357 {A : AuxStruct6} (π : A.aux_sym_7730) (s : A.AuxStruct4) : aux_sym_283 (auxDef_5373 (π.2 s)) =
    (Pair.aux_sym_81 π s, 1) := by
  simp [auxDef_5373, aux_sym_283, Pair.aux_sym_81, WittVector.constantCoeff_apply]

end AuxNs4662

open AuxNs4662 in
theorem aux_lem_17805 : AuxNs4662 := by
  intro A k R H N z C π E' s h_step_23599 hinj hoff
  have inj : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod π.1)) :=
    AuxNs1028.AuxNs2799.aux_injective_lem_13.comp hinj
  unfold aux_decl_254
  rw [aux_sym_1256.aux_eq_lem_16461 π.1 _ _ _ E' (fun v => algHomZmodDef_7 (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), aux_lem_15357, E'.aux_eq_lem_13012 hoff]
  · simp [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_23599.1 v, C.aux_sym_9587 v, aux_sym_9362, algHomZmodDef_7, aux_sym_283]
  · rw [inj.extend_apply, h_step_23599.2.1 v, C.aux_sym_5829 v]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802

end

end
