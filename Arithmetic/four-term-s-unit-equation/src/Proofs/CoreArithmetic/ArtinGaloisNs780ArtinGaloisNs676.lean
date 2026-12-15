import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic1752
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart7

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem ArtinGaloisNs676 : CoreArithmeticNs3856.CombinatoricsGraphNs26 := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
theorem norm_le_lem_428 (S : CoreArithmeticNs212 2 K F D) (hN : FinPlaceDetStruct K S.polynomial_rings_lt_lem_158) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [core_arithmetic_eq_lem_6794 S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem norm_iff_lem_90 (S : CoreArithmeticNs212 2 K F D) (hN : FinPlaceDetStruct K S.polynomial_rings_lt_lem_158) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [core_arithmetic_eq_lem_6794 S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem core_arithmetic_iff_lem_620 (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem core_arithmetic_lt_lem_230 (hl : IsCoreArithmeticLePred158 C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem core_arithmetic_exists_lem_1112 : CoreArithmeticNs3856.NormStruct18 := by
  intro K F _ _ _ D B T C b linear_recurrence_eq_lem_476 c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((core_arithmetic_iff_lem_620 C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((core_arithmetic_iff_lem_620 C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := pick 0 1
  obtain ⟨j, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := pick 2 3
  refine norm_iff_lem_90 _ (hN _) e'.2 ?_
  rw [map_sub]
  exact core_arithmetic_lt_lem_230 C hl he (fun δ => hg δ i j) (norm_le_lem_428 _ (hN _) _ hc) (s i j i0 ideal_zmod_eventually_lem core_arithmetic_le_lem_4728 mvpolyPolyDef_950) (s' i j i0 ideal_zmod_eventually_lem core_arithmetic_le_lem_2850 core_arithmetic_eq_lem_9840)

theorem core_arithmetic_exists_lem_610 : CoreArithmeticNs3856.NormStruct14 := by
  intro K F _ _ _ D B T C a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 val_fld_3814 e e' ne hl hN hg hq IsMatrixLinearExistsPred212 _ matrix_linear_le_lem_2088 h_eq_hyp_6612 t0 h_eq_hyp_5686 core_arithmetic_le_lem_4224 he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (mvpolyPolyDef_720 i - val_fld_3814 i) := ⟨_, fun _ => rfl⟩
  have wittMvpolyPolyDef_84 : u 3 = 0 := by rw [hu, matrix_linear_le_lem_2088, h_eq_hyp_6612, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, h_eq_hyp_5686, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = norm_le_lem ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = norm_le_lem ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 ((C.S e.1).w e.2) a
    exact le_antisymm (core_arithmetic_le_lem_2832 _ _ _)
      (hk.ge.trans ((core_arithmetic_iff_lem_620 C he (ne i) fun δ => hq δ k i).2 ((core_arithmetic_le_lem_2832 _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = norm_le_lem ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ norm_le_lem ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := core_arithmetic_le_lem_4224 (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := core_arithmetic_lt_lem_230 C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (norm_le_lem_428 _ (hN _) _ (IsMatrixLinearExistsPred212 j)) (norm_le_lem_428 _ (hN _) _ (IsMatrixLinearExistsPred212 i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittMvpolyPolyDef_84, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [wittMvpolyPolyDef_84, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [wittMvpolyPolyDef_84, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittMvpolyPolyDef_84, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine norm_iff_lem_90 _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)
  · exact mvpoly_poly_eq_lem_1986
  · exact polynomial_rings_eq_lem_4406
  · exact (congrArg _ wittMvpolyPolyDef_84).trans_lt (by simp)

end Arithmetic2.ArtinGaloisNs780
