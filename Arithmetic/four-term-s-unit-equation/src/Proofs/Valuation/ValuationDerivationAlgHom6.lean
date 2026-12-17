import Proofs.Valuation.ValuationDerivationAlgHom10
import Proofs.Valuation.ValuationDerivationRingHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem AuxNs1656 : AuxNs6628.AuxNs339 := by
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
theorem le_of_norm_lem_6 (S : aux_sym_348 2 K F D) (hN : norm_aux K S.aux_sym_6643) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [eq_of_derivation_lem_185 S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem aux_lt_lem_1220 (S : aux_sym_348 2 K F D) (hN : norm_aux K S.aux_sym_6643) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [eq_of_derivation_lem_185 S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem aux_iff_lem_1213 (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem aux_lem_9355 (hl : derivationAlgHomComplexDef_2 C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem aux_lem_27050 : AuxNs6628.derivationComplexNormDef := by
  intro K F _ _ _ D B T C b aux_sym_5270 c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((aux_iff_lem_1213 C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((aux_iff_lem_1213 C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, aux_sym_7635, aux_sym_4725⟩ := pick 0 1
  obtain ⟨j, aux_sym_3336, aux_sym_7167, aux_sym_4350⟩ := pick 2 3
  refine aux_lt_lem_1220 _ (hN _) e'.2 ?_
  rw [map_sub]
  exact aux_lem_9355 C hl he (fun δ => hg δ i j) (le_of_norm_lem_6 _ (hN _) _ hc) (s i j i0 aux_sym_3336 aux_sym_7635 aux_sym_7167) (s' i j i0 aux_sym_3336 aux_sym_4725 aux_sym_4350)

theorem aux_lem_14355 : AuxNs6628.derivationAlgHomComplexDef := by
  intro K F _ _ _ D B T C a aux_sym_5270 aux_sym_5344 aux_sym_6362 e e' ne hl hN hg hq aux_sym_4070 _ aux_sym_9222 h_step_37955 t0 h_step_32677 aux_sym_6833 he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (aux_sym_5344 i - aux_sym_6362 i) := ⟨_, fun _ => rfl⟩
  have aux_sym_10939 : u 3 = 0 := by rw [hu, aux_sym_9222, h_step_37955, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, h_step_32677, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = aux_sym_4 ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = aux_sym_4 ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := aux_eq_lem_4931 ((C.S e.1).w e.2) a
    exact le_antisymm (aux_sym_4695 _ _ _)
      (hk.ge.trans ((aux_iff_lem_1213 C he (ne i) fun δ => hq δ k i).2 ((aux_sym_4695 _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = aux_sym_4 ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ aux_sym_4 ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := aux_sym_6833 (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := aux_lem_9355 C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (le_of_norm_lem_6 _ (hN _) _ (aux_sym_4070 j)) (le_of_norm_lem_6 _ (hN _) _ (aux_sym_4070 i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [aux_sym_10939, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [aux_sym_10939, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [aux_sym_10939, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [aux_sym_10939, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine aux_lt_lem_1220 _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ aux_sym_8407 aux_sym_6691)
  · exact aux_sym_8407
  · exact aux_sym_6691
  · exact (congrArg _ aux_sym_10939).trans_lt (by simp)

end aux_sym_5167.AuxNs1900
