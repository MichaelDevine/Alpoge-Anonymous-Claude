import Proofs.General.AuxLemmas796
import Proofs.NumberField.NumberFieldPlaceLaurent10
import Proofs.NumberField.NumberFieldPlaceMvpoly69
import Proofs.NumberField.NumberFieldPlacePolyLe8
import Proofs.NumberField.NumberFieldLaurentFinrank
import Proofs.General.AuxDefs40

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 aux_sym_7962.Field aux_sym_7962.AuxNs1254 AuxNs3968 AuxNs3968.AuxNs204 Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem place_ideal_mem_of_finset_lem (S : Finset (FinitePlace F)) : primeSum_2 (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum_2, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem aux_sym_8946.aux_iff_lem_1631 (T : aux_sym_8946) (C : AuxNs2369 F) (S : Finset (FinitePlace F)) :
    C.finsetDef_191 (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, finrankRingHomAlgHomDef C.field C.aux_sym_2928 w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.aux_sym_10274 F C w _ fun a => by simpa using T.aux_sym_1532 F w.maximalIdeal a).symm

theorem aux_sym_8946.aux_decl_16 (T : aux_sym_8946) (back : AuxNs1082.auxDef_14264) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : IsPointedCurve2 g A) : ∃ (C : AuxNs2369 F) (x : C.AuxStruct13) (j : C.field →ₐ[F] F⸨X⸩), C.aux_sym_2928 = g ∧
      laurentAlgHomDef_15 x j ∧ regularOff_2 j = A ∧ ∀ w : FinitePlace F, AuxNs919 g A w.1 → finrankRingHomAlgHomDef C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.aux_sym_1451 F K (((T.aux_sym_7865 F K).1 g).1 gen).1
  obtain ⟨up, h_step_40387, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.aux_sym_4408 F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => h_step_40387 _ (red w hw)⟩
  exact (((T.aux_sym_7865 F _).1 _).1 (T.aux_sym_4681 F C).2.2.1).2.symm.trans (((T.aux_sym_7865 F _).1 g).1 (up gen)).2

theorem aux_lem_15783 (T : aux_sym_8946) (back : AuxNs1082.auxDef_14264) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : numberFieldLaurentFinrankDef_4 g r a b B) : numberFieldPlaceLaurentDef_3 g r a b B := by
  intro F E _ _ _ _ _ hr A S aux_sym_5632 good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.aux_decl_16 back pos aux_sym_5632
  exact place_ideal_mem_of_finset_lem S ▸ h F E C x j _ hr rfl hx ((T.aux_iff_lem_1631 C S).2 fun w hw => red w (good w hw)) m hm

theorem aux_lem_29295 (T : aux_sym_8946) (aux_sym_8699 : aux_sym_956) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : numberFieldPlaceLaurentDef_3 g r a b B) : numberFieldLaurentFinrankDef_4 g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨aux_sym_5632, reduce⟩ := aux_sym_8699 F _ _ j pos (T.aux_sym_4681 F C).2.2.1 hx.1
  have hpos : 0 < small C.aux_sym_2928 := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.aux_sym_2928) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) aux_sym_5632 (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.aux_iff_lem_1631 C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ primeSum_2 (S ∩ {w : FinitePlace F | w (small C.aux_sym_2928) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := aux_sym_6479.AuxNs5635.place_finrank_le_lem_7 (small C.aux_sym_2928) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.aux_sym_2928) ≤ r * small C.aux_sym_2928 :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← place_ideal_mem_of_finset_lem, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold primeSum_2 at hi hb ⊢
  nlinarith

theorem aux_lem_13400 (T : aux_sym_8946) (back : AuxNs1082.auxDef_14264) (h : AuxNs5686 ∧ AuxNs6905) : aux_sym_6479 :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (aux_lem_15783 T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (aux_lem_15783 T back (by omega) hB)⟩

theorem aux_lem_5493 (T : aux_sym_8946) (back : AuxNs1082.auxDef_14264) (good : numberFieldDef_54) (h : aux_sym_7962.AuxNs5070) : AuxNs5070 := by
  intro F _ _ g pos
  obtain ⟨A, -, -, aux_sym_5632, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.aux_decl_16 back pos aux_sym_5632
  exact ⟨C, _, rfl, ⟨x⟩, (T.aux_iff_lem_1631 C (good F _ A pos aux_sym_5632).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end aux_sym_5167.AuxNs2369
