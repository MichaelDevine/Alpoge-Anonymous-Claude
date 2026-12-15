import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_5688 : IsMatrixLinearEqPred1534 := by
  intro hC hK h_card_hyp_78 hF hS IsConvexMeasureExistsPred82 h_eq_hyp_9522 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hf
  have := hb.core_arithmetic_eq_lem_294
  have abelianHeightsDef_526 := fun i => (hV.core_arithmetic_iff_lem_1046 (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.CoreArithmeticNs3758 | V.MatrixLinearNs2330 f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.val_fld_6160 L (S.K i) _ (abelianHeightsDef_526 i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.core_arithmetic_iff_lem_16 hC (abelianHeightsDef_526 i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := h_eq_hyp_9522 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.abelian_heights_le_lem_6 ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have log_sum_prod_exists_lem : IsAbelianHeightsLePred24 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have convexMeasureDef_662 : ∀ γ, V.MatrixLinearNs2330 f γ → V.ev γ a = 0 → V.ev γ (f ^ n + IsAbelianHeightsLePred24 Ω ν * g) = V.ev β (f ^ n + IsAbelianHeightsLePred24 Ω ν * g) →
      V.CoreArithmeticNs3992 Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.matrix_linear_eq_lem_3936 _ h2 _ m1 _ log_sum_prod_exists_lem, ch.matrix_linear_eq_lem_3936 _ hβ _ m1 _ log_sum_prod_exists_lem, ch.matrix_linear_prop_lem_644 _ h2 _ cm _ hg, ch.matrix_linear_prop_lem_644 _ hβ _ cm _ hg,
      ch.artin_galois_eventually_lem_20 γ _ ν (by simp), ch.artin_galois_eventually_lem_20 β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have abelian_heights_eq_lem_2914 : f ^ n + IsAbelianHeightsLePred24 Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge log_sum_prod_exists_lem))
  generalize f ^ n + IsAbelianHeightsLePred24 Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [CoreArithmeticNs3360.A, p1]
  refine (sum_eq_lem_1090 (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' abelian_heights_eq_lem_2914⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (sum_eq_lem_1090
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' abelian_heights_eq_lem_2914).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (IsConvexMeasureExistsPred82 L Ω F b S V hb hV f' hf').1 x h.1 (hb.core_arithmetic_le_lem_884 h.2)
    have c1 : V.ConvexMeasureGenNs b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.core_arithmetic_iff_lem_16 hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.linear_recurrence_iff_lem_94 γ β x c1).2 (core_arithmetic_eq_lem_10634 (convexMeasureDef_662 γ c1.1 (hb.core_arithmetic_le_lem_3692 (c1.2.2 a ha) (by simp [h2]))
      (hb.core_arithmetic_le_lem_3692 (c1.2.2 f' abelian_heights_eq_lem_2914) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact convexMeasureDef_662 γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.core_arithmetic_iff_lem_16 hC (abelianHeightsDef_526 _) (ch.reg a ha _ h2)).1 h3)) h.2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
