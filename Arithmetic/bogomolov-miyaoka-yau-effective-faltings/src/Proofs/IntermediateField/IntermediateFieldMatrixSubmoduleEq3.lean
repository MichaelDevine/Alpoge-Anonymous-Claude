import Proofs.IntermediateField.IntermediateFieldValuationMatrixEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace AuxNs5641

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} [AuxNs699 Ω F] {t : Ω}
  (k : AuxStruct41) (l : AuxStruct222) (ht : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M)
include k l ht X hM

theorem sum_prod_eq_of_finset_lem_20 {J : Type} (A : Finset J) (G : J → S.aux_sym_10325 → F) (m : J → ℤ) (hG : ∀ j, AuxStruct59 M (G j)) :
    AuxStruct59 M (∏ j ∈ A, G j ^ m j) ∧ aux_sym_2075 M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • aux_sym_2075 M (G j) := by
  obtain ⟨m1, aux_sym_1112⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [aux_sym_171 k.aux_sym_5632.fld_2726 one_ne_zero, x.aux_lem_603 k.aux_sym_5632.aux_sym_7194]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (aux_sym_1112 _ (hG j)).1 (m j)
    obtain ⟨aux_sym_1323, aux_sym_1492, -⟩ := (aux_sym_1112 _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨aux_sym_1323, by rw [aux_sym_1492, p2, ih.2]⟩

theorem eq_of_finset_lem_132 (hF : AuxStruct302) (hG : finsetDef_434) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : AuxNs295 Φ s)
    (hΦ : AuxNs1035 M Φ) (x : aux_sym_9762 Ω F) : lead b.1 x (auxDef_1682 M s (M.sp x)) = aux_sym_6360 (aux_decl_367 s x b.1) := by
  obtain ⟨g1, g2, -, -, aux_sym_1654⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.aux_sym_9276 x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [aux_sym_1654, lead, h1]

end AuxNs5641

theorem aux_sym_7028 : auxDef_3180 := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.aux_lem_30523 (Ω := Ω) (F := F)
  have hC := k.aux_sym_5632
  suffices h : ∀ b : aux_sym_3292 L t, 0 ≤ E ∧ _ from ⟨(h (k.aux_lem_18890 ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, aux_sym_10718, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := AuxNs5641.sum_prod_eq_of_finset_lem_20 k l ht X hM Finset.univ (fun j => auxDef_1682 M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, auxDef_1682 M (s' j) ^ m j) β = ∏ j, auxDef_1682 M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, auxDef_1682 M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : aux_sym_1389 Ω s σ = aux_decl_448 Ω σ + aux_sym_2075 M (auxDef_1682 M s) := by rw [g2, aux_sym_1389]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ auxDef_3305 M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, aux_sym_2337, aux_sym_4882, aux_sym_2799, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, aux_sym_6544⟩ := (aux_sym_4882 _).1 hmem
  rw [aux_sym_2799, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at aux_sym_6544
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.aux_sym_3971 Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.aux_iff_lem_967 hφ] at this
    rw [hE, Finsupp.add_apply, aux_sym_171 hC.fld_2726 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold aux_sym_243 at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (aux_sym_6360 (b.1 (x.val (σ / x.aux_sym_350 ^ x.aux_sym_61 σ))) - aux_sym_6360 (aux_decl_367 s x b.1))) =
      E.sum fun x j => j * aux_sym_6360 (b.1 (x.val (σ / auxDef_1682 M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← AuxNs3766.aux_lem_198 k l ht X hM g1 hσ.1 (M.aux_sym_9276 x)] at h0
    simp only
    rw [← eq_of_valuation_nnreal_lem_15 _ h0, (of_valuation_nnreal_lem_14 hC b.1 x).aux_decl_448 hσ.1 (g1.ne _), AuxNs5641.eq_of_finset_lem_132 k l ht X hM hF hG hs hΦ, lead]
  have e2 : (aux_sym_1389 Ω s σ).sum (fun x j => (j : ℝ) * (aux_sym_6360 (b.1 (x.val (φ / x.aux_sym_350 ^ x.aux_sym_61 φ))) -
      ∑ j, m j * aux_sym_6360 (aux_decl_367 (s' j) x b.1))) = (aux_sym_1389 Ω s σ).sum fun x j => j * aux_sym_6360 (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← AuxNs3766.aux_lem_198 k l ht X hM p1 hφ (M.aux_sym_9276 x)] at h0
      have hA := of_valuation_nnreal_lem_14 hC b.1 x
      simp only
      rw [← eq_of_valuation_nnreal_lem_15 _ h0, hA.aux_decl_448 hφ (p1.ne _), hG', hA.aux_decl_100 _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.aux_lem_492 ((g' j).1.ne _) (m j)).trans
          (by rw [AuxNs5641.eq_of_finset_lem_132 k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / nnrealISupDef M (auxDef_1682 M s) i = r := fun i => by
    rw [hr i, ← (aux_sym_10718 i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have aux_sym_7858 : aux_sym_2135 s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [aux_sym_10002, hr', Finset.sup_const Finset.univ_nonempty]
  have aux_sym_755 : (∑ j, m j * (aux_sym_6598 Ω (s' j)).aux_sym_377 : ℤ) = ∑ i, auxDef_3817 M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [AuxNs84.aux_sym_377]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, ih]
  have aux_sym_6595 : aux_sym_6360 (b.1 (c b)) * (aux_sym_6598 Ω s).aux_sym_377 ≤ ∑ i, aux_sym_6360 (M.v i φ / nnrealISupDef M G' i) * auxDef_3817 M (auxDef_1682 M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (aux_sym_6850
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (aux_sym_2337 i))) (le_trans ?_ aux_sym_6544)) (by exact_mod_cast (aux_sym_10718 i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / nnrealISupDef M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, aux_sym_7858, aux_sym_755, Int.cast_sum]
  linarith

end aux_sym_5167.AuxNs6225.Inter
