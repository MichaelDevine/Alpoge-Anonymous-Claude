module
public import Proofs.ArtinGalois.ArtinGaloisNs1988ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1988LinearRecurrenceMem

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F]

theorem artin_galois_mem_lem_854 (K : Subfield F) (hK : adjoin ArtinGaloisStruct462 (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset ArtinGaloisStruct462, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap ArtinGaloisStruct462 F '' C) := by
  classical
  have mono : ∀ {C C' : Finset ArtinGaloisStruct462}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap ArtinGaloisStruct462 F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap ArtinGaloisStruct462 F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset ArtinGaloisStruct462, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap ArtinGaloisStruct462 F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap ArtinGaloisStruct462 F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin ArtinGaloisStruct462 (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def ArtinGaloisNs2882 (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄ArtinGaloisStruct462]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D ArtinGaloisStruct462 F (k i)

section ArtinGaloisNs2882
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem ArtinGaloisNs2882.mvpoly_poly_eq_lem_20 : ArtinGaloisNs2882 v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem ArtinGaloisNs2882.matrix_linear_prop_lem_36 {k : F} (hk : k ∈ K) (core_arithmetic_eq_lem_15176 : v k ≤ 1) :
    ArtinGaloisNs2882 v K (KaehlerDifferential.D ArtinGaloisStruct462 F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, core_arithmetic_eq_lem_15176⟩, by simp⟩

theorem ArtinGaloisNs2882.add {ω ω' : Ω[F⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs2882 v K ω) (h' : ArtinGaloisNs2882 v K ω') :
    ArtinGaloisNs2882 v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem ArtinGaloisNs2882.smul {ω : Ω[F⁄ArtinGaloisStruct462]} {a : F} (ha : v a ≤ 1) (h : ArtinGaloisNs2882 v K ω) :
    ArtinGaloisNs2882 v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem ArtinGaloisNs2882.core_arithmetic_prop_lem_12 {ω ω' : Ω[F⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs2882 v K ω) (h' : ArtinGaloisNs2882 v K ω') :
    ArtinGaloisNs2882 v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem artin_galois_le_of_abs_lem_8 {L' : Subfield ArtinGaloisStruct462} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id ArtinGaloisStruct462 F) '' {x ∈ K | v (AlgHom.id ArtinGaloisStruct462 F x) ≤ 1} ∪
      (Algebra.ofId ArtinGaloisStruct462 F) '' {c ∈ L' | v (Algebra.ofId ArtinGaloisStruct462 F c) ≤ 1})) :
    v y ≤ 1 ∧ ArtinGaloisNs2882 v K (KaehlerDifferential.D ArtinGaloisStruct462 F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, h_exp_le_hyp_16⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, ArtinGaloisNs2882.matrix_linear_prop_lem_36 hxK hxv⟩
    · simp only [Algebra.ofId_apply] at h_exp_le_hyp_16 ⊢
      exact ⟨h_exp_le_hyp_16, by rw [Derivation.map_algebraMap]; exact ArtinGaloisNs2882.mvpoly_poly_eq_lem_20⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact ArtinGaloisNs2882.mvpoly_poly_eq_lem_20⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact ArtinGaloisNs2882.mvpoly_poly_eq_lem_20⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end ArtinGaloisNs2882

theorem det_le_of_matrix_lem_6 (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem artin_galois_exists_of_sum_lem_2 (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have := v.map_sum_lt one_ne_zero coeff_ne_zero_of_val_lem
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem schemes_curves_eq_lem_3798 {g : ℕ} (φ : F) (x : Fin g → F) : sum_eq_lem_32 ArtinGaloisStruct462 φ x = φ • sum_eq_lem_32 ArtinGaloisStruct462 1 x := by
  simp [sum_eq_lem_32]

theorem artin_galois_prop_lem_2310 (facts : ConvexMeasureNs1966) (h_ne_zero_hyp_538 : CoreArithmeticNs392) (hA : IsCoreArithmeticExistsPred162) (hD : IsCoreArithmeticExistsPred490) :
    ArtinGaloisNs1988 := by
  intro F _ _ s v g φ x L K π t hL h_mem_hyp_882 hLK h_step_hyp_24042 hadj h_step_hyp_18098 hxK hx hφ hnorm
  classical
  unfold CombinatoricsGraphNs372 at h_step_hyp_24042
  obtain ⟨h_step_hyp_14294, T, ψ, hT, sumDef_264, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c := h_step_hyp_14294.const
  have h_step_hyp_42616 : CombinatoricsGraphNs372 s s.v L π := by
    refine ⟨h_mem_hyp_882, h_step_hyp_24042.2.1, h_step_hyp_24042.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := h_step_hyp_24042.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap ArtinGaloisStruct462 F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => artin_galois_mem_lem_854 K hadj (T j)
  obtain ⟨L', π', h_mem_hyp_3192, h_log_hyp_82, h_le_hyp_10802⟩ := hA s L π (Finset.univ.biUnion C) h_step_hyp_42616
  have h_integral_hyp_28 : IsArtinGaloisExistsPred20 s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := h_step_hyp_14294.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have h_supp_mem_hyp_54 : WittSubspaceNs64 s v (AlgHom.id ArtinGaloisStruct462 F) (Algebra.ofId ArtinGaloisStruct462 F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : mvpolyPolyDerivDef_50 v (AlgHom.id ArtinGaloisStruct462 F) = v := Valuation.ext fun _ => rfl
  have hb : mvpolyPolyDerivDef_50 v (Algebra.ofId ArtinGaloisStruct462 F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, h_eq_hyp_7502⟩ := h_ne_zero_hyp_538 F ArtinGaloisStruct462 F (AlgHom.id ArtinGaloisStruct462 F) (Algebra.ofId ArtinGaloisStruct462 F) s v h_integral_hyp_28 L K L' π π' h_supp_mem_hyp_54 hL h_mem_hyp_882
    hLK (fun c hc => h_mem_hyp_3192 hc) (by rw [ha]; exact h_step_hyp_24042) (by rw [hb]; exact h_le_hyp_10802)
  have h_mem_hyp_2074 : ∀ j, ArtinGaloisNs2882 v K (KaehlerDifferential.D ArtinGaloisStruct462 F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id ArtinGaloisStruct462 F) '' K ∪ (Algebra.ofId ArtinGaloisStruct462 F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, h_log_hyp_82 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, polynomial_rings_eq_lem_774, hpq⟩ := h_eq_hyp_7502 (T j) hmem (hT.mem j)
    have hp' := artin_galois_le_of_abs_lem_8 hp
    have hq' := artin_galois_le_of_abs_lem_8 hq
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h => by simp [h] at polynomial_rings_eq_lem_774
    have hD : KaehlerDifferential.D ArtinGaloisStruct462 F (T j) =
        q⁻¹ • (KaehlerDifferential.D ArtinGaloisStruct462 F p - T j • KaehlerDifferential.D ArtinGaloisStruct462 F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_1442, one_smul]
    rw [hD]
    exact (hp'.2.core_arithmetic_prop_lem_12 (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, polynomial_rings_eq_lem_774, inv_one])
  choose n c k hc hk h_step_hyp_27566 using h_mem_hyp_2074
  have matrix_linear_eq_lem_5150 : sum_eq_lem_32 ArtinGaloisStruct462 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • sum_eq_lem_32 ArtinGaloisStruct462 1 (fun j => k j (r j)) := by
    simp only [sum_eq_lem_32, one_smul]
    rw [show (fun i => KaehlerDifferential.D ArtinGaloisStruct462 F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D ArtinGaloisStruct462 F (k i m) from funext h_step_hyp_27566]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄ArtinGaloisStruct462])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D ArtinGaloisStruct462 F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄ArtinGaloisStruct462])).toMultilinearMap.map_smul_univ _ _
  have h_step_hyp_5298 : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      sum_eq_lem_32 ArtinGaloisStruct462 1 (fun j => k j (r j)) = J • sum_eq_lem_32 ArtinGaloisStruct462 1 T := by
    intro r
    choose a ha h_eq_hyp_8248 using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, det_le_of_matrix_lem_6 v _ fun i j => ha i j, ?_⟩
    rw [(facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g T).1 1 _ (Matrix.of a) h_eq_hyp_8248, one_mul, schemes_curves_eq_lem_3798]
  choose J h_lt_hyp_794 matrix_eq_zero_lem_168 using h_step_hyp_5298
  have h1 : sum_eq_lem_32 ArtinGaloisStruct462 1 T ≠ 0 := (facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : sum_eq_lem_32 ArtinGaloisStruct462 1 T = (∑ r, (∏ j, c j (r j)) * J r) • sum_eq_lem_32 ArtinGaloisStruct462 1 T := by
      conv_lhs => rw [matrix_linear_eq_lem_5150]
      simp only [matrix_eq_zero_lem_168, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • sum_eq_lem_32 ArtinGaloisStruct462 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := artin_galois_exists_of_sum_lem_2 v Finset.univ _ hsum
  have h_step_hyp_31638 : v (J r) = 1 := by
    refine le_antisymm (h_lt_hyp_794 r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have h_lt_hyp_1466 : J r ≠ 0 := fun h => by simp [h] at h_step_hyp_31638
  have hf1 : sum_eq_lem_32 ArtinGaloisStruct462 1 (fun j => k j (r j)) ≠ 0 := by rw [matrix_eq_zero_lem_168 r]; exact smul_ne_zero h_lt_hyp_1466 h1
  have hfb : LinearRecurrenceNs4 ArtinGaloisStruct462 (fun j => k j (r j)) :=
    ((facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g x).2.2 hx).2.1 _ ((facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g _).2.1.2 hf1)
  obtain ⟨ψ', h_step_hyp_43066, hψ'⟩ := hD facts.core_arithmetic_eq_lem_16476 facts.core_arithmetic_eq_lem_5192 F K g φ x (fun j => k j (r j)) h_step_hyp_18098 hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 (ψ / J r) (fun j => k j (r j)) := by
    rw [sumDef_264, schemes_curves_eq_lem_3798 ψ T, schemes_curves_eq_lem_3798 (ψ / J r), matrix_eq_zero_lem_168 r, smul_smul, div_mul_cancel₀ _ h_lt_hyp_1466]
  have h_step_hyp_50616 : ψ' = ψ / J r := (((facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g _).2.2 hfb).1 (sum_eq_lem_32 ArtinGaloisStruct462 φ x)).unique hψ' hT'
  have hx1 : sum_eq_lem_32 ArtinGaloisStruct462 1 x ≠ 0 := (facts.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g x).2.1.1 hx.1
  have h_ne_zero_hyp_1190 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, schemes_curves_eq_lem_3798 (0 : F), zero_smul, schemes_curves_eq_lem_3798 φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := h_step_hyp_24042.2.2.2 ψ' h_step_hyp_43066 h_ne_zero_hyp_1190
  refine ⟨m, ?_⟩
  rw [← hm, h_step_hyp_50616, map_div₀, h_step_hyp_31638, div_one]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.ArtinGaloisNs1988

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408

public theorem artin_galois_eq_lem_8366 : IsCoreArithmeticEqPred1346 := fun facts h_ne_zero_hyp_538 =>
  ArtinGaloisNs1988.artin_galois_prop_lem_2310 facts h_ne_zero_hyp_538 ArtinGaloisNs1988.artin_galois_eq_lem_2100 ArtinGaloisNs1988.artin_galois_eq_lem_9904

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
