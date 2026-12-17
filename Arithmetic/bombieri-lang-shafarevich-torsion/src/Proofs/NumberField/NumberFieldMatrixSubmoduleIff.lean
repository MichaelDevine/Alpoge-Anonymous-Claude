module
public import Proofs.NumberField.NumberFieldDerivationKaehlerMem
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq2
public import Proofs.NumberField.NumberFieldValuationIdeal2
public import Proofs.NumberField.NumberFieldValuationKaehler

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open NumberField IsDedekindDomain AuxNs4886 Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace AuxNs4218

theorem aux_sym_1122 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (AuxNs6285.aux_sym_1532 O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have h_step_46657 : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, h_step_46657, map_mul] at hxy
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      rw [hp, hp, not_lt, not_lt] at aux_sym_8036
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) aux_sym_8036.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) aux_sym_8036.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have aux_sym_8036 : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have aux_sym_6653 : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have aux_sym_1538 : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => aux_sym_6653 ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, aux_sym_1538, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, aux_sym_8036⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine AuxNs4886.AuxNs3081.aux_lem_32455 L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem alg_hom_of_number_field_ring_hom_lem (hF : AuxStruct299) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra aux_sym_7787 F] (a : L →+* aux_sym_7787) (ψ : K →+* F) (aux_sym_446 : AuxNs3603 a ψ) {g : ℕ} (m : AuxNs1953 L K g)
    (n : ℕ) (hn : ∀ s : aux_sym_3292, s.v n * valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : IsSmoothPlaceInternal L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    RegularOnInternal L (O : Set K) (algebraMap L K (n : L) • m.kaehlerAlgHomCoeffDef L K) := by
  obtain ⟨hxb, -⟩ := (hF.aux_sym_6498 L K g).1 m
  obtain ⟨T, hT⟩ := AuxNs6285.aux_lem_26967 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have h_step_44532 : AuxNs146 L T := ((hF.aux_sym_7109 L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨h_step_36782, h_step_45523, -⟩ := ((hF.aux_sym_7109 L K g T).2.2 h_step_44532).1 (m.kaehlerAlgHomCoeffDef L K)
  obtain ⟨s, hs⟩ := (hF.aux_sym_9273 L a).1 w
  obtain ⟨v, hvp, hvf, h_step_43541⟩ := hF.aux_sym_2438 L K F a ψ aux_sym_446 g s w O T hs hT h_step_44532
  have aux_sym_4336 : m.kaehlerAlgHomCoeffDef L K = aux_sym_198 L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [AuxNs1953.kaehlerAlgHomCoeffDef, aux_sym_198]
  have hrel := (hF.aux_sym_2426 L K aux_sym_7787 F a ψ g 2 ![(m.coeff : K), -h_step_36782] ![fun j => (m.coord j : K), T] aux_sym_446.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← aux_sym_4336, h_step_45523]
    simp [aux_sym_198, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have h_step_45672 : aux_sym_198 aux_sym_7787 (ψ m.coeff) (fun j => ψ (m.coord j)) = aux_sym_198 aux_sym_7787 (ψ h_step_36782) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [aux_sym_198, neg_smul, sub_eq_add_neg]
  have hnorm : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ h_step_36782)) :=
    ⟨hvp, ψ ∘ T, ψ h_step_36782, hvf, h_step_45672, rfl⟩
  have hle : ((v (ψ h_step_36782) : ℝ≥0) : ℝ≥0∞) ≤ valuationEnnrealNnrealDef s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold valuationEnnrealNnrealDef
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ h_step_36782)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ h_step_36782) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * h_step_36782)) ≤ 1 := by
    have h_step_27243 : ψ (algebraMap L K (n : L)) = algebraMap aux_sym_7787 F (n : aux_sym_7787) := by simp
    rw [map_mul, h_step_27243, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * h_step_36782 ∈ O := (h_step_43541 _).2 hv1
  rw [h_step_45523, aux_sym_198, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * h_step_36782], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem aux_lem_4640 {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOnInternal L (O : Set K) ω) : RegularOnInternal L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem aux_lem_9110 (hgen : algHomSubalgebraCoeffDef_2) : auxDef_8377 := by
  intro hF h_step_42370 L K F _ _ _ _ _ _ a ψ aux_sym_446 g m hcov
  have h_step_41060 := fun O hO hc => hgen hF L K F a ψ aux_sym_446 g m O hcov hO hc
  by_cases hs : Nonempty aux_sym_3292
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (h_step_42370 F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases aux_sym_1122 O hO.1 with hc | ⟨w, hw⟩
    · exact aux_lem_4640 (hc n) (h_step_41060 O hO hc)
    · exact alg_hom_of_number_field_ring_hom_lem hF a ψ aux_sym_446 m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases aux_sym_1122 O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact h_step_41060 O hO hc
    · exact absurd ⟨((hF.aux_sym_9273 L a).1 w).choose⟩ hs

end AuxNs4218

public theorem aux_lem_2251 : auxDef_8377 :=
  AuxNs4218.aux_lem_9110 AuxNs4218.aux_lem_11477

end aux_sym_5167.aux_sym_6953.AuxNs4104
