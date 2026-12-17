import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

namespace AuxNs6834

open Module AuxNs6291
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def finsetCardDef_13 (d : Finset (AuxNs5020 Ω F ρ)) : Fin (aux_sym_4847 d).card → Fin ρ → Ω := fun j => ((aux_sym_4847 d).equivFin.symm j : Fin ρ → Ω)

theorem mem_of_finset_card_lem (d : Finset (AuxNs5020 Ω F ρ)) (j : Fin (aux_sym_4847 d).card) : finsetCardDef_13 d j ∈ (aux_sym_4847 d : Set (Fin ρ → Ω)) :=
  ((aux_sym_4847 d).equivFin.symm j).2

theorem eq_of_finset_lem_122 (d : Finset (AuxNs5020 Ω F ρ)) : Set.range (finsetCardDef_13 d) = (aux_sym_4847 d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact mem_of_finset_card_lem d j
  · intro aux_sym_6589
    exact ⟨(aux_sym_4847 d).equivFin ⟨v, aux_sym_6589⟩, by simp [finsetCardDef_13]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def aux_sym_109 (d : Finset (AuxNs5020 Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem aux_eq_lem_200 (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_eq_lem_864 (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem aux_lem_165 (b : Valuation Ω ℝ≥0) {d : Finset (AuxNs5020 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem of_valuation_nnreal_lem_7 (b : Valuation Ω ℝ≥0) {d : Finset (AuxNs5020 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    AuxNs420 b (aux_sym_109 (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := aux_lem_165 b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [sum_eq_lem_864]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [sum_eq_lem_864, aux_sym_109, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem aux_lem_19394 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {d : Finset (AuxNs5020 Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    AuxNs1126 (fun b : aux_sym_3292 L t => aux_sym_109 (n := n) d b.1) ⊤ := by
  refine ⟨fun b => of_valuation_nnreal_lem_7 b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := aux_sym_6281.level AuxNs345.aux_decl_417 (d.image AuxNs5020.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, aux_eq_lem_200 a⟩
  · intro γ b b' hm a
    simp only [aux_eq_lem_200, aux_sym_109]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine aux_lem_21580 (aux_lem_15195 aux_sym_6281 (d.image AuxNs5020.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, aux_sym_8999⟩ := aux_lem_165 b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 aux_sym_8999
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [aux_eq_lem_200, aux_sym_109, h1, one_mul]

theorem aux_le_lem_3150 {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : aux_decl_310 ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end AuxNs6834

open AuxNs6291 AuxNs6834 in
theorem aux_sym_2088 : auxDef_12325 := by
  intro k
  unfold AuxNs6834 AuxNs36.auxDef_1818
  intro L Ω _ _ _ t hb F ρ d hc hs
  have aux_sym_6281 := k.aux_sym_5298 hb
  set f := Fintype.linearCombination Ω (finsetCardDef_13 d) with hf
  have hr : (⊤ : Submodule Ω (Fin (aux_sym_4847 d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, eq_of_finset_lem_122, hs]
  have hμ : AuxNs1126 (fun b : aux_sym_3292 L t => aux_sym_109 (n := (aux_sym_4847 d).card) d b.1) ⊤ := aux_lem_19394 aux_sym_6281 hc
  have hq := ((k.fld_761.degree L Ω t hb (Fin (aux_sym_4847 d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).aux_sym_8109 _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => aux_decl_310 (aux_sym_109 d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : aux_decl_310 (aux_sym_109 d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.fld_761.norm Ω _ (Fin ρ → Ω) b.1).linear_map_nnreal_fld_2 (aux_sym_109 d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, aux_sym_109]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have aux_sym_6589 : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • finsetCardDef_13 d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [aux_sym_6589]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_of_finset_card_lem d j))
  · intro h
    obtain ⟨i, hi, he, aux_sym_8999⟩ := aux_lem_165 b.1 hc
    have hm := h i hi
    rw [← eq_of_finset_lem_122, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have aux_sym_8343 : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ aux_sym_8999, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_8999
    rw [← aux_sym_8343]
    refine (aux_le_lem_3150 _ f _).trans ?_
    rw [aux_sym_109, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end aux_sym_5167.AuxNs6225.AuxNs18
