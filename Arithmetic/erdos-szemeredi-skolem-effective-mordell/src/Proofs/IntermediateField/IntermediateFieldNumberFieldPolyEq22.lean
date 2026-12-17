module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs5

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type} {η : Frame F K}
  {k m n D : ℕ} {g : Fin m → K}

namespace Frame

omit [NumberField F] in
theorem sum_eq_lem_301 (hg : ∀ a, η.AuxNs19 (η.triv k (g a))) {ι : Type*} [Fintype ι] {u : ι → K}
    (hu : ∀ b, η.AuxNs19 (η.triv k (u b))) (x : ι → F) (γ : Fin m → ℕ) (i : ℕ) :
    η.auxDef_6991 k g γ i (∑ b, x b • u b) = ∑ b, x b * η.auxDef_6991 k g γ i (u b) := by
  have hP : η.AuxNs19 (∏ a, η.triv k (g a) ^ γ a) := IsIntegral.prod _ fun a _ => IsIntegral.pow (hg a) _
  simp only [auxDef_6991, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  rw [sum_eq_of_finset_lem_60 _ _ fun b _ => IsIntegral.mul (hu b) hP, finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]

omit [NumberField F] in
theorem eq_zero_of_sum_lem_6 (hg : ∀ a, η.AuxNs314 D (η.triv k (g a))) {s : K}
    (hs : η.AuxNs314 D (η.triv k s)) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) {i : ℕ} (hi : n * D < i) :
    η.auxDef_6991 k g γ i s = 0 := by
  have hb := (hs.mul (sum_prod_lem_13 hg γ)).poly_le_lem_68
  refine coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_le_of_lt ?_ hi))
  calc D + (∑ a, γ a) * D = (∑ a, γ a + 1) * D := by ring
    _ ≤ n * D := by gcongr; exact hγ

omit [NumberField F] in
theorem coeff_sum_eq_lem_36 (hg : ∀ a, η.AuxNs19 (η.triv k (g a))) {s : K}
    (hs : η.AuxNs19 (η.triv k s)) (x : Fin m → F) (j i : ℕ) :
    ∃ γ : (Fin j → Fin m) → Fin m → ℕ, (∀ τ, ∑ a, γ τ a = j) ∧
      (η.polyTraceDef (η.triv k s * η.triv k (∑ a, x a • g a) ^ j)).coeff i =
        ∑ τ : Fin j → Fin m, (∏ r, x (τ r)) * η.auxDef_6991 k g (γ τ) i s := by
  refine ⟨fun τ a => (Finset.univ.filter fun r => τ r = a).card, fun τ => ?_, ?_⟩
  · rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · simp only [map_sum, map_smul]
    rw [finset_card_eq_lem_40 x hg hs j, finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul, auxDef_6991]

theorem eq_zero_of_submodule_sum_lem (hn : η.aux_sym_327 ≤ n) (hg : ∀ a, η.AuxNs314 D (η.triv k (g a))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range g))
    (h : ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D, η.auxDef_6991 k g γ i s = 0) : s = 0 := by
  have hb : η.AuxNs314 D (η.triv k s) := of_submodule_lem hg hs
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hs
  refine η.aux_injective_lem_157 k ((AuxNs19.aux_eq_zero_lem_1738 hb.1 fun j hj => ?_).trans (map_zero _).symm)
  ext i
  obtain ⟨γ, hγ, he⟩ := coeff_sum_eq_lem_36 (fun a => (hg a).1) hb.1 x j i
  rw [hx] at he
  rw [pow_succ', he, coeff_zero]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hτ : ∑ a, γ τ a < n := by rw [hγ τ]; exact hj.trans_le hn
  rcases le_or_gt i (n * D) with hi | hi
  · rw [h _ hτ i hi, mul_zero]
  · rw [eq_zero_of_sum_lem_6 hg hb hτ hi, mul_zero]

def sumDef_225 (m n D : ℕ) : Type := {p : (Fin m → ℕ) × ℕ // ∑ a, p.1 a < n ∧ p.2 ≤ n * D}

instance : Finite (sumDef_225 m n D) := by
  refine Finite.of_injective (β := (Fin m → Fin n) × Fin (n * D + 1))
    (fun p => (fun a => ⟨p.1.1 a, lt_of_le_of_lt
      (Finset.single_le_sum (fun b _ => Nat.zero_le (p.1.1 b)) (Finset.mem_univ a)) p.2.1⟩,
      ⟨p.1.2, Nat.lt_succ_of_le p.2.2⟩)) ?_
  intro p q hpq
  simp only [Prod.mk.injEq, funext_iff, Fin.mk.injEq] at hpq
  exact Subtype.ext (Prod.ext (funext hpq.1) hpq.2)

theorem matrix_lin_indep_of_submodule_lem (hn : η.aux_sym_327 ≤ n) (hg : ∀ a, η.AuxNs314 D (η.triv k (g a)))
    {f : Fin m → K} (hf : LinearIndependent F f) (hfg : ∀ b, f b ∈ Submodule.span F (Set.range g)) :
    LinearIndependent F
      (Matrix.of fun (p : sumDef_225 m n D) b => η.auxDef_6991 k g p.1.1 p.1.2 (f b)).col := by
  have hu : ∀ b, η.AuxNs19 (η.triv k (f b)) := fun b => (of_submodule_lem hg (hfg b)).1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.1 hf c (eq_zero_of_submodule_sum_lem hn hg
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hfg b)) fun γ hγ i hi => ?_)
  have h := congr_arg (LinearMap.proj (R := F) (φ := fun _ : sumDef_225 m n D => F) ⟨(γ, i), hγ, hi⟩) hc
  rw [map_sum, map_zero] at h
  rw [sum_eq_lem_301 (fun a => (hg a).1) hu]
  exact h

end Frame

end aux_sym_5167.aux_sym_3096
