module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Finset

namespace AuxNs4349

section Coeffs
variable {E M : Type} [CommRing E]

def mvpolySubringCoeffDef_3 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem of_mvpoly_lem_97 {g h : MvPolynomial M E} (hg : mvpolySubringCoeffDef_3 A g) (hh : mvpolySubringCoeffDef_3 A h) :
    mvpolySubringCoeffDef_3 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem of_mvpoly_lem {g h : MvPolynomial M E} (hg : mvpolySubringCoeffDef_3 A g) (hh : mvpolySubringCoeffDef_3 A h) :
    mvpolySubringCoeffDef_3 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem mvpoly_lem_6 {a : E} (ha : a ∈ A) : mvpolySubringCoeffDef_3 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem mvpoly_lem_185 : mvpolySubringCoeffDef_3 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact mvpoly_lem_6 A.one_mem

theorem mvpoly_lem_208 {g : MvPolynomial M E} (i : M) (hg : mvpolySubringCoeffDef_3 A g) :
    mvpolySubringCoeffDef_3 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem sum_mem_of_mvpoly_finset_lem_10 {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, mvpolySubringCoeffDef_3 A (g x)) : mvpolySubringCoeffDef_3 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem of_mvpoly_lem_27 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : mvpolySubringCoeffDef_3 A g) : mvpolySubringCoeffDef_3 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem of_mvpoly_lem_62 [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : mvpolySubringCoeffDef_3 A g) : mvpolySubringCoeffDef_3 A (mvpolyCoeffSumDef_23 D g) := by
  classical
  unfold mvpolyCoeffSumDef_23
  refine sum_mem_of_mvpoly_finset_lem_10 fun i _ => mvpoly_lem_208 i (sum_mem_of_mvpoly_finset_lem_10 fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem of_mvpoly_lem_314 {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, mvpolySubringCoeffDef_3 A g → mvpolySubringCoeffDef_3 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : mvpolySubringCoeffDef_3 A g) :
    mvpolySubringCoeffDef_3 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem power_series_coeff_of_mvpoly_lem_2 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, mvpolySubringCoeffDef_3 A g → mvpolySubringCoeffDef_3 A (δ g)) {f : MvPolynomial M E} (hf : mvpolySubringCoeffDef_3 A f) (m : ℕ) :
    mvpolySubringCoeffDef_3 A (PowerSeries.coeff m (aux_decl_96 δ f)) := by
  unfold aux_decl_96
  rw [PowerSeries.coeff_mk]
  exact of_mvpoly_lem_27 hq _
    (of_mvpoly_lem_314 (fun g hg => of_mvpoly_lem_97 (hδ g hg) (of_mvpoly_lem hf hg)) m mvpoly_lem_185)

theorem eq_zero_of_mvpoly_coeff_lem_2 [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : mvpolyCoeffSumDef_23 D g = 0 := by
  unfold mvpolyCoeffSumDef_23
  simp [h]

theorem mvpoly_sum_eq_lem_15 [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    mvpolyCoeffSumDef_23 D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold mvpolyCoeffSumDef_23
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section AuxStruct209
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type}
  [DecidableEq ι] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem aux_lem_19936 (j j' : 𝓑.AuxNs73) :
    Y.pd (.inl j') (Y.aux_sym_350 (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [AuxNs447.aux_sym_350, map_sub, Y.fld_897, Y.alg_hom_fld_35, P.fld_2950]
  split_ifs with h h' h'
  · rw [𝓑.fld_969, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem aux_eq_zero_lem_528 (j : 𝓑.AuxNs73) (l : ι) : Y.pd (.inl j) (Y.aux_sym_350 (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, AuxNs447.aux_sym_350, map_sub, Y.fld_897, Y.alg_hom_fld_35, P.fld_2950]
  simp

theorem mem_of_subalgebra_lem_8 (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem mvpoly_sum_lem_8 (𝒪 : AuxNs2209 Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.auxDef_2833 l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.aux_sym_308 l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    mvpolySubringCoeffDef_3 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0)) := by
  refine sum_mem_of_mvpoly_finset_lem_10 fun i _ => mvpoly_lem_208 i (mvpoly_lem_6 ?_)
  by_cases aux_sym_6589 : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := aux_sym_6589
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have aux_sym_8036 : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [AuxNs447.auxDef_2833, aux_sym_8036] using hreg (p i) 0 l
  · exact hoff _ _ _ aux_sym_6589

variable [CharZero k]

def derivationDef_51 (s : 𝓑.AuxNs73 → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem sum_eq_lem_38 (s : 𝓑.AuxNs73 → P.L) (g : Y.E) :
    derivationDef_51 Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [derivationDef_51, Algebra.smul_def]

theorem aux_mem_lem_857 (𝒪 : AuxNs2209 Y) (s : 𝓑.AuxNs73 → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    derivationDef_51 Y s a ∈ 𝒪.O l := by
  rw [sum_eq_lem_38]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.aux_sym_940 _ l a ha) _

theorem mvpoly_sum_eq_of_derivation_lem (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_51 Y (auxDef_189 P (p i)))) g) :
    Y.mvpolyPowerSeriesSumDef p = aux_decl_96 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0)) := by
  unfold AuxNs447.mvpolyPowerSeriesSumDef
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [sum_eq_lem_38]

theorem power_series_coeff_of_derivation_lem (𝒪 : AuxNs2209 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_51 Y (auxDef_189 P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : mvpolySubringCoeffDef_3 (𝒪.O l).toSubring f) (m : ℕ) :
    mvpolySubringCoeffDef_3 (𝒪.O l).toSubring (PowerSeries.coeff m (aux_decl_96 δ f)) :=
  power_series_coeff_of_mvpoly_lem_2 (fun q _ ha => mem_of_subalgebra_lem_8 Y _ q ha)
    (fun g hg => (hδ g).symm ▸ of_mvpoly_lem_62 (fun _ _ ha => aux_mem_lem_857 Y 𝒪 _ l ha) hg) hf m

theorem of_derivation_mvpoly_lem_2 (𝒪 : AuxNs2209 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_51 Y (auxDef_189 P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : mvpolySubringCoeffDef_3 (𝒪.O l).toSubring g) :
    mvpolySubringCoeffDef_3 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  of_mvpoly_lem_314
    (fun g hg => (hδ g).symm ▸ of_mvpoly_lem_62 (fun _ _ ha => aux_mem_lem_857 Y 𝒪 _ l ha) hg) m hg

theorem mvpoly_power_series_mem_of_derivation_lem (hT : aux_decl_606) (𝒪 : AuxNs2209 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_51 Y (auxDef_189 P (p i)))) g)
    (hq : ∀ l j, Y.aux_sym_308 l 0 + auxDef_189 P l j • (Y.aux_sym_350 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.AuxNs73) (m : ℕ) (β : M →₀ ℕ) :
    Y.aux_sym_350 (.inl j) * (PowerSeries.coeff m
      (aux_decl_96 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.aux_sym_350 (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(auxDef_189 P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.fld_1275 _
  have h_step_1962 : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, mvpoly_sum_eq_lem_15 (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, sum_eq_lem_38]
    congr 2
    simp only [z, aux_lem_19936, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0 + auxDef_189 P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : mvpolySubringCoeffDef_3 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact sum_mem_of_mvpoly_finset_lem_10 fun i _ => mvpoly_lem_208 i (mvpoly_lem_6 (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine sum_mem_of_mvpoly_finset_lem_10 (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 h_step_1962]
  exact of_mvpoly_lem (of_mvpoly_lem_27 (fun q _ ha => mem_of_subalgebra_lem_8 Y _ q ha) _
    (of_derivation_mvpoly_lem_2 Y 𝒪 p hδ _ _ (mvpoly_lem_6 (𝒪.aux_sym_5673 _))))
    (power_series_coeff_of_derivation_lem Y 𝒪 p hδ _ hA _)

theorem aux_sym_4632 (hT : aux_decl_606) (𝒪 : AuxNs2209 Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_51 Y (auxDef_189 P (p i)))) g)
    (hreg : ∀ l n i, Y.auxDef_2833 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      aux_decl_96 δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.aux_sym_308 (p l) 0)) =
        powerSeriesDef_32 (MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_350 (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.aux_sym_350 (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.aux_sym_308 (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.auxDef_2833 (p l) 0 (p i)) := by
    simp only [f, AuxNs447.auxDef_2833, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine eq_zero_of_mvpoly_coeff_lem_2 fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [sum_eq_lem_38]
      simp [w, aux_eq_zero_lem_528]
    · exact map_zero _
  refine ⟨aux_decl_96 δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine power_series_coeff_of_derivation_lem Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact sum_mem_of_mvpoly_finset_lem_10 fun l _ => mvpoly_lem_208 l (mvpoly_lem_6 (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end AuxStruct209

end AuxNs4349

open AuxNs4349 in
theorem aux_lem_15883 : AuxNs4349 := by
  intro hT hP h_step_40482 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := h_step_40482 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => derivationDef_51 Y (auxDef_189 P (p i))).1
  rw [mvpoly_sum_eq_of_derivation_lem Y p hδ]
  exact ⟨fun m β v hj hi => power_series_coeff_of_derivation_lem Y 𝒪 p hδ v (mvpoly_sum_lem_8 Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => mvpoly_power_series_mem_of_derivation_lem Y hT 𝒪 p hδ hq j m β, aux_sym_4632 Y hT 𝒪 p hδ hreg⟩

end AuxNs3019.AuxNs6255
