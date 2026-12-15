import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

open Equiv Filter

private def combinatoricsGraphDef_628 (d : ℕ) : Subgroup (MulAut (CoreArithmeticNs212 d)) where
  carrier := {φ | φ (coreArithmeticDef_36 Finset.univ) = coreArithmeticDef_36 Finset.univ ∧ ∀ g, coreArithmeticDef_330 (φ g) = coreArithmeticDef_330 g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def CombinatoricsGraphStruct (d : ℕ) : Type :=
  {g : CoreArithmeticNs212 d // g ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ)}

private lemma combinatorics_graph_prop_lem_238 {d : ℕ} {φ : MulAut (CoreArithmeticNs212 d)} (hφ : φ ∈ combinatoricsGraphDef_628 d)
    {g : CoreArithmeticNs212 d} (hg : g ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (coreArithmeticDef_36 Finset.univ) = coreArithmeticDef_36 Finset.univ :=
    ((combinatoricsGraphDef_628 d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def combinatoricsGraphDef_194 (d : ℕ) : MulAction (combinatoricsGraphDef_628 d) (CombinatoricsGraphStruct d) where
  smul φ t := ⟨φ.1 t.1, combinatorics_graph_prop_lem_238 φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] combinatoricsGraphDef_194

private lemma combinatorics_graph_eq_lem_2822 {d : ℕ} (φ : combinatoricsGraphDef_628 d) (t : CombinatoricsGraphStruct d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma combinatorics_graph_prop_lem_510 {d : ℕ} {g : CoreArithmeticNs212 d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ)) :
    (coreArithmeticDef_36 Finset.univ) ^ k * g * (coreArithmeticDef_36 Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (coreArithmeticDef_36 (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (coreArithmeticDef_36 (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (coreArithmeticDef_36 Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def combinatoricsGraphDef_356 (d : ℕ) : Perm (CombinatoricsGraphStruct d) where
  toFun t := ⟨(coreArithmeticDef_36 Finset.univ)⁻¹ * t.1 * coreArithmeticDef_36 Finset.univ, by
    simpa using combinatorics_graph_prop_lem_510 (-1) t.2⟩
  invFun t := ⟨coreArithmeticDef_36 Finset.univ * t.1 * (coreArithmeticDef_36 Finset.univ)⁻¹, by
    simpa using combinatorics_graph_prop_lem_510 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def wittMatrixDef_8 (d : ℕ) (val_fld_4704 : IsCoreArithmeticNePred12) : CombinatoricsGraphStruct (d + 2) :=
  ⟨coreArithmeticDef_36 {0}, (val_fld_4704 (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def combinatoricsGraphDef_310 (d : ℕ) (val_fld_4704 : IsCoreArithmeticNePred12) (g : CoreArithmeticNs212 (d + 2)) : CombinatoricsGraphStruct (d + 2) :=
  if h : g ∈ Subgroup.zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ) then wittMatrixDef_8 d val_fld_4704 else ⟨g, h⟩

private lemma combinatorics_graph_prop_lem_1626 {d : ℕ} {val_fld_4704 : IsCoreArithmeticNePred12} {g : CoreArithmeticNs212 (d + 2)}
    (hg : g ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ)) : (combinatoricsGraphDef_310 d val_fld_4704 g).1 = g := by
  simp [combinatoricsGraphDef_310, hg]

private lemma combinatorics_graph_ne_lem_38 {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma combinatorics_graph_eq_lem_3832 {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem combinatorics_graph_eq_lem_2038 : IsCoreArithmeticEqPred896 := by
  intro hW hC val_fld_4704 hL hR d
  obtain ⟨c, hc, hcz, h_step_hyp_24750⟩ := hW (CoreArithmeticNs212 (d + 2)) coreArithmeticDef_330 (coreArithmeticDef_36 Finset.univ) (hC d)
  obtain ⟨lift, hmul, h_lin_indep_hyp_34, h_step_hyp_5720⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ combinatoricsGraphDef_628 (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using h_step_hyp_5720 π Finset.univ (by simp), h_lin_indep_hyp_34 π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      coreArithmeticDef_36 P ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (val_fld_4704 (d + 2) P).1 h₁ h₂
  have h_step_hyp_54076 : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (coreArithmeticDef_36 Pᶜ)⁻¹ * coreArithmeticDef_36 Finset.univ ∉ Subgroup.zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (coreArithmeticDef_36 (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := combinatoricsGraphDef_628 (d + 2)
    N := fun j => (N j).comap (combinatoricsGraphDef_628 (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := CombinatoricsGraphStruct (d + 2)
    c := c
    val_fld_2056 := hc
    matrix_eq_lem_1508 := fun g s t => h_step_hyp_24750 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := combinatoricsGraphDef_356 (d + 2)
    val_exists_lem_30 := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, combinatorics_graph_eq_lem_2822])
    prop_fld_238 := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => combinatoricsGraphDef_310 d val_fld_4704 (coreArithmeticDef_36 P)
    high := fun P => combinatoricsGraphDef_310 d val_fld_4704 ((coreArithmeticDef_36 Pᶜ)⁻¹ * coreArithmeticDef_36 Finset.univ)
    prop_fld_2290 := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (combinatorics_graph_ne_lem_38 h₂ π)
    change lift π (combinatoricsGraphDef_310 d val_fld_4704 (coreArithmeticDef_36 P)).1 = _
    rw [combinatorics_graph_prop_lem_1626 (hnp P h₁ h₂), combinatorics_graph_prop_lem_1626 hm, h_step_hyp_5720 π P hπ]
  · have hm := h_step_hyp_54076 _ (h₁.map) (combinatorics_graph_ne_lem_38 h₂ π)
    change lift π (combinatoricsGraphDef_310 d val_fld_4704 _).1 = _
    rw [combinatorics_graph_prop_lem_1626 (h_step_hyp_54076 P h₁ h₂), combinatorics_graph_prop_lem_1626 hm, map_mul, map_inv, (hfix π).1,
      combinatorics_graph_eq_lem_3832, h_step_hyp_5720 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (val_fld_4704 (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [combinatorics_graph_prop_lem_1626 (h_step_hyp_54076 P h₁ h₂), combinatorics_graph_prop_lem_1626 (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (val_fld_4704 (d + 2) P).2 h
    change _ = (coreArithmeticDef_36 Finset.univ)⁻¹ * (combinatoricsGraphDef_310 d val_fld_4704 (coreArithmeticDef_36 P)).1 * coreArithmeticDef_36 Finset.univ
    rw [combinatorics_graph_prop_lem_1626 (h_step_hyp_54076 P h₁ h₂), combinatorics_graph_prop_lem_1626 (hnp P h₁ h₂), hs]
    group

end Arithmetic2.MilnorWood.Order
