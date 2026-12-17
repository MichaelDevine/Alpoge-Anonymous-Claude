import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

open Equiv Filter

private def subgroupFinsetDef_10 (d : ℕ) : Subgroup (MulAut (aux_sym_348 d)) where
  carrier := {φ | φ (aux_sym_160 Finset.univ) = aux_sym_160 Finset.univ ∧ ∀ g, aux_decl_501 (φ g) = aux_decl_501 g}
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

private def subgroupFinsetDef_2 (d : ℕ) : Type :=
  {g : aux_sym_348 d // g ∉ Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ)}

private lemma subgroup_finset_lem {d : ℕ} {φ : MulAut (aux_sym_348 d)} (hφ : φ ∈ subgroupFinsetDef_10 d)
    {g : aux_sym_348 d} (hg : g ∉ Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (aux_sym_160 Finset.univ) = aux_sym_160 Finset.univ :=
    ((subgroupFinsetDef_10 d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def auxDef_3483 (d : ℕ) : MulAction (subgroupFinsetDef_10 d) (subgroupFinsetDef_2 d) where
  smul φ t := ⟨φ.1 t.1, subgroup_finset_lem φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] auxDef_3483

private lemma aux_eq_lem_7601 {d : ℕ} (φ : subgroupFinsetDef_10 d) (t : subgroupFinsetDef_2 d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma subgroup_finset_lem_2 {d : ℕ} {g : aux_sym_348 d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ)) :
    (aux_sym_160 Finset.univ) ^ k * g * (aux_sym_160 Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (aux_sym_160 (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (aux_sym_160 (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (aux_sym_160 Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def finsetDef_219 (d : ℕ) : Perm (subgroupFinsetDef_2 d) where
  toFun t := ⟨(aux_sym_160 Finset.univ)⁻¹ * t.1 * aux_sym_160 Finset.univ, by
    simpa using subgroup_finset_lem_2 (-1) t.2⟩
  invFun t := ⟨aux_sym_160 Finset.univ * t.1 * (aux_sym_160 Finset.univ)⁻¹, by
    simpa using subgroup_finset_lem_2 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def auxDef_2615 (d : ℕ) (aux_sym_7773 : subgroupFinsetDef_6) : subgroupFinsetDef_2 (d + 2) :=
  ⟨aux_sym_160 {0}, (aux_sym_7773 (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def subgroupFinsetDef_5 (d : ℕ) (aux_sym_7773 : subgroupFinsetDef_6) (g : aux_sym_348 (d + 2)) : subgroupFinsetDef_2 (d + 2) :=
  if h : g ∈ Subgroup.zpowers (aux_sym_160 (d := d + 2) Finset.univ) then auxDef_2615 d aux_sym_7773 else ⟨g, h⟩

private lemma eq_of_subgroup_finset_lem_2 {d : ℕ} {aux_sym_7773 : subgroupFinsetDef_6} {g : aux_sym_348 (d + 2)}
    (hg : g ∉ Subgroup.zpowers (aux_sym_160 (d := d + 2) Finset.univ)) : (subgroupFinsetDef_5 d aux_sym_7773 g).1 = g := by
  simp [subgroupFinsetDef_5, hg]

private lemma finset_ne_lem_6 {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma eq_of_finset_lem_256 {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem aux_lem_11264 : auxDef_4208 := by
  intro hW hC aux_sym_7773 hL hR d
  obtain ⟨c, hc, hcz, h_step_21904⟩ := hW (aux_sym_348 (d + 2)) aux_decl_501 (aux_sym_160 Finset.univ) (hC d)
  obtain ⟨lift, hmul, h_step_11964, h_step_5011⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ subgroupFinsetDef_10 (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using h_step_5011 π Finset.univ (by simp), h_step_11964 π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      aux_sym_160 P ∉ Subgroup.zpowers (aux_sym_160 (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (aux_sym_7773 (d + 2) P).1 h₁ h₂
  have h_step_47859 : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (aux_sym_160 Pᶜ)⁻¹ * aux_sym_160 Finset.univ ∉ Subgroup.zpowers (aux_sym_160 (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (aux_sym_160 (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := subgroupFinsetDef_10 (d + 2)
    N := fun j => (N j).comap (subgroupFinsetDef_10 (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := subgroupFinsetDef_2 (d + 2)
    c := c
    fld_912 := hc
    aux_sym_5559 := fun g s t => h_step_21904 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := finsetDef_219 (d + 2)
    aux_sym_2165 := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, aux_eq_lem_7601])
    fld_305 := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => subgroupFinsetDef_5 d aux_sym_7773 (aux_sym_160 P)
    high := fun P => subgroupFinsetDef_5 d aux_sym_7773 ((aux_sym_160 Pᶜ)⁻¹ * aux_sym_160 Finset.univ)
    aux_sym_10507 := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (finset_ne_lem_6 h₂ π)
    change lift π (subgroupFinsetDef_5 d aux_sym_7773 (aux_sym_160 P)).1 = _
    rw [eq_of_subgroup_finset_lem_2 (hnp P h₁ h₂), eq_of_subgroup_finset_lem_2 hm, h_step_5011 π P hπ]
  · have hm := h_step_47859 _ (h₁.map) (finset_ne_lem_6 h₂ π)
    change lift π (subgroupFinsetDef_5 d aux_sym_7773 _).1 = _
    rw [eq_of_subgroup_finset_lem_2 (h_step_47859 P h₁ h₂), eq_of_subgroup_finset_lem_2 hm, map_mul, map_inv, (hfix π).1,
      eq_of_finset_lem_256, h_step_5011 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (aux_sym_7773 (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [eq_of_subgroup_finset_lem_2 (h_step_47859 P h₁ h₂), eq_of_subgroup_finset_lem_2 (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (aux_sym_7773 (d + 2) P).2 h
    change _ = (aux_sym_160 Finset.univ)⁻¹ * (subgroupFinsetDef_5 d aux_sym_7773 (aux_sym_160 P)).1 * aux_sym_160 Finset.univ
    rw [eq_of_subgroup_finset_lem_2 (h_step_47859 P h₁ h₂), eq_of_subgroup_finset_lem_2 (hnp P h₁ h₂), hs]
    group

end aux_sym_5167.aux_sym_7962.Order
