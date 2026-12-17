module
public import Proofs.NumberField.NumberFieldRingHomAlgHomEq3
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom9
public import Proofs.NumberField.NumberFieldLinearMapIdealEq
public import Proofs.Derivation.DerivationMatrixDetEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 AuxNs1241

public theorem aux_lem_33296 : AuxStruct341 → AuxNs4363 → AuxNs1781 → ringHomAlgHomComplexDef_25 → AuxNs123 := by
  intro k h_step_10585 hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := aux_sym_4392 k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap aux_sym_7787 Ω).comp (algebraMap K aux_sym_7787)) =
        (algebraMap aux_sym_7787 Ω').comp (algebraMap K aux_sym_7787) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ χ
      ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.schemeRingHomDef_20 (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.aux_sym_2087 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).1 χ ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 P χ hP).1).unique this hP
    have := ((k.aux_sym_2087 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 P χ hP).1
  have hχ' := ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ χ hχ
  obtain ⟨b', hb', h_step_42149⟩ := hX K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ hψ χ' hχ'
  have hdis : AuxNs412 b b' := by
    refine of_complex_lem_62 k.aux_sym_6231 hreg.1 b b' ?_
    have := of_intermediate_field_ring_hom_lem (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (h_step_42149 e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, aux_sym_8200, h₁, h₂, h₃, aux_sym_4336⟩ := aux_sym_352 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.aux_sym_8998 F F).2 ℂ b b').2.2 Φ i₁ i₂ aux_sym_8200 hdis
  have htop := (((k.aux_sym_8998 F F).2 Φ i₁ i₂).2.1.1 aux_sym_8200).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[aux_sym_7787] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[aux_sym_7787] ℂ => f (ψ y)) hl₂
  have push := ((k.aux_sym_2087 K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.schemeRingHomDef_20 (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).1 χ hχ).unique this hP
  have e₂ : A.schemeRingHomDef_20 (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.aux_sym_2087 K ℂ A (aux_sym_363 K)).1 χ' hχ').unique this hR
  have aux_sym_2202 := push _ _ h₃
  rw [map_add, e₁, e₂] at aux_sym_2202
  have hsub : IntermediateField.adjoin aux_sym_7787 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin aux_sym_7787 (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (h_step_42149 z)
  refine ⟨_, aux_sym_2202, fun y => hsub (aux_mem_lem_1837 i₁ i₂ l htop _), fun D hD => ?_⟩
  have h_step_5858 : AlgebraicIndependent aux_sym_7787 (χ' ∘ fun j => (m.coord j : A.auxDef_212)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (h_step_10585 (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (intermediate_field_complex_lem_2 h_step_5858)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have h_step_12634 : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap aux_sym_7787 Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap aux_sym_7787 Φ c) = algebraMap aux_sym_7787 ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have h_step_22745 : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), aux_sym_198 aux_sym_7787 φ₁ x₁ = aux_sym_198 aux_sym_7787 φ' x' →
      aux_sym_42 φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = aux_sym_42 φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV aux_sym_7787 Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 h_step_12634).1 φ' x'
  have aux_sym_8036 : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : aux_sym_42 (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        aux_sym_42 (m.coeff : A.auxDef_212) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    of_derivation_lem_118 _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, aux_sym_42 (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * aux_sym_42 f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => of_derivation_lem_118 _ _ _ _ _ _ _ hz hz'
  have v₁ : aux_sym_42 (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      aux_sym_42 (m.coeff : A.auxDef_212) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases aux_sym_4336 with h | h
  · left
    have := e₁.symm.trans ((h_step_22745 _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ aux_sym_8036 this
  · right
    have h' : auxDef_13617 μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = aux_sym_198 aux_sym_7787
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [auxDef_13617, aux_sym_198, neg_mul, neg_smul]
    have := e₁.symm.trans ((h_step_22745 _ _ _ _ h').trans (e₂ _))
    have v₂ : aux_sym_42 (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -aux_sym_42 (m.coeff : A.auxDef_212) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [aux_sym_42, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ aux_sym_8036 this

end aux_sym_5167.aux_sym_6953.AuxNs108
