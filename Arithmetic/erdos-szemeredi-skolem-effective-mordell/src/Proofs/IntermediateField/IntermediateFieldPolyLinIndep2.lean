module
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomNeZero
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly33
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open IntermediateField Polynomial

namespace AuxNs4365

theorem aux_lem_24034 (h₁ : linIndepAlgHomSumDef) (h₂ : AuxNs3695) : AuxNs4365 := by
  intro k F E Ω _ _ _ _ _ _ _ _ _ _ a g T hsep hind n x hx
  haveI := hsep
  set K₀ : IntermediateField k F := adjoin k (Set.range T) with hK₀
  set t : Fin g → Ω := a ∘ T with ht
  set K : IntermediateField k Ω := adjoin k (Set.range t) with hK
  have aux_sym_5060 : K₀.map a = K := by
    rw [hK₀, hK, IntermediateField.adjoin_map, ← Set.range_comp]
  let ψ : K₀ ≃ₐ[k] K := (IntermediateField.equivMap K₀ a).trans (IntermediateField.equivOfEq aux_sym_5060)
  have hψ : ∀ y : K₀, ((ψ y : K) : Ω) = a y := fun y => rfl
  have hint : ∀ y : F, IsIntegral K₀ y := Algebra.IsSeparable.isIntegral K₀
  let F' : IntermediateField K₀ F := adjoin K₀ (Set.range x)
  haveI : FiniteDimensional K₀ F' := IntermediateField.finiteDimensional_adjoin (fun y _ => hint y)
  haveI : Algebra.IsSeparable K₀ F' := Algebra.isSeparable_tower_bot_of_isSeparable K₀ F' F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ F'
  set θ : F := (α : F) with h_step_34178
  have h_step_15263 : ∀ i, x i ∈ K₀⟮θ⟯ := by
    intro i
    have h1 : x i ∈ F' := IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩
    have h2 : (⟨x i, h1⟩ : F') ∈ K₀⟮α⟯ := by rw [hα]; trivial
    have h3 : (K₀⟮α⟯).map F'.val = K₀⟮θ⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← h3, ← SetLike.mem_coe, IntermediateField.coe_map]
    exact ⟨_, h2, rfl⟩
  have hθ : IsIntegral K₀ θ := hint θ
  let pb := IntermediateField.adjoin.powerBasis hθ
  have hdim : pb.dim = (minpoly K₀ θ).natDegree := IntermediateField.adjoin.powerBasis_dim hθ
  let rep : Fin n → Fin pb.dim → K₀ := fun i => pb.basis.repr ⟨x i, h_step_15263 i⟩
  have aux_sym_4200 : ∀ i, x i = ∑ j, (rep i j : F) * θ ^ (j : ℕ) := by
    intro i
    have := congrArg (fun y : K₀⟮θ⟯ => (y : F)) (pb.basis.sum_repr ⟨x i, h_step_15263 i⟩)
    simp only [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen, IntermediateField.coe_sum,
      IntermediateField.coe_smul, IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at this
    exact this.symm
  have h_step_11786 : ∀ i, a (x i) = ∑ j, a (rep i j : F) * a θ ^ (j : ℕ) := by
    intro i; rw [aux_sym_4200 i]; simp only [map_sum, map_mul, map_pow]
  have h_step_4225 : ∀ y : Ω, y ∈ K → y ∈ adjoin E (Set.range t) := by
    intro y hy
    have : K ≤ (adjoin E (Set.range t)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => IntermediateField.subset_adjoin E _ hz)
    exact this hy
  let M : IntermediateField K Ω :=
    (adjoin E (Set.range t)).toSubfield.toIntermediateField (fun y => h_step_4225 _ y.2)
  have h_step_47145 : ∀ p : K₀[X], aeval (a θ) (p.map (ψ : K₀ →+* K)) = a (aeval θ p) := by
    intro p
    have hc : (algebraMap K Ω).comp (ψ : K₀ →+* K) = (a : F →+* Ω).comp (algebraMap K₀ F) := by
      ext y; exact hψ y
    rw [aeval_def, aeval_def, eval₂_map, hc]
    exact (Polynomial.hom_eval₂ p (algebraMap K₀ F) (a : F →+* Ω) θ).symm
  have hf₀ : (minpoly K₀ θ).Monic := minpoly.monic hθ
  have aux_sym_5102 : aeval (a θ) ((minpoly K₀ θ).map (ψ : K₀ →+* K)) = 0 := by
    rw [h_step_47145, minpoly.aeval, map_zero]
  have h_step_24071 : IsIntegral K (a θ) := ⟨_, hf₀.map _, by rwa [aeval_def] at aux_sym_5102⟩
  have h_step_6498 : IsIntegral M (a θ) := h_step_24071.tower_top
  have hdvd : minpoly M (a θ) ∣ ((minpoly K₀ θ).map (ψ : K₀ →+* K)).map (algebraMap K M) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap, aux_sym_5102]
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map M (hf₀.map _) (minpoly.monic h_step_6498) hdvd
  have h_step_4413 : minpoly M (a θ) ∈ Polynomial.lifts (algebraMap K M) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift ⊢
    intro m
    obtain ⟨y, hy⟩ := hlift m
    have h_step_6147 : IsIntegral K ((y : M) : Ω) := (y.2).map (IsScalarTower.toAlgHom K M Ω)
    have h_step_15471 : ((y : M) : Ω) ∈ K := h₂ k E Ω g t hind _ (y : M).2 h_step_6147
    exact ⟨⟨_, h_step_15471⟩, by rw [← hy]; rfl⟩
  obtain ⟨q, h_step_8780, h_step_32603, h_step_20772⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic h_step_4413 (minpoly.monic h_step_6498)
  have aux_sym_2439 : aeval (a θ) q = 0 := by
    rw [← aeval_map_algebraMap M, h_step_8780, minpoly.aeval]
  have h_step_5571 : (q.map (ψ.symm : K →+* K₀)).map (ψ : K₀ →+* K) = q := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext y; simp
  have h_step_43873 : aeval θ (q.map (ψ.symm : K →+* K₀)) = 0 := by
    have h := h_step_47145 (q.map (ψ.symm : K →+* K₀))
    rw [h_step_5571, aux_sym_2439] at h
    exact (a : F →+* Ω).injective (by simpa using h.symm)
  have h_step_2538 : q.map (ψ.symm : K →+* K₀) ≠ 0 := (h_step_20772.map _).ne_zero
  have aux_sym_8921 : pb.dim ≤ (minpoly M (a θ)).natDegree := by
    rw [hdim, ← h_step_32603]
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K₀ θ h_step_2538 h_step_43873)
    rwa [Polynomial.natDegree_map] at this
  have aux_sym_5406 : LinearIndependent M (fun j : Fin pb.dim => a θ ^ (j : ℕ)) :=
    (linearIndependent_pow (K := M) (a θ)).comp (Fin.castLE aux_sym_8921) (Fin.castLE_injective aux_sym_8921)
  have hc : ∀ i j, a (rep i j : F) ∈ K := fun i j => by
    rw [← aux_sym_5060, ← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, (rep i j).2, rfl⟩
  have aux_sym_8385 : LinearIndependent k (fun i j => a (rep i j : F)) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro l hl
    apply hx l
    apply (a : F →+* Ω).injective
    have hj : ∀ j, ∑ i, l i • a (rep i j : F) = 0 := fun j => by
      simpa using congrFun hl j
    rw [map_zero]
    change a (∑ i, l i • x i) = 0
    simp only [map_sum, map_smul, h_step_11786, Finset.smul_sum, ← smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hj, zero_mul, Finset.sum_const_zero]
  rw [Fintype.linearIndependent_iff]
  intro e he
  have hmem : ∀ j, ∑ i, algebraMap E Ω (e i) * a (rep i j : F) ∈ M := fun j =>
    (adjoin E (Set.range t)).sum_mem fun i _ =>
      (adjoin E (Set.range t)).mul_mem ((adjoin E (Set.range t)).algebraMap_mem _) (h_step_4225 _ (hc i j))
  have aux_sym_6647 := Fintype.linearIndependent_iff.mp aux_sym_5406 (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    change ∑ j, (∑ i, algebraMap E Ω (e i) * a (rep i j : F)) * a θ ^ (j : ℕ) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← h_step_11786]
    simpa [Algebra.smul_def] using he)
  have he0 := h₁ k E Ω g t hind n pb.dim _ hc aux_sym_8385 e (fun j => by
    simpa using congrArg (fun m : M => (m : Ω)) (aux_sym_6647 j))
  intro i
  rw [he0]
  rfl

end AuxNs4365

public theorem aux_lem_30229 : auxDef_4021 := fun _ =>
  AuxNs4365.aux_lem_24034 AuxNs4365.aux_lem_24074
    AuxNs4365.aux_lem_2278

end aux_sym_5167.aux_sym_6953.AuxNs4104
