import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.IntermediateField.IntermediateFieldValuationDerivation13
import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2027
open IntermediateField Set Filter GT
open aux_sym_9017.AuxNs572 (aux_decl_33 aux_decl_19)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (aux_sym_7649 : auxDef_12162) (aux_sym_7269 : auxDef_10264) (aux_sym_6495 : auxDef_2625) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : AuxNs15 k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : auxDef_13048 F L) : auxDef_13048 k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := aux_decl_33 f
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 F L g.1 t _ (aux_decl_19 (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (aux_sym_7269 F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := aux_sym_168 k h
  refine aux_sym_6495 k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨aux_sym_9430 g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, aux_sym_7916 o.2⟩

theorem of_alg_hom_lem_33 (aux_sym_7649 : auxDef_12162) (aux_sym_7269 : auxDef_10264) (aux_sym_6495 : auxDef_2625) (aux_sym_4972 : auxDef_13854) (j : K →ₐ[k] L) (aux_sym_5389 : AuxNs15 k F) (f : AuxNs15 k K) (fr : aux_sym_311 F j) (g : auxDef_13048 F L) : auxDef_13048 k K := by
  obtain ⟨t, b⟩ := aux_decl_33 aux_sym_5389
  obtain ⟨F₁, n, s, s1, s2, _⟩ := aux_sym_138 aux_sym_5389 b
  obtain ⟨u, c⟩ := aux_decl_33 f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := aux_sym_60 j c (aux_decl_19 fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact aux_sym_4972 k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) aux_sym_7649 aux_sym_7269 aux_sym_6495 (of_alg_hom_lem_213 a2 f) h (fr.2.trans a3.symm) g)

theorem aux_lem_18340 : aux_sym_9017.auxDef_2292 := by
  intro model cert aux_sym_7649 aux_sym_7269 aux_sym_6495 aux_sym_4972 k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := aux_decl_33 f
  have y := aux_decl_19 fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, aux_sym_5355⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, aux_sym_7098, aux_sym_9858⟩ := ((eventually_all.2 fun i => aux_sym_5536 k (a := x i) (fr.1.ge trivial)).and ((aux_sym_5536 k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => aux_sym_5536 k (a := j t) (aux_sym_5355.top.ge trivial)).and (aux_lem_13016 k aux_sym_5355.cert)))).exists
  have aux_sym_5059 := aux_sym_2800 (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 aux_sym_7098 aux_sym_9858 aux_sym_5059
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := aux_sym_60 j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ aux_sym_10320 : W, aux_sym_10320.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := aux_decl_19 a2 a3 c
  have f₀ := of_alg_hom_lem_213 a2 f
  obtain ⟨D₀, h₀, -⟩ := (aux_sym_7649 F₀ W f₀ u _ y₀).1
  have r := AuxNs1453.aux_sym_81 y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine of_alg_hom_lem_33 (F := F₀) aux_sym_7649 aux_sym_7269 aux_sym_6495 aux_sym_4972 j₀ aux_sym_5059 f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    eq_of_intermediate_field_lem_15 W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ aux_sym_7098)))), fun z => aux_sym_5355.ne (congrArg Subtype.val z), aux_sym_5355.pos, pull W aux_sym_9858 fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := aux_sym_5355.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold aux_decl_357
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end aux_sym_9017.AuxNs2027
