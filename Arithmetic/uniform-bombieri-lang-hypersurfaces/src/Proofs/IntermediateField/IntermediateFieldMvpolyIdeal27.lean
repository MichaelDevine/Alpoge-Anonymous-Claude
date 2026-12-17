import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff16
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1809.Y
open MvPolynomial IntermediateField Set GT
open AuxNs5946 (aux_sym_7787)
open aux_sym_10583 (aux_sym_407)
open AuxNs5378 (AuxNs30 AuxNs1704 AuxNs620 U aux_le_lem_2112)
open AuxNs2186.Y (aux_sym_304)
open Fintype (card)
theorem aux_sym_9765 (aux_sym_1023 : AuxNs2186.Y.auxDef_5232) (aux_sym_4176 : AuxNs2186.Y.mvpolyCoeffOptionDef_4) (lw : AuxNs2186.Y.aux_sym_4504) (sub : aux_sym_9017.auxDef_6731) (down : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728) (aux_sym_7269 : AuxNs5378.auxDef_10264)
    (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) : AuxNs2186.Y.mvpolyAevalEvalDef := by
  intro aux_sym_3308 wp
  obtain ⟨C₁, b₁, h₁⟩ := aux_sym_1023 aux_sym_3308 wp
  obtain ⟨C₂, b₂, h₂⟩ := aux_sym_4176 aux_sym_3308
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, h_step_51571, hg⟩ := aux_sym_4440 AuxNs2186.AuxNs5879.W.aux_sym_9453 b₁ b₂ b₃
  refine ⟨fun s => U 71 (h_step_51571 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT aux_sym_10448 dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, aux_sym_5737, gt⟩ := h₁ s K ι N T η cd hT aux_sym_10448 dom
  obtain ⟨e0, e2, aux_sym_755, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 aux_sym_755
  generalize h_step_51571 s = g₄ at aux_sym_755
  have l1 := aux_le_lem_2112 25 g₀
  have aux_sym_1247 := aux_le_lem_2112 1 (C₂ (U 25 g₀) + U 25 g₀)
  have aux_sym_2187 := aux_le_lem_2112 35 g₂
  have aux_sym_3490 := aux_le_lem_2112 71 g₄
  have h_step_11504 : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have aux_sym_1713 := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, aux_sym_8859⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) aux_sym_7787),
    I = Ideal.span (rename Sum.inl '' {A ∈ aux_sym_407 aux_sym_7787 η | AuxNs30 s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : AuxNs620 g₀ I := AuxNs5378.AuxNs620.aux_decl_157 aux_sym_8859 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).aux_sym_9758 (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).aux_sym_9758 (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra aux_sym_7787 M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) aux_sym_7787),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have aux_sym_5336 : ∀ (M : Type) [Field M] [Algebra aux_sym_7787 M] (κ : ι → M) (x : Fin n × Fin N → M), aux_sym_407 aux_sym_7787 η ≤ aux_sym_407 aux_sym_7787 κ → (∀ i, (fun l => x (i, l)) ∈ aux_sym_304 T κ) →
      I ≤ aux_sym_407 aux_sym_7787 (Sum.elim κ x) := fun M _ _ κ x u v => aux_sym_8859.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := aux_lem_22144 aux_sym_7269 (aux_sym_5336 K η ξ le_rfl m) (fun A a => aux_sym_10448.2.le (J := I.comap (rename Sum.inl : _ →ₐ[aux_sym_7787] _)) (fun A a p => aux_sym_8859.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (aux_sym_8859.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, aux_sym_7502, top, u0⟩ := aux_sym_370 _ le aux_sym_5737
  rw [← aux_sym_7502] at mp
  obtain ⟨L, _, _, _, _, j, aux_sym_5436, aux_sym_10007⟩ := up K aux_sym_4751 (K := K₀) (by
    have := fg_adjoin_of_finite (F := aux_sym_7787) (finite_range z)
    rwa [top] at this)
  have ids := (h_step_40174 K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have aux_sym_3884 := aux_sym_9017.AuxNs5970.aux_sym_5283 (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ aux_sym_407 aux_sym_7787 z | AuxNs30 (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.aux_sym_9758 (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (aux_sym_10007 _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := aux_lem_29514 h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := aux_lem_29514 (ids.le (J := aux_sym_407 aux_sym_7787 (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← aux_sym_9017.AuxNs4804.eq_of_alg_hom_lem_294, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) aux_sym_3884
  choose b hb aux_sym_8738 using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := aux_sym_196 aux_sym_5331 (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have aux_sym_10896 : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← aux_sym_8738, aux_lem_7174, aeval_rename]
  have hb' : ∀ o, AuxNs30 g₂ (rename e.symm (b o)) := fun o => (hb o).aux_sym_9758 (by omega) e.symm.injective
  have aux_sym_3389 : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [aux_sym_10896, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ aux_sym_3389,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [aux_sym_10896, aux_sym_10896, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at aux_sym_3884
  obtain ⟨aux_sym_10449, aux_sym_6643⟩ := aux_decl_16 down j aux_sym_5436 w aux_sym_3884 u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, aux_sym_10744⟩ := h₃ (U 35 g₂) K₀ _ w ((h_step_40174 K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, aux_sym_3389, hw l⟩) aux_sym_10449 aux_sym_6643
  obtain ⟨P, p0, hP, aux_sym_9334⟩ := fin aux_sym_3597 h_step_40174 (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) aux_sym_3389 hw q0 (hQ.mono (by omega))
    (AuxNs6474.aux_sym_789 (U 35 g₂)) (fun o α => (((hb' o).2 α).mono aux_sym_2187).aux_sym_208) aux_sym_10744
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (aux_sym_7502.ge h)⟩, fun κ x c v => aux_sym_9334 _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := aux_sym_5336 aux_sym_7787 (fun i => (κ i : aux_sym_7787)) (fun i => (x i : aux_sym_7787)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end AuxNs2186.AuxNs1809.Y
