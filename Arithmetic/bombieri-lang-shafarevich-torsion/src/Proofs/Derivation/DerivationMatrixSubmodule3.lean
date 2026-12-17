import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldValuationDerivation11

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646
open Set aux_sym_4033

theorem aux_lem_27070 : AuxStruct3 → ringHomAlgHomComplexDef_12 → derivationMatrixRingHomDef → complexDef_22 → auxDef_8913 := by
  intro _ aux_sym_822 aux_sym_10448 aux_sym_6077 k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := aux_sym_822 k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => IntermediateFieldValuationNs8.aux_sym_10976 j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let aux_sym_8124 : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have aux_sym_4428 : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => IntermediateFieldValuationNs8.aux_decl_445 (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let h_step_40587 : Fin p → Derivation ℂ A' A' := fun c => IntermediateFieldValuationNs8.derivationSubalgebraDef_4 A' (δ' c) (aux_sym_4428 c)
  have _i := hr.aux_sym_4111
  have hr' : AuxNs5473 (fun i => (aux_sym_8124 (τ i) : L)) δ' (fun i => (aux_sym_8124 (y i) : L)) A' :=
    ⟨rfl, IntermediateFieldValuationNs8.aux_sym_4111 j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, aux_sym_4428⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp aux_sym_8124, fun c =>
    (congrArg φ (Subtype.ext (hj c) : aux_sym_8124 (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_10448 k ℂ A A' J J' σ p u u' θ ϑ ν aux_sym_8124 δ h_step_40587 G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := aux_sym_6077 L p m A' (fun i => aux_sym_8124 (τ i)) δ' h_step_40587 (fun i => aux_sym_8124 (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (aux_sym_10091 aux_sym_8124 G) (aux_sym_10091 aux_sym_8124 G') (P.aux_sym_10091 aux_sym_8124) (fun h => (M h).map aux_sym_8124) (fun h => aux_sym_8124 ∘ a h) (fun h => aux_sym_8124 (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => aux_sym_7098 _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map aux_sym_8124⟩
  have on : ∀ i, ((aux_sym_62 (fun i => aux_sym_8124 (τ i)) i : A') : L) = j (aux_sym_62 τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have aux_sym_3389 : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((IntermediateFieldValuationNs8.aux_sym_1604 O).2
      ⟨(map_ne_zero j).2 aux_sym_3389, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map aux_sym_8124 (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * aux_decl_828 π' (fun (t : Fin n) c => (((M h₀).map aux_sym_8124 (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, aux_decl_828, IntermediateFieldValuationNs8.sum_prod_eq_lem_7] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := IntermediateFieldValuationNs8.aux_decl_412 j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha aux_sym_6589 i I => ?_⟩
  obtain ⟨O', ho', cm, aux_sym_7356⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (IntermediateFieldValuationNs8.aux_sym_1604 O).1 aux_sym_6589
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((IntermediateFieldValuationNs8.aux_sym_1604 O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine aux_sym_7356 q c (fun l => (aux_sym_62 τ i : A) * aux_decl_828 (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact IntermediateFieldValuationNs8.aux_lem_6595 j c x (aux_sym_62 τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end aux_sym_7646
