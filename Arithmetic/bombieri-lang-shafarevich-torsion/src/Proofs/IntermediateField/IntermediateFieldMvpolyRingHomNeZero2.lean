import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly31
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace aux_sym_9017.AuxNs5219

theorem mvpoly_alg_hom_ne_zero_lem_11 (aux_sym_3308 : aux_sym_9017.auxDef_9282) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (sub : aux_sym_9017.auxDef_6731) (aux_sym_4565 : aux_sym_9017.ringHomAlgHomDef_62) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (aux_sym_6888 : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (aux_sym_444 : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') aux_sym_444) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval aux_sym_444 P = 0 → aeval x P = 0) → auxDef_13048 k (adjoin k (range (aux_sym_444 ∘ e))) → auxDef_13048 Ω R := by
  classical
  obtain ⟨Y, hY⟩ := AuxStruct38.aux_decl_33 η aux_sym_6888
  obtain ⟨Z, aux_sym_5944⟩ := AuxStruct38.aux_decl_33 c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := AuxStruct38.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ aux_sym_444 s1 spec aux_sym_8060 gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' aux_sym_444 s1 spec aux_sym_8060
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := AuxStruct38.lift (aux_sym_444 ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (AuxStruct38.aux_lem_433 aux_sym_6888) (AuxStruct38.aux_sym_299 hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, aux_sym_5055, aux_sym_9440, a0, ia, hA⟩ := AuxStruct38.aux_decl_415 c c' h0 (not_forall.1 eq)
  obtain ⟨h_step_47882, t, i, d₀, aux_sym_966, va⟩ := aux_sym_3308 k Ω (AuxStruct38.aux_lem_433 top) Z _ A a aux_sym_5944 aux_sym_5055 aux_sym_9440 a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 h_step_47882 (fun x => aux_sym_966 (A.algebraMap_mem x)) (hA h_step_47882 aux_sym_966 va)
  have d : aux_sym_2744 k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨AuxStruct38.aux_decl_19 d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have aux_sym_10732 : AuxNs15 k R := AuxStruct38.intermediate_field_lem_43 (AuxStruct38.aux_lem_433 top) (AuxStruct38.aux_lem_433 aux_sym_6888)
  obtain ⟨aux_sym_8177, aux_sym_8300, -, -, -, aux_sym_4713⟩ := aux_sym_1466 k R aux_sym_10732 (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, aux_sym_6786, lo, hc, ev⟩ := AuxStruct38.aux_sym_81 (σ := μ) aux_sym_8177.2
  obtain ⟨aux_sym_5059, aux_sym_569⟩ := aux_sym_4713 S φ (fun o => φ ⟨_, aux_sym_8300 o.1⟩) aux_sym_6786 lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := AuxStruct38.lift (aux_sym_444 ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine aux_sym_4565 k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, aux_sym_8300 (.inl o.1)⟩) aux_sym_10732 d₀.1 d aux_sym_6786 lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (AuxStruct38.intermediate_field_lem_45 aux_sym_5059) (AuxStruct38.aux_sym_299 aux_sym_569 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, aux_sym_8300 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, aux_sym_8300 (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, aux_sym_8300 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem aux_lem_8297 (aux_sym_3308 : aux_sym_9017.auxDef_9282) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (sub : aux_sym_9017.auxDef_6731) (aux_sym_4565 : aux_sym_9017.ringHomAlgHomDef_62) : aux_sym_9017.algHomDef_39 := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := AuxStruct38.aux_sym_8248 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := mvpoly_alg_hom_ne_zero_lem_11 aux_sym_3308 aux_sym_1466 sub aux_sym_4565 (k := k) (L := L) _ (AuxStruct38.gen c) ξ e _
    (AuxStruct38.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ aux_sym_10583.aux_sym_407 k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ aux_sym_444 s1 spec aux_sym_8060 gt => h c' L' aux_sym_444 (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (aux_sym_8060 x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end aux_sym_9017.AuxNs5219
