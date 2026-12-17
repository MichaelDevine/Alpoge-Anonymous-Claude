import Proofs.General.AuxDefs6

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646
namespace AuxNs3085

theorem aux_lem_550 {K L M M' J : Type} [Field K] [Field L] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module L M']
    [Fintype J] (φ : K →+* L) (f : M →+ M') (hf : ∀ (a : K) x, f (a • x) = φ a • f x) (G : J → M) :
    Module.finrank L (Submodule.span L (Set.range fun j => f (G j))) ≤
      Module.finrank K (Submodule.span K (Set.range G)) := by
  haveI : FiniteDimensional K (Submodule.span K (Set.range G)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range G)
  let b := Module.finBasis K (Submodule.span K (Set.range G))
  haveI : FiniteDimensional L (Submodule.span L (Set.range fun i => f (b i : M))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have h1 : Submodule.span L (Set.range fun j => f (G j)) ≤ Submodule.span L (Set.range fun i => f (b i : M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have e := congrArg (fun v : Submodule.span K (Set.range G) => f (v : M))
      (b.sum_repr ⟨G j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, hf] at e
    show f (G j) ∈ Submodule.span L (Set.range fun i => f (b i : M))
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := L) (fun i => f (b i : M))
  rw [Fintype.card_fin] at h2
  exact (Submodule.finrank_mono h1).trans h2

theorem eq_of_ring_hom_lem_275 (k : AuxStruct206) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : aux_sym_6570 s N A) :
    aux_sym_6351 d (map φ F) = aux_sym_10091 φ (aux_sym_6351 d F) := by
  obtain ⟨e, -, he⟩ := (k.aux_sym_6351 s N d).1
  funext β
  ext α
  rw [he, aux_sym_10091, coeff_map, coeff_map, he]

theorem aux_lem_11216 (k : AuxStruct206) {s N d : ℕ} {A : Type} [CommRing A] (u : A) (F : aux_sym_6570 s N A) (β : AuxStruct7 s N d) :
    aux_sym_6351 d (C u * F) β = u • aux_sym_6351 d F β := by
  obtain ⟨e, -, he⟩ := (k.aux_sym_6351 s N d).1
  ext α
  rw [he, coeff_C_mul, coeff_smul, he, smul_eq_mul]

theorem aux_sym_6354 {N : ℕ} {A J J' : Type} [CommRing A] {G : J → aux_sym_123 N A} {G' : J' → aux_sym_123 N A}
    (h : Submodule.span A (Set.range G) = Submodule.span A (Set.range G')) : gen G = gen G' := by
  unfold gen Ideal.span
  rw [← Submodule.span_span_of_tower A (aux_sym_123 N A) (Set.range G), h, Submodule.span_span_of_tower]

theorem eq_of_matrix_lem_801 {s N : ℕ} {A : Type} [CommRing A] (g : Matrix (Fin N) (Fin N) A) (π : Equiv.Perm (Fin (s + 1)))
    (F : aux_sym_6570 s N A) : rename (Prod.map π id) (aux_sym_6299 g F) = aux_sym_6299 g (rename (Prod.map π id) F) := by
  have : (rename (Prod.map π id) : aux_sym_6570 s N A →ₐ[A] aux_sym_6570 s N A).comp
      (aeval (fun q : aux_sym_384 s N => ∑ j, C (g q.2 j) * X (q.1, j))) =
      (aeval (fun q : aux_sym_384 s N => (∑ j, C (g q.2 j) * X (q.1, j) : aux_sym_6570 s N A))).comp (rename (Prod.map π id)) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [Prod.map]
  exact DFunLike.congr_fun this F

theorem aux_lem_5684 (k : AuxStruct206) {s N n d a b : ℕ} {K : Type} [Field K] {F : aux_sym_6570 s N K} (h : AuxNs2921 n d a b F) :
    AuxNs6688 (N - (n + 1)) d ⊤ F := by
  let ψ : K →+* ↥(⊤ : ValuationSubring K) :=
    (RingHom.id K).codRestrict (⊤ : ValuationSubring K) fun x => ValuationSubring.mem_top x
  obtain ⟨I, hI⟩ := h.trans
  refine ⟨map ψ F, ?_, ?_, I, ?_⟩
  · rw [map_map]
    exact map_id F
  · rw [eq_of_ring_hom_lem_275 k]
    refine (((k.gen N K _ (aux_sym_6351 d F)).2.2.2 _ ψ).2.2.1 _).1 fun E _ φ x hx => ?_
    obtain ⟨ι, κ, q, -, hq⟩ := h.nice.1.2.1 E φ x hx
    rw [eval₂_mul] at hq
    exact ⟨ι, κ, right_ne_zero_of_mul hq⟩
  · rw [((k.aux_sym_6299 s N K F).2.2.2.2.2.1 _ ψ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map ψ
    rwa [ψ.map_det] at this

theorem aux_eq_lem_12031 (k : AuxStruct206) (aux_sym_8265 : auxDef_4491) {s N n d a b : ℕ} {K : Type} [Field K] {F : aux_sym_6570 s N K}
    (h : AuxNs2921 n d a b F) (g : GL (Fin N) K) :
    AuxNs2921 n d a b (aux_sym_6299 g.val F) ∧ aux_sym_407 d (aux_sym_6299 g.val F) = move g (aux_sym_407 d F) := by
  have hs := ((k.aux_sym_6351 s N d).2 K F h.aux_sym_3079).2.1 g
  refine ⟨⟨h.pos, ?_, ((k.aux_sym_6299 s N K F).2.2.2.1 d h.aux_sym_3079).1 _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h.ne
    have e := (k.aux_sym_6299 s N K F).2.1 g.val (g⁻¹).val
    rw [h0, Units.mul_inv, (k.aux_sym_6299 s N K F).1] at e
    rw [← e]
    exact map_zero _
  · intro π
    rw [eq_of_matrix_lem_801, h.alt, Units.smul_def, Units.smul_def]
    exact map_zsmul (aeval _) _ _
  · rw [hs]
    refine le_trans ?_ h.rank
    exact aux_lem_550 (RingHom.id K)
      (aeval (fun i => (∑ j, C (g.val i j) * X j : aux_sym_123 N K)) : aux_sym_123 N K →ₐ[K] aux_sym_123 N K).toRingHom.toAddMonoidHom
      (fun a x => map_smul (aeval (fun i => (∑ j, C (g.val i j) * X j : aux_sym_123 N K)) : aux_sym_123 N K →ₐ[K] aux_sym_123 N K) a x) (aux_sym_6351 d F)
  · exact (k.nice N n d a b K _ (aux_sym_6351 d F) h.nice).2 _ g hs
  · obtain ⟨F₀, h0, -, I, hI⟩ := aux_sym_8265 s N _ d K ⊤ F g h.aux_sym_3079
      (fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) (aux_lem_5684 k h)
    refine ⟨I, ?_⟩
    rw [← h0, ((k.aux_sym_6299 s N _ F₀).2.2.2.2.2.1 _ _).2.2.1 I]
    have := hI.map (⊤ : ValuationSubring K).subtype
    rw [RingHom.map_det] at this
    exact this.ne_zero
  · unfold aux_sym_407
    rw [aux_sym_6354 hs, (k.move N K (gen (aux_sym_6351 d F)) g).2.2.2.2.1, (k.move N K (gen (aux_sym_6351 d F)) g).2.2.2.1]

theorem aux_eq_lem_13773 (k : AuxStruct206) {s N n d a b : ℕ} {K : Type} [Field K] {F : aux_sym_6570 s N K} (h : AuxNs2921 n d a b F) (u : Kˣ) :
    AuxNs2921 n d a b (C (u : K) * F) ∧ aux_sym_407 d (C (u : K) * F) = aux_sym_407 d F := by
  have hs : Submodule.span K (Set.range (aux_sym_6351 d (C (u : K) * F))) = Submodule.span K (Set.range (aux_sym_6351 d F)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨β, rfl⟩
    · rw [aux_lem_11216 k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    · have e : aux_sym_6351 d F β = (u : K)⁻¹ • aux_sym_6351 d (C (u : K) * F) β := by
        rw [aux_lem_11216 k, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  refine ⟨⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (fun h0 => u.ne_zero (C_injective _ _ (h0.trans C_0.symm))) h.ne
  · rw [C_mul']
    exact support_smul.trans h.aux_sym_3079
  · intro π
    rw [map_mul, rename_C, h.alt, Units.smul_def, Units.smul_def, mul_smul_comm]
  · rw [hs]
    exact h.rank
  · refine (k.nice N n d a b K _ (aux_sym_6351 d F) h.nice).2 _ 1 ?_
    rw [hs]
    congr 2
    funext β
    exact ((k.subst N K _).1).symm
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    have e : aux_decl_537 I (C (u : K) * F) = (u : K) • aux_decl_537 I F := by
      ext q r
      simp only [aux_decl_537, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pderiv_C_mul]
      rw [← coeff_C_mul, Finset.mul_sum]
      exact congrArg (fun f : aux_sym_6570 s N K => f.coeff (I q))
        (Finset.sum_congr rfl fun l _ => mul_left_comm (X (l, r.2) : aux_sym_6570 s N K) _ _)
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hI
  · unfold aux_sym_407
    rw [aux_sym_6354 hs]

theorem of_ring_hom_lem_116 (k : AuxStruct206) {s N n d a b : ℕ} {K L : Type} [Field K] [Field L] {F : aux_sym_6570 s N K} (h : AuxNs2921 n d a b F)
    (φ : K →+* L) : AuxNs2921 n d a b (map φ F) := by
  refine ⟨h.pos, ?_, ((k.aux_sym_6299 s N K F).2.2.2.2.2.1 _ φ).2.2.2.2 d h.aux_sym_3079, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact h.ne (map_injective φ φ.injective (h0.trans (map_zero _).symm))
  · intro π
    rw [← map_rename, h.alt, Units.smul_def, Units.smul_def, map_zsmul]
  · rw [eq_of_ring_hom_lem_275 k]
    refine le_trans ?_ h.rank
    exact aux_lem_550 φ (map φ : aux_sym_123 N K →+* aux_sym_123 N L).toAddMonoidHom (fun a x => by
      show map φ (a • x) = φ a • map φ x
      rw [← C_mul', ← C_mul', map_mul, map_C]) (aux_sym_6351 d F)
  · rw [eq_of_ring_hom_lem_275 k]
    exact (k.nice N n d a b K _ (aux_sym_6351 d F) h.nice).1 L φ
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    rw [((k.aux_sym_6299 s N K F).2.2.2.2.2.1 _ φ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map φ
    rw [φ.map_det] at this
    exact this.ne_zero

end AuxNs3085

open AuxNs3085 in
theorem aux_lem_2966 : AuxStruct206 → auxDef_4491 → algHomDef_56 → ringHomDef_35 := by
  intro k aux_sym_8265 gg s N n d a b K _ _ F
  refine ⟨fun h => ⟨aux_eq_lem_12031 k aux_sym_8265 h, aux_eq_lem_13773 k h, aux_lem_5684 k h⟩, fun L _ φ => ⟨fun h => ?_, fun h => of_ring_hom_lem_116 k h φ⟩⟩
  have hm : auxDef_4469 d F := by
    have := h.aux_sym_3079
    unfold auxDef_4469 at this ⊢
    rwa [support_map_of_injective F φ.injective] at this
  obtain ⟨u, hu, hφ⟩ := gg s N n d a b K K F hm
  have := hφ L φ (fun h0 => hu (φ.injective (h0.trans (map_zero φ).symm))) h
  have e : map (algebraMap K K) F = F := map_id F
  rwa [e] at this

end aux_sym_7646
