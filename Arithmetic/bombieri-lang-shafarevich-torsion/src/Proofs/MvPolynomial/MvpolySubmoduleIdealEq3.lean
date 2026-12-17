import Proofs.General.AuxDefs10

noncomputable section
open MvPolynomial
namespace aux_sym_7646.K.aux_sym_10278
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem aux_sym_7426 (ψ : A →+* B) (G : J → aux_sym_123 N A) : gen (aux_sym_10091 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem alg_hom_le_of_ideal_lem_2 [Algebra A K] [IsFractionRing A K] (I : Ideal (aux_sym_123 N A)) : aux_decl_279 (I.map (map (algebraMap A K))) ≤ (aux_decl_279 I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b aux_sym_8407 aux_sym_6691 using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (aux_sym_123 N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (aux_sym_123 N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (aux_sym_123 N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => aux_sym_8407 l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (aux_sym_6691 l)

variable [Fintype J] (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) {G : J → aux_sym_123 N A} (aux_sym_10448 : SmoothCaseInternal.aux_decl_873 n (aux_decl_279 (gen G)))
include aux_sym_6682 aux_sym_10448
theorem aux_decl_336 (ψ : A →+* B) : ∃ γ, AuxNs3658 n 0 0 0 (gen (aux_sym_10091 ψ G)) γ :=
  ⟨_, aux_sym_7426 ψ G ▸ ((aux_sym_6682 N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((aux_sym_6682 N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := aux_sym_10448.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem aux_sym_9431 (ψ : A →+* K) (e : aux_decl_279 (gen (aux_sym_10091 ψ G)) = (aux_decl_279 (gen G)).map (map ψ)) : (aux_decl_279 (gen (aux_sym_10091 ψ G))).IsPrime ∧ ∀ l, X l ∉ aux_decl_279 (gen (aux_sym_10091 ψ G)) := by
  obtain ⟨P, p, q, r⟩ := aux_sym_10448.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = aux_decl_279 _).trans (aux_sym_6682 N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem aux_sym_332 (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : aux_sym_7508 (gen (aux_sym_10091 ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (aux_sym_14 (aux_sym_10091 ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (aux_sym_14 (aux_sym_10091 ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := aux_decl_336 aux_sym_6682 aux_sym_10448 ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem aux_sym_425 [CharZero K] (ge : AuxNs48) (ψ : A →+* K) (e : aux_decl_279 (gen (aux_sym_10091 ψ G)) = (aux_decl_279 (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    auxDef_2101 n d 0 0 (aux_sym_10091 ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (aux_sym_332 aux_sym_6682 gb aux_sym_10448 ψ L φ x o).1) fun ι κ l => ?_, 0, aux_decl_336 aux_sym_6682 aux_sym_10448 ψ⟩
  obtain ⟨p, r⟩ := aux_sym_9431 aux_sym_6682 aux_sym_10448 ψ e
  obtain ⟨j, z⟩ := (aux_sym_6682 N K _).2.2.2.2.1 _ (fun L _ φ x o => (aux_sym_332 aux_sym_6682 gb aux_sym_10448 ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((aux_sym_6682 N K _).1 z))).resolve_left (r l) l

omit aux_sym_6682 gb aux_sym_10448 in
theorem aux_sym_1281 [IsNoetherianRing A] {I : Ideal (aux_sym_123 N A)} (h : ∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (aux_sym_123 N A), (∀ j : s, j.1.IsHomogeneous d) ∧ aux_decl_279 (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (aux_sym_123 N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end aux_sym_7646.K.aux_sym_10278
