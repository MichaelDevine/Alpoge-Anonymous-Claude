import Proofs.Galois.GaloisIntermediateFieldDerivation6
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff4
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AuxNs2186.GaloisIntermediateFieldNs10.P
open IntermediateField Set aux_sym_9017 aux_sym_9017.AuxNs3441 AuxNs2186.P AuxNs5267.aux_sym_2504.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem alg_hom_iff_lem_9 {g : K} : g ∈ aux_sym_10910 K D m ↔ algebraMap K N g ∈ aux_sym_4644 D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((aux_sym_4644 D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem aux_sym_8177 (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : aux_sym_10287 k O) : aux_sym_10287 k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (aux_sym_7649 : aux_sym_9017.auxDef_12162) (f : AuxStruct153 (k := k) (algebraMap K N ∘ z) D)
include aux_sym_7649 f
theorem aux_sym_1126 (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (aux_sym_7649 k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem eq_of_alg_hom_lem_56 (s : N ≃ₐ[K] N) (u : σ → N) : aux_sym_7980 D (s ∘ u) = s (aux_sym_7980 D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => aux_sym_1126 aux_sym_7649 f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem aux_decl_130 (s : N ≃ₐ[K] N) {g : N} (h : g ∈ aux_sym_4644 D m) : s g ∈ aux_sym_4644 D m := aux_iff_lem_1336.2 fun O o => by
  obtain ⟨u, p, q⟩ := aux_iff_lem_1336.1 h _ (aux_sym_8177 s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [eq_of_alg_hom_lem_56 aux_sym_7649 f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem aux_sym_3953 (f' : AuxStruct153 (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ aux_sym_10910 K D m ↔ c ^ m * g ∈ aux_sym_10910 K D' m := by
  obtain ⟨e⟩ := aux_nonempty_lem_67 f.tb f'.tb
  obtain ⟨c0, hc⟩ := (aux_sym_7649 k N f.fg σ _ f.tb).2 _ _ (aux_lem_8884 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (aux_sym_7980 (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (eq_of_alg_hom_lem_56 aux_sym_7649 (z := z' ∘ e) (aux_lem_8884 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [alg_hom_iff_lem_9, alg_hom_iff_lem_9, aux_iff_lem_1336, aux_iff_lem_1336]
  refine forall₂_congr fun O _ => ?_
  rw [← aux_sym_4737 D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit aux_sym_7649 f in
theorem aux_sym_5088 {ι : Type} [Fintype ι] {x : ι → K} {g : K} : AuxStruct77 D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ aux_sym_10910 K D m ∧ ∀ i, x i * g ∈ aux_sym_10910 K D m := by
  simp only [aux_iff_lem_2066, alg_hom_iff_lem_9, map_mul, Function.comp_apply]
theorem aux_iff_lem_920 : aux_sym_10140 k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ aux_sym_10910 K D m ∧ ∀ i, y i * g ∈ aux_sym_10910 K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, aux_sym_6713, h⟩
    obtain ⟨c, c0, hc⟩ := aux_sym_3953 aux_sym_7649 f' f
    obtain ⟨e⟩ := aux_nonempty_lem_67 f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) aux_sym_6713, (hc m g).1 (aux_sym_5088.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((aux_sym_5088.1 h).2 _)⟩
  · rintro ⟨y, tb, g, aux_sym_6713, h⟩
    obtain ⟨D', f', -⟩ := (aux_sym_7649 k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := aux_sym_3953 aux_sym_7649 f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) aux_sym_6713, aux_sym_5088.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit aux_sym_7649 f

theorem aux_sym_7941 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_7269 : aux_sym_9017.auxDef_10264) : AuxNs2186.P.traceAlgHomDef := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := AuxNs15.fin (AuxNs15.top K f.fg)
  refine ⟨fun m => ⟨fun g h => alg_hom_iff_lem_9.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((aux_sym_8551 k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ alg_hom_iff_lem_9.1 h), fun j aux_sym_3336 h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => aux_decl_130 aux_sym_7649 f s h
  · obtain ⟨σ', _, _, z', D', f', g, aux_sym_6713, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ aux_sym_6713, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (aux_le_lem_338 _ _)) aux_sym_3336.ne')
  · obtain ⟨y, tb, g, aux_sym_6713, h1, h2⟩ := (aux_iff_lem_920 aux_sym_7649 f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, aux_sym_6713⟩, of_intermediate_field_lem_25 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ aux_sym_6713).symm⟩
  · obtain ⟨g, h1, aux_sym_6713⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ aux_sym_10910 K D m, a / g ∈ adjoin k {a | a * g ∈ aux_sym_10910 K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ aux_sym_10910 K D m by rwa [div_mul_cancel₀ _ aux_sym_6713])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ aux_sym_10910 K D m}) K := of_intermediate_field_lem_25 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ aux_sym_6713]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ aux_sym_10910 K D m}
    obtain ⟨e⟩ := aux_nonempty_lem_67 f.tb.of_comp_algebraMap t2
    exact (aux_iff_lem_920 aux_sym_7649 f).2 ⟨_, t2.comp_equiv e, g, aux_sym_6713, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, aux_sym_6713, h⟩ := (aux_sym_7269 k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 aux_sym_6713, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (sum_prod_mem_of_finset_lem_35 _ (γ := fun _ => 1) fun s _ => aux_iff_lem_1336.1 (aux_decl_130 aux_sym_7649 f s (aux_iff_lem_2066.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end AuxNs2186.GaloisIntermediateFieldNs10.P
