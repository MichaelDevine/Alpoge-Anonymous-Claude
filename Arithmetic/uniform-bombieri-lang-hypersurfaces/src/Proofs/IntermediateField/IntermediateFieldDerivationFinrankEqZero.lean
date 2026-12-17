import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldDerivationLinIndep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_9017.AuxNs4367
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem aux_decl_178 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4889 : AuxNs15 k K) (aux_sym_3795 : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := aux_sym_53 aux_sym_7649 aux_sym_4889 aux_sym_3795
  have := f.aux_decl_321
  simp [aux_decl_49 f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def aux_sym_1601 : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, auxDef_3532 k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ aux_sym_687, AuxStruct153 (k := k) (Z t (φ ∘ z) j) aux_sym_687 →
  AuxStruct77 aux_sym_687 m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • aux_sym_1028 x j)
variable (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) (pow : aux_sym_9017.auxDef_12860) (aux_sym_5818 : aux_sym_9017.auxDef_7142) (f₀ : AuxStruct153 t D₀) (aux_sym_403 : AuxStruct153 (φ ∘ z) D) (aux_sym_3431 : AuxNs360 F L)
  (aux_sym_4889 : AuxNs15 k K) (aux_sym_8570 : AuxNs360 k K) (aux_sym_7073 : aux_sym_311 F φ) (aux_sym_3795 : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : aux_sym_1601 z φ t m c b x)
include aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_9394 pow aux_sym_5818 f₀ aux_sym_403 aux_sym_3431 aux_sym_4889 aux_sym_8570 aux_sym_7073 aux_sym_3795 m0 sz
theorem aux_decl_413 [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : AuxNs216 j) [Fintype ι] {p : ι → F} {κ : ι → aux_sym_2706 φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (aux_sym_2706 φ j).val (κ a) = aux_sym_1028 x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → AuxStruct77 D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := aux_sym_7755 k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L aux_sym_403.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨aux_sym_6060, -, -, tb, -⟩ := pow.2 F L aux_sym_403.fg aux_sym_3431 M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L aux_sym_403.fg aux_sym_3431 M _ j P
  have t1 := tb _ _ aux_sym_403.tb
  obtain ⟨fK', h_step_11927, h_step_11368, h_step_34030⟩ := aux_sym_2730 pow aux_sym_4889 aux_sym_8570 aux_sym_7073 P' aux_sym_3795 t1.1
  obtain ⟨aux_sym_687, aux_sym_9992⟩ := aux_sym_53 aux_sym_7649 (AuxNs15.trans f₀.fg aux_sym_6060) (alg_hom_lem_93 f₀.tb t1)
  obtain ⟨g, aux_sym_6713, e, H⟩ := sz (Fin N)
  refine ⟨g, aux_sym_6713, fun a a' i i' hi h_step_47882 h_step_50680 => ?_⟩
  rcases aux_sym_9242 k F f₀.fg τ t D₀ f₀ h_step_47882 h_step_50680 with h | ⟨u, i₀, hd₀, h_step_23182⟩
  · exact (aux_lem_7581 h m0 _).mono (one_le_pow₀ (aux_le_lem_338 _ _))
  obtain ⟨O, cp, hd, un, aux_sym_2124⟩ := aux_sym_5818 k F M' _ _ fK' f₀.fg h_step_11927 h_step_11368 τ _ h_step_47882 u i₀ _ hd₀ h_step_23182 h_step_34030
  obtain ⟨aux_sym_8177, mem, -⟩ := aux_sym_1466 k M' aux_sym_9992.fg _ O _ _ hd
  have q := ((aux_sym_9394 k M' aux_sym_9992.fg _ _ aux_sym_687 aux_sym_9992 O aux_sym_8177).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' aux_sym_687 aux_sym_9992 O aux_sym_8177)
  rw [aux_sym_9105 f₀ aux_sym_9992, aux_lem_4930 (D := aux_sym_687 ∘ .inr) (aux_decl_102 aux_sym_9992), mul_one] at q
  have v : O.valuation (aux_sym_1028 x j') = aux_sym_9734 O (algebraMap F M' ∘ p) ^ N := by
    rw [aux_sym_1028, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : aux_sym_2706 φ j ≤ (aux_sym_2706 φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ aux_sym_2706 φ j' from (hα s _).symm ▸ aux_mem_lem_819 φ j' _ y
    let ρ : aux_sym_2706 φ j →ₐ[k] aux_sym_2706 φ j' := ((α.restrictScalars k).comp (aux_sym_2706 φ j).val).codRestrict (aux_sym_2706 φ j').toSubalgebra fun y => le y.2
    rw [← aux_sym_2124 ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (aux_sym_1028 x j) = _ := aux_lem_20762 (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, aux_sym_1028, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, aux_sym_3389, eβ⟩ := aux_ne_zero_lem_662 b h_step_47882
  obtain ⟨aux_sym_574, aux_sym_4002⟩ := aux_sym_53 aux_sym_7649 f₀.fg hd₀.1
  refine ⟨u, (aux_sym_1466 k F f₀.fg τ h_step_47882 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine aux_sym_8320 _ cp (mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ (aux_sym_9735 aux_sym_7649 f₀ aux_sym_4002).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (aux_le_lem_10472 O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (aux_le_lem_10472 O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (aux_sym_2116 le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (le_of_ring_hom_comap_lem_2 _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : aux_sym_9017.auxDef_3761) (fin : aux_sym_9017.auxDef_5734) (den : aux_sym_9017.auxDef_4243) (aux_sym_10862 : AuxNs360 k F) (li : LinearIndependent F x) {aux_sym_8582 : τ ⊕ σ → Derivation k L L}
    (fL : AuxStruct153 (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) aux_sym_8582) (i : τ) (a : Fin r) : aux_sym_8582 (.inl i) (x a) ∈ span F (range x) := by
  have := aux_sym_7755 k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L aux_sym_403.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨aux_sym_6060, -, -, tb, ind, -⟩ := pow.2 F L aux_sym_403.fg aux_sym_3431 M _ j P
  have t1 := tb _ _ aux_sym_403.tb
  obtain ⟨fK', h_step_11927, h_step_11368, h_step_34030⟩ := aux_sym_2730 pow aux_sym_4889 aux_sym_8570 aux_sym_7073 P aux_sym_3795 t1.1
  obtain ⟨E, aux_sym_9634⟩ := aux_sym_53 aux_sym_7649 aux_sym_6060 t1
  obtain ⟨aux_sym_687, aux_sym_9992⟩ := aux_sym_53 aux_sym_7649 (AuxNs15.trans f₀.fg aux_sym_6060) (alg_hom_lem_93 f₀.tb t1)
  obtain ⟨g, aux_sym_6713, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, aux_sym_3262, p0, eq⟩ := aux_lem_2037 _ ((smul_mem_iff _ aux_sym_6713).1 (den k F M _ _ h_step_11927 h_step_11368 _ _ (fun p : (Unit × Fin r) × σ => ⟨_, aux_mem_lem_819 φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, aux_mem_lem_819 φ j p.1 (z p.2)⟩) m e _ fK' aux_sym_9634 fun O aux_sym_8177 => ((aux_sym_1168 rel aux_sym_9634 aux_sym_9992).2 O aux_sym_8177 _ _ _).1 ((H M j P aux_sym_687 aux_sym_9992 O aux_sym_8177.aux_decl_44).mono
      (mul_le_of_le_one_left' (pow_le_one' (aux_sym_2116 le_rfl fun i => (O.valuation_le_one_iff _).2 (aux_sym_8177.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', h_step_34184, h⟩ := aux_decl_413 aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_9394 pow aux_sym_5818 f₀ aux_sym_403 aux_sym_3431 aux_sym_4889 aux_sym_8570 aux_sym_7073 aux_sym_3795 m0 sz P aux_sym_3262 eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * aux_sym_251 k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (aux_sym_10862 (p a / p a') (aux_sym_3750 (((fg_span ((finite_range t).insert 1)).pow _).mul (aux_lem_12050 ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero h_step_34184 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * aux_sym_251 k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, aux_sym_687 (.inl i) (j s (φ (z y))) = 0 := fun s y => (aux_sym_9992.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine aux_sym_472 (j := fun a => j ((), a)) (θ := aux_sym_687 (.inl i)) (μ := μ) (fun f => (aux_lem_9945 ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.aux_decl_321
    have d2 : ∀ y, aux_sym_687 (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (aux_sym_9992.dual (.inl i) (.inl y)).trans (by simp)
    exact (aux_decl_49 fL.dual ((j ((), s)).restrictScalars k) (aux_sym_687 (.inl i)) y).trans (by simp [d1, d2])
  · rw [aux_sym_1028, Fintype.prod_unique] at eq
    refine (congrArg (aux_sym_687 (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, aux_decl_178 (φ := (aux_sym_2706 φ j).val) aux_sym_7649 fK' h_step_34030 (aux_sym_687 (.inl i)) (fun s => d1 s.1 s.2), (f₀.aux_sym_363 aux_sym_9992 _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end aux_sym_9017.AuxNs4367

open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set aux_sym_9017 in
theorem aux_sym_9017.AuxNs4367.aux_lem_14231 (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : aux_sym_9017.auxDef_8592 := by
  intro aux_sym_7649 aux_sym_9242 aux_sym_9394 rel aux_sym_4751 pow fin den aux_sym_5818 wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ aux_sym_3939 aux_sym_5389 aux_sym_10862 aux_sym_4889 aux_sym_8570 aux_sym_7073 W gt
  classical
  have := aux_sym_7755 k F
  have := aux_sym_7755 k K
  obtain ⟨aux_sym_3431, -⟩ := aux_sym_4751.1 k F L K φ aux_sym_4889 aux_sym_8570 aux_sym_7073
  obtain ⟨τ, _, t, tt⟩ := AuxNs6253.aux_exists_lem_105 aux_sym_5389
  obtain ⟨κ, _, y, ty⟩ := AuxNs6253.aux_exists_lem_105 gt.1
  obtain ⟨σ, _, z, aux_sym_3795⟩ := AuxNs6253.aux_exists_lem_105 aux_sym_4889
  have t' := (AuxNs6253.aux_lem_26172 φ aux_sym_3795 aux_sym_7073.1 aux_sym_7073.2).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 φ aux_sym_3795 aux_sym_7073.1)
  have := AuxNs6253.aux_sym_299 (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, aux_sym_7758⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((alg_hom_lem_93 ty aux_sym_7758).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : AuxNs15 F L := by
    obtain ⟨T, e⟩ := aux_sym_4889
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (aux_sym_7073.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => AuxNs3543.aux_mem_lem_23 φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have aux_sym_3884 : AuxNs360 F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (aux_sym_3431 a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := aux_sym_53 aux_sym_7649 aux_sym_5389 tt
  obtain ⟨aux_sym_2073, aux_sym_10730⟩ := aux_sym_53 aux_sym_7649 gt.1 ty
  obtain ⟨D, aux_sym_403⟩ := aux_sym_53 aux_sym_7649 fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := aux_sym_53 aux_sym_7649 fL (alg_hom_lem_93 ty aux_sym_7758)
  obtain ⟨aux_sym_8582, aux_sym_9992⟩ := aux_sym_53 aux_sym_7649 (AuxNs15.trans aux_sym_5389 fL) (alg_hom_lem_93 tt aux_sym_403.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := aux_sym_2134 aux_sym_7649 rel wp aux_sym_3939 F W τ κ t y aux_sym_2073 aux_sym_5389 tt aux_sym_10730 aux_sym_3884 gt
  have aux_sym_9461 := pow_ne_zero m (aux_sym_9735 aux_sym_7649 aux_sym_403 f').1
  have hW := fun i => aux_decl_445 (aux_sym_8582 (.inl i)) (fun c => ((f₀.aux_sym_363 aux_sym_9992 c).1 i).symm ▸ W.algebraMap_mem _) aux_sym_9461 top (flat (b := b) (c := c) aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_9394 pow aux_sym_5818 f₀ aux_sym_403 aux_sym_3431 aux_sym_4889 aux_sym_8570 aux_sym_7073 (aux_sym_3795.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P aux_sym_687 f O aux_sym_8177 => size f₀ aux_sym_7649 rel pow gt.1 aux_sym_3884 aux_sym_3431 ty aux_sym_7758 aux_sym_403 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f aux_sym_8177 fun _ _ => aux_sym_7871.aux_sym_3341 O aux_sym_8177.1⟩) rel fin den aux_sym_10862
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ aux_sym_9461))) aux_sym_9992 i)
  have aux_sym_6589 : ∀ i a, aux_sym_8582 (.inl i) (φ a) = 0 := fun i => aux_decl_178 aux_sym_7649 aux_sym_4889 (aux_sym_3795.comp_equiv ε) _ fun a => (aux_sym_9992.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := AuxNs3543.rep φ aux_sym_7073.1 w
  refine sum_ne_zero_of_finset_lem_3 hW aux_sym_6589 le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have aux_sym_5862 : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (aux_sym_7073.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have aux_sym_10772 : IsTranscendenceBasis K (algebraMap F L ∘ t) := (AuxNs6253.aux_lem_3642 aux_sym_3795 t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (AuxNs6253.aux_sym_299 (IsScalarTower.toAlgHom k F L) tt aux_sym_5862)
  obtain ⟨E, aux_sym_9634⟩ := aux_sym_53 aux_sym_7649 (AuxNs15.top K aux_sym_9992.fg) aux_sym_10772
  have rr := (rel k K L _ τ _ aux_sym_8582 E Function.Embedding.inl aux_sym_9992 aux_sym_9634 (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((aux_sym_4751.1 k K L F _ aux_sym_5389 aux_sym_10862 ⟨aux_sym_5862, aux_sym_10772.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (AuxNs4804.aux_sym_2745 aux_sym_9634 fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
