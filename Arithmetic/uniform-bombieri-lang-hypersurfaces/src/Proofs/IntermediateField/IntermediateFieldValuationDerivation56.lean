import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom16
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.IntermediateField.IntermediateFieldValuationDerivation3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3352.W
open IntermediateField Set aux_sym_9017 AuxNs2186.W
open aux_sym_10583 (Over)
open scoped Classical
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
theorem alg_hom_comap_lem {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c =>
  show algebraMap F K (algebraMap k F c) ∈ O from IsScalarTower.algebraMap_apply k F K c ▸ o c
omit [Field k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] in
theorem alg_hom_lt_lem [Algebra.IsAlgebraic F K] (O : ValuationSubring K) {x : K} (n : x ≠ 0) (h : O.valuation x < 1) : ∃ π ≠ (0 : F), O.valuation (algebraMap F K π) < 1 := by
  by_contra! q
  have all : ∀ c, algebraMap F K c ∈ O := fun c => by
    rcases eq_or_ne c 0 with rfl | c0
    · rw [map_zero]; exact O.zero_mem
    · have := q _ (inv_ne_zero c0)
      rw [map_inv₀, map_inv₀, one_le_inv₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
      exact (O.valuation_le_one_iff _).1 this
  obtain ⟨p, m, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) x⁻¹).isIntegral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K) (x := x⁻¹)).1
    ⟨p.map ((algebraMap F K).codRestrict O all), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
  have : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (hy ▸ y.2)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n)] at this
  exact this.not_gt h
theorem aux_sym_287 [Fintype σ] [DecidableEq σ] [Algebra.IsAlgebraic F K] {A : Finset F} {O : ValuationSubring K} (h : aux_sym_6463 k σ (A.image (algebraMap F K)) O) :
    aux_sym_6463 k σ A (O.comap (algebraMap F K)) := by
  obtain ⟨m, u, i, d, hu⟩ := h
  obtain ⟨π, z, p⟩ := alg_hom_lt_lem (F := F) O (d.1.1.ne_zero i) d.2.1
  have : ∀ l, ∃ w, (l ≠ i → w ∈ A) ∧ algebraMap F K w = Function.update u i (algebraMap F K π) l := fun l => by
    rcases eq_or_ne l i with rfl | n
    · exact ⟨π, fun q => absurd rfl q, by rw [Function.update_self]⟩
    · obtain ⟨w, a, b⟩ := Finset.mem_image.1 (hu l n)
      exact ⟨w, fun _ => a, by rw [Function.update_of_ne n, b]⟩
  choose w aux_sym_3055 aux_sym_2416 using this
  have d' := AuxNs1754.aux_sym_2698 d ((map_ne_zero _).2 z) p
  rw [← funext aux_sym_2416] at d'
  refine ⟨fun b q => m _ (Finset.mem_image_of_mem _ q), w, i, ⟨.of_comp (IsScalarTower.toAlgHom k F K) (algebraMap F K).injective d'.1,
    (AuxNs4819.aux_sym_235.aux_sym_158 O _).lt_one_iff_lt_one.2 d'.2.1, fun P a b => (AuxNs4819.aux_sym_235.aux_sym_158 O _).eq_one_iff_eq_one.2 ?_⟩, aux_sym_3055⟩
  rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
  exact d'.2.2 P a b
theorem aux_sym_5928 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) : AuxNs2186.W.auxDef_10081 := by
  intro k F K _ _ _ _ _ _ _ _ fin n T₀ Ξ T aux_sym_3836 un O o
  obtain ⟨A, β, h, sub, mem, aux_sym_1771⟩ := aux_sym_3836 _ (alg_hom_comap_lem o)
  obtain ⟨D, f, hD⟩ := aux_sym_1771.aux_sym_1508
  have fg : AuxNs15 k K := AuxNs15.trans f.fg (fg_top F K)
  obtain ⟨D', f', -⟩ := (aux_sym_7649 k K fg (Fin n) _ f.tb.algebraMap_comp).1
  have cm : ∀ a x, D' a (algebraMap F K x) = algebraMap F K (D a x) := AuxNs572.aux_sym_158 (F := k) (IsScalarTower.toAlgHom k F K) f.tb f.dual f'.dual
  have im : ∀ {b}, b ∈ A → algebraMap F K b ∈ A.image (algebraMap F K) := Finset.mem_image_of_mem _
  have up : ∀ {a}, AuxStruct101 k A a → AuxStruct101 k (A.image (algebraMap F K)) (algebraMap F K a) := fun q O o m => q _ (alg_hom_comap_lem o) fun b c => m _ (im c)
  have u1 : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A.image (algebraMap F K), b ∈ O) → O.valuation (algebraMap F K β) = 1 →
      ∀ τ ∈ T₀ ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun O o m e τ t =>
    (AuxNs4819.aux_sym_235.aux_sym_158 O _).eq_one_iff_eq_one.1 (aux_sym_1771.unit _ (alg_hom_comap_lem o) (fun b c => m _ (im c)) ((AuxNs4819.aux_sym_235.aux_sym_158 O _).eq_one_iff_eq_one.2 e) τ t)
  have aux_sym_6360 : ∀ i, AuxStruct101 k (A.image (algebraMap F K)) (algebraMap F K (h i) * D' i (algebraMap F K β) / algebraMap F K β) := fun i => by
    rw [cm, ← map_mul, ← map_div₀]
    exact up (hD i).1
  refine ⟨A.image (algebraMap F K), algebraMap F K β, algebraMap F K ∘ h, by rw [Finset.coe_image]; exact image_mono sub, Finset.forall_mem_image.2 mem,
    ⟨im aux_sym_1771.mem.1, (map_ne_zero _).2 aux_sym_1771.mem.2.1, fun i => im (aux_sym_1771.mem.2.2 i)⟩, fun O o m e τ t => ?_, D', f', fun i => ⟨aux_sym_6360 i, fun a ha => ?_⟩⟩
  · rcases t with t | ⟨i, rfl⟩
    · exact (un O o fun τ t => u1 O o m e τ (.inl t)).2 τ t
    · exact u1 O o m e _ (.inr ⟨i, rfl⟩)
  refine aux_sym_4050 k K fg (Fin n) _ D' f' _ ⟨fun x => ?_⟩ _ fun O pa => ?_
  · exact (f'.tb.isAlgebraic_field.1 x).tower_top_of_subalgebra_le (A := (adjoin k (range (algebraMap F K ∘ h))).toSubalgebra) (B := (adjoin k _).toSubalgebra)
      (adjoin.mono k _ _ (range_subset_iff.2 fun i => im (aux_sym_1771.mem.2.2 i)))
  have o : Over k O := let ⟨u, i, d, _⟩ := pa.2; (aux_sym_1466 k K fg (Fin n) O u i d).1.2
  rcases ((O.valuation_le_one_iff _).2 (pa.1 _ (im aux_sym_1771.mem.1))).lt_or_eq with e | e
  · refine (O.valuation_le_one_iff _).1 (((aux_sym_5353 k K fg (Fin n) _ O (algebraMap F K (h i) • D' i) pa).2 _ ((map_ne_zero _).2 aux_sym_1771.mem.2.1) e
      (Finset.forall_mem_image.2 fun b c => ?_) (aux_sym_6360 i O o pa.1) a).trans ((O.valuation_le_one_iff _).2 (ha O o pa.1)))
    rw [Derivation.smul_apply, smul_eq_mul, cm, ← map_mul]
    exact up ((hD i).2 b fun _ _ m => m b c) O o pa.1
  · obtain ⟨-, D₁, f₁, aux_sym_4428⟩ := ((aux_sym_8515 k F f.fg (Fin n) h D f T₀ A β aux_sym_1771).2 _ (aux_sym_287 pa)).1 ((AuxNs4819.aux_sym_235.aux_sym_158 O _).eq_one_iff_eq_one.2 e)
    obtain rfl := (aux_sym_7649 k F f.fg (Fin n) h f.tb).1.unique f f₁
    refine O.mul_mem _ _ (pa.1 _ (im (aux_sym_1771.mem.2.2 i))) ((un O o fun τ t => u1 O o pa.1 e τ (.inl t)).1 ((D' i).restrictScalars ℤ) ?_ a trivial (ha O o pa.1))
    rintro _ ⟨x, rfl⟩ m
    exact (cm i x).symm ▸ aux_sym_4428 i x trivial m
end AuxNs2186.AuxNs3352.W
