import Proofs.Scheme.SchemeFinrankSubmoduleNeZero
import Proofs.Scheme.SchemeDerivationSubmoduleEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open Module AuxNs6291 AuxNs5946 Scheme IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false in
def AuxNs423 : Prop := auxDef_13546 fun {_ _ _} _ _ _ _ _ _ _ _ d O Q ι => (∀ p : Ideal Q, p.IsPrime → p = ⊥ ∨ p = maximalIdeal Q) ∧
  ∀ B θ, AuxStruct46 O d B θ → ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) →
    ∀ π : O, Irreducible π → (∃ p : Ideal B, p.IsPrime ∧ p < RingHom.ker e ∧ algebraMap O B π ∈ p) ∧
      ∃ p : Ideal B, p.IsPrime ∧ p ≤ RingHom.ker e ∧ p ≠ ⊥ ∧ algebraMap O B π ∉ p

theorem AuxNs450.aux_decl_415 {T K : Type} [CommRing T] [Field K] (f : T →+* K) (hf : Function.Injective f) (p : Ideal T)
    [p.IsPrime] : ∃ V : ValuationSubring K, ∀ t, f t ∈ V ∧ (f t ∈ V.nonunits ↔ t ∈ p) := by
  have u : ∀ s : p.primeCompl, IsUnit (f s) := fun s =>
    (((map_ne_zero_iff f hf).2 fun e : s.1 = 0 => s.2 (e ▸ p.zero_mem))).isUnit
  obtain ⟨V, h, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime p) u)
  refine ⟨V, fun t => IsLocalization.lift_eq (S := Localization.AtPrime p) u t ▸ ⟨h _, ?_⟩⟩
  exact ((V.coe_mem_nonunits_iff (a := ⟨_, h _⟩)).trans (isUnit_map_iff (RingHom.codRestrict _ V.toSubring h) _).not).trans
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ p t).not.trans not_not)

theorem AuxNs450.both (hS : AuxStruct70) (hL : AuxNs2638) (hC : AuxNs423) : auxDef_13546 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ,
    AuxStruct46 O d B θ → (∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) →
      ∃ (P : aux_sym_9762 aux_sym_7787 K) (π : B →+* Q), ∀ b : B, P.aux_decl_218 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧
        residue Q (π b) = e b) ∧ ∀ e : ring K (B : Set K₀) Q →+* ResidueField Q,
      (∀ (a : Q) ha, e ⟨algebraMap aux_sym_7787 K a, ha⟩ = residue Q a) → ∀ x, e x ≠ 0 → ∃ W : ValuationSubring K,
        (∀ a, algebraMap aux_sym_7787 K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧ x.1 ∉ W.nonunits ∧
          ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap aux_sym_7787 K a ∉ W.nonunits := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  obtain ⟨rank, ch⟩ := hC F K₀ hK K X d hadj hx hd O Q ι hO hQ hι
  have := (AuxNs875 F O hO).1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  replace ch := fun e k => ch B θ S e k ϖ hϖ
  let φ := algebraMap K₀ K
  let c := algebraMap aux_sym_7787 K
  let _ : Algebra O Q := ι.toAlgebra
  let μ : B ⊗[O] Q →ₐ[O] K := Algebra.TensorProduct.productMap
    { φ.comp B.val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
  have h_step_47665 : ∀ (b : B) (a : Q), μ (b ⊗ₜ a) = φ b * c a := fun _ _ => rfl
  have h_step_6124 : Function.Injective μ := ((TensorProduct.comm O Q B).toEquiv.injective_comp μ).1 (AuxNs3908.inj
    (μ.toLinearMap ∘ₗ (TensorProduct.comm O Q B).toLinearMap).toAddMonoidHom _ (fun b : B => φ b)
    (fun a b => (h_step_47665 b a).trans (mul_comm _ _)) (fun a h => Subtype.ext h) fun k e h =>
      (aux_lem_24122 hS F K₀ hK K X d hadj hx hd).2.2 k (fun l => e l) ((LinearIndependent.iff_fractionRing O F).1
        (h.map' B.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))))
  have aux_sym_8973 : Function.Injective ι := fun a b e => Subtype.ext ((algebraMap F aux_sym_7787).injective (by rw [← hι, ← hι, e]))
  have : IsTorsionFree O Q := isTorsionFree_iff_algebraMap_injective.2 aux_sym_8973
  have aux_sym_8248 : ∀ a : O, φ (algebraMap O B a) = c (ι a) := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans
    ((IsScalarTower.algebraMap_apply F aux_sym_7787 K a).trans (congrArg c (hι a).symm))
  have down : ∀ (ε : B ⊗[O] Q →+* ResidueField Q) (p : Ideal B), p.IsPrime → (∀ b ∈ p, ε (b ⊗ₜ 1) = 0) →
      ∃ (V : ValuationSubring K) (q : Ideal Q), q.IsPrime ∧ (∀ t, μ t ∈ V.nonunits → ε t = 0) ∧
        (∀ b : B, φ b ∈ V ∧ (φ b ∈ V.nonunits ↔ b ∈ p)) ∧ ∀ a : Q, c a ∈ V ∧ (c a ∈ V.nonunits ↔ a ∈ q) := by
    intro ε p _ h
    have := RingHom.ker_isPrime ε
    obtain ⟨q, aux_sym_1323, _, aux_sym_1492⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := (RingHom.ker ε).under B)
      (RingHom.ker ε) h
    obtain ⟨V, hV⟩ := AuxNs450.aux_decl_415 μ.toRingHom h_step_6124 q
    exact ⟨V, q.comap (Algebra.TensorProduct.includeRight (R := O)), inferInstance, fun t k => aux_sym_1323 ((hV t).2.1 k),
      fun b => by simpa [h_step_47665, Ideal.mem_of_liesOver q p] using hV (b ⊗ₜ 1), fun a => by simpa [h_step_47665] using hV (1 ⊗ₜ a)⟩
  refine ⟨fun e he => ?_, fun e he x hx => ?_⟩
  · obtain ⟨-, p, p1, p2, aux_sym_838, aux_sym_2364⟩ := ch e he
    let ε := Algebra.TensorProduct.productMap ({ e with commutes' := he } : B →ₐ[O] ResidueField Q)
      (IsScalarTower.toAlgHom O Q _)
    have h_step_18912 : ∀ b a, ε (b ⊗ₜ a) = e b * residue Q a := fun _ _ => rfl
    obtain ⟨V, q, aux_sym_1323, v1, v2, v3⟩ := down ε.toRingHom p p1 fun b k => (h_step_18912 b 1).trans (mul_eq_zero_of_left (p2 k) _)
    obtain rfl := (rank q aux_sym_1323).resolve_right fun k => aux_sym_2364 ((v2 _).2.1 (aux_sym_8248 ϖ ▸ (v3 _).2.2 (k.ge
      (Q.coe_mem_nonunits_iff.1 (hι ϖ ▸ (alg_hom_iff_of_scheme_lem_2 hQ).2 (O.coe_mem_nonunits_iff.2 hϖ.not_isUnit))))))
    let P : aux_sym_9762 aux_sym_7787 K := ⟨V, fun a => (Q.mem_or_inv_mem a).elim (fun k => (v3 ⟨a, k⟩).1) fun k => by_contra fun n =>
      n (inv_eq_zero.1 (congrArg Subtype.val (Ideal.mem_bot.1 ((v3 ⟨_, k⟩).2.1 ((map_inv₀ c a).symm ▸
        V.inv_mem_nonunits_iff.2 (.inr n) :)))) ▸ (v3 0).1), fun k => aux_sym_838 (eq_bot_iff.2 fun b l => Subtype.ext
          ((map_eq_zero φ).1 ((V.mem_nonunits_iff_or.1 ((v2 b).2.2 l)).resolve_right fun n => n (k.ge trivial))))⟩
    have g : ∀ b : B, P.aux_decl_218 0 (φ b) := fun b => (hL.aux_sym_1768 ..).1 (v2 b).1
    have s := fun b => (aux_sym_6020 hL ..).1 (P.aux_sym_1310 hL.aux_sym_7926 (g b))
    have m : ∀ b : B, P.val (φ b) ∈ Q := fun b => by_contra fun n => by
      have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
      have k := aux_lem_2140 (P.alg_hom_fld_13 (P.val (φ b))⁻¹) (s b)
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ fun e => n (by rw [e]; exact zero_mem Q), map_one, mul_comm] at k
      have : ε _ = 0 := v1 (b ⊗ₜ ⟨_, Q.nonunits_subset n'⟩ - 1) (by rwa [map_sub, map_one])
      simp [h_step_18912, (residue_eq_zero_iff _).2 ((Q.coe_mem_nonunits_iff (a := ⟨_, Q.nonunits_subset n'⟩)).1 n')] at this
    have k := P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926
    refine ⟨P, ⟨⟨⟨fun b => ⟨_, m b⟩, Subtype.ext (by simpa using k 1)⟩, fun a b => Subtype.ext (by
      simpa using P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (g a) (g b))⟩, Subtype.ext (by simpa using k 0),
      fun a b => Subtype.ext (by simpa using P.aux_lem_530 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (g a) (g b))⟩,
      fun b => ⟨g b, rfl, ?_⟩⟩
    have : ε _ = 0 := v1 (b ⊗ₜ 1 - 1 ⊗ₜ ⟨_, m b⟩) (by simpa [h_step_47665] using s b)
    rw [map_sub, h_step_18912, h_step_18912, map_one, map_one, mul_one, one_mul, sub_eq_zero] at this
    exact this.symm
  have m : ∀ τ, μ τ ∈ ring K (B : Set K₀) Q := fun τ => by
    induction τ with
    | tmul b a => exact mul_mem (Subring.subset_closure (.inl ⟨_, b.2, rfl⟩)) (Subring.subset_closure (.inr ⟨_, a.2, rfl⟩))
    | add a b k l => exact map_add μ a b ▸ add_mem k l
  have m' : ring K (B : Set K₀) Q ≤ μ.toRingHom.range := Subring.closure_le.2 (Set.union_subset
    (fun _ ⟨b, k, e⟩ => ⟨⟨b, k⟩ ⊗ₜ 1, e ▸ by simpa using h_step_47665 ⟨b, k⟩ 1⟩)
    fun _ ⟨a, k, e⟩ => ⟨1 ⊗ₜ ⟨a, k⟩, e ▸ by simpa using h_step_47665 1 ⟨a, k⟩⟩)
  let ε := e.comp (μ.toRingHom.codRestrict _ m)
  have h_step_19960 : ∀ a : Q, ε (1 ⊗ₜ a) = residue Q a := fun a => (congrArg e (Subtype.ext (by simpa using h_step_47665 1 a))).trans
    (he a (Subring.subset_closure (.inr ⟨_, a.2, rfl⟩)))
  obtain ⟨⟨p, p1, p2, aux_sym_838⟩, -⟩ := ch (ε.comp Algebra.TensorProduct.includeLeftRingHom) fun a =>
    (congrArg ε (Algebra.TensorProduct.algebraMap_apply' a)).trans (h_step_19960 _)
  obtain ⟨V, q, aux_sym_1323, v1, v2, v3⟩ := down ε p p1 p2.le
  obtain rfl := (rank q aux_sym_1323).resolve_left fun k => hϖ.ne_zero (aux_sym_8973 ((Ideal.mem_bot.1 (k.le ((v3 _).2.1
    (aux_sym_8248 ϖ ▸ (v2 _).2.2 aux_sym_838)))).trans ι.map_zero.symm))
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := SetLike.exists_of_lt p2
  obtain ⟨τ, hτ⟩ := m' x.2
  refine ⟨V, fun a => ⟨fun k => by_contra fun n => ?_, fun k => (v3 ⟨a, k⟩).1⟩, fun b k => (v2 ⟨b, k⟩).1,
    fun k => hx ((congrArg e (Subtype.ext hτ.symm)).trans (v1 τ (hτ.symm ▸ k :))), b, b.2, fun a k l => aux_sym_6691 ((v2 b).2.1
      ((aux_sym_8780 l).2 ((v3 ⟨a, k⟩).2.2 ((residue_eq_zero_iff _).1 ?_))))⟩
  · have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
    have := aux_lem_2140 k ((v3 ⟨_, Q.nonunits_subset n'⟩).2.2 (Q.coe_mem_nonunits_iff.1 n'))
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => n (e ▸ zero_mem Q), map_one] at this
    exact aux_lem_24094 this
  · have := v1 (b ⊗ₜ 1 - 1 ⊗ₜ ⟨a, k⟩) (by simpa [h_step_47665] using l)
    rw [map_sub, h_step_19960, sub_eq_zero] at this
    exact this.symm.trans aux_sym_8407

theorem aux_lem_23738 (hC : AuxStruct70 → AuxNs423) : auxDef_13868 := by
  intro hS hL F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  exact (AuxNs450.both hS hL (hC hS) F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).1

theorem aux_lem_3808 (hC : AuxStruct70 → AuxNs423) : auxDef_3791 := by
  intro hS hL F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι B θ S
  refine (aux_sym_218 hS hL F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).imp_left fun k a h b c => ?_
  obtain ⟨κ, l, e, e1, e2⟩ := k a h b c
  exact ⟨κ, l, ⟨e, e1, e2⟩, (AuxNs450.both hS hL (hC hS) F K₀ hK K X d hadj hx hd O Q ι hO hQ hι B θ S).2 e e1 _ e2⟩

end aux_sym_5167.AuxNs6225.AuxNs99
