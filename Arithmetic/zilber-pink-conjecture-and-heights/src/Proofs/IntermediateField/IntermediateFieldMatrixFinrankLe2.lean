import Proofs.Matrix.MatrixComplexFinsetEq
import Proofs.Matrix.MatrixSubmoduleIdealEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_3096 (AuxNs187)

theorem aux_lem_550 {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem ring_hom_complex_eq_lem_23 (aut : F.auxDef_11238) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem aux_eq_lem_9924 (t0 : complexSumDef_75) {M l : ℕ} (aux_sym_7933 : 0 < l) (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) {a b : AuxStruct24 g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : aux_decl_215 l c₀ τ a = aux_decl_215 l c₀ τ b := by
  rw [aux_decl_215, aux_decl_215, aux_eq_lem_8768, aux_eq_lem_8768, aux_eq_lem_14968 t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem aux_eq_lem_9779 {l : ℕ} (n : ℤ) : aux_sym_10798 (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [aux_sym_10798, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev AuxStruct54 (g M l : ℕ) := Fin (8 * M ^ 2) × (aux_sym_6975 g × aux_sym_6975 g → Fin (32 * l ^ 2))
def aux_sym_8248 {M l : ℕ} (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) (d : AuxStruct54 g M l) (a : AuxStruct24 g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * aux_decl_215 l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem eq_of_ring_hom_complex_lem_52 (aux_sym_6922 : auxDef_5028) (t0 : complexSumDef_75) {M l : ℕ} (lv : AuxNs34 g M) (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g}
    (h : τ ∈ aux_sym_5808 g) (n0 : aux_sym_9136 M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (aux_sym_177 M c₀ τ c) = aux_sym_177 M c₀ τ c) : ∃ d : AuxStruct54 g M l, ∀ a, σ (aux_decl_215 l c₀ τ a) = aux_sym_8248 c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have aux_sym_9482 : 0 < 8 * M ^ 2 := by positivity
  have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := aux_sym_6922 g M lv σ c₀ τ h τ h n0 z r
  have aux_sym_7014 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (aux_lem_30912 aux_sym_9482).pow_eq_one
  replace hk := hk l _ aux_sym_1102 dvd_rfl
  generalize u _ = A at hk
  have aux_sym_3389 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k aux_sym_9482⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (aux_sym_3389 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, aux_sym_8248, ← pow_eq_pow_mod k aux_sym_7014]
  refine congrArg _ (aux_eq_lem_9924 t0 aux_sym_7933 _ _ (aux_lem_30385 (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (aux_sym_3389 _)]
  exact Int.dvd_self_sub_emod

theorem aux_lem_12162 (aux_sym_6922 : auxDef_5028) (aut : F.auxDef_11238) (t0 : complexSumDef_75) : auxDef_13858 := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + (8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G aux_sym_1403 aux_sym_5471 aux_sym_7933 ⟨⟨s1, s2, n1, aux_sym_6544, aux_sym_3994, aux_sym_538⟩, aux_sym_638, aux_sym_4960⟩
  have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨aux_sym_1102.ne'⟩
  have pr := aux_lem_30912 aux_sym_1102
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [aux_sym_638, aux_sym_638, aux_eq_lem_9779, aux_eq_lem_9779, zpow_natCast, e])⟩)
  have f2 : ∀ (U : AuxStruct24 g → L) τ, (∀ a, G.j (U a) = aux_decl_215 l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    aux_sym_6397.aux_lem_13734 U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact aux_eq_lem_9924 t0 aux_sym_7933 _ _ fun i => ⟨b i, by simp⟩)
  have aux_sym_2616 := ((f1.union (f2 _ _ fun a => (aux_sym_4960 a).1)).union (f2 _ _ fun a => (aux_sym_4960 a).2)).to_subtype
  let E := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (AuxNs187 T) := by
    rw [IntermediateField.adjoin_adjoin_left, AuxStruct27.K, ← Set.union_assoc, ← Set.union_assoc]
  have aux_sym_6275 : FiniteDimensional (AuxNs187 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have aux_sym_7216 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := aux_lem_550 (D := Fin (32 * l ^ 2) × AuxStruct54 g M l × AuxStruct54 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = aux_sym_8248 c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = aux_sym_8248 c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 t0 lv aux_sym_7933 s1 n1 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 t0 lv aux_sym_7933 s2 aux_sym_6544 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, aux_sym_638, aux_eq_lem_9779, map_zpow₀, e],
        fun a h => by rw [hs, (aux_sym_4960 a).1, hd], fun a h => by rw [hs, (aux_sym_4960 a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (AuxNs187 T) E K, (Module.finrank_mul_finrank (AuxNs187 T) E K).ge.trans ?_⟩
  have aux_sym_8407 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have aux_sym_6691 : Fintype.card (AuxStruct54 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left aux_sym_8407 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (aux_sym_1403.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul aux_sym_8407 (Nat.mul_le_mul aux_sym_6691 aux_sym_6691)))

end aux_sym_9078.AuxNs2418
