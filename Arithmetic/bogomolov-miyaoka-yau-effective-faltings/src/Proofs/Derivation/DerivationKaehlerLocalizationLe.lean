import Proofs.General.AuxLemmas941

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma le_of_subalgebra_lem_3 (A : Subalgebra k K) (s : K) : A ≤ aux_decl_45 A s := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private lemma aux_mem_lem_1120 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ aux_decl_45 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private lemma aux_mem_lem_2236 {A : Subalgebra k K} {s x : K} (hs : s ∈ A) {e f : ℕ}
    (hef : e ≤ f) (h : s ^ e * x ∈ A) : s ^ f * x ∈ A := by
  have : s ^ f * x = s ^ (f - e) * (s ^ e * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hef]
  rw [this]
  exact A.mul_mem (A.pow_mem hs _) h

private lemma iff_of_subalgebra_lem_5 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) (x : K) :
    x ∈ aux_decl_45 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact A.one_mem⟩
      · exact ⟨0, by rwa [pow_zero, one_mul]⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      rw [mul_add]
      exact A.add_mem (aux_mem_lem_2236 hs (by omega) he) (aux_mem_lem_2236 hs (by omega) hf)
    | mul x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      have : s ^ (e + f) * (x * y) = (s ^ e * x) * (s ^ f * y) := by ring
      rw [this]
      exact A.mul_mem he hf
  · rintro ⟨e, he⟩
    have : x = (s ^ e * x) * s⁻¹ ^ e := by
      rw [inv_pow, mul_comm (s ^ e) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero e h0), mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ (le_of_subalgebra_lem_3 A s he) (Subalgebra.pow_mem _ (aux_mem_lem_1120 A s) _)

private lemma aux_lem_17422 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0)
    [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (aux_decl_45 A s) := by
  let _ : Algebra A (aux_decl_45 A s) := (Subalgebra.inclusion (le_of_subalgebra_lem_3 A s)).toRingHom.toAlgebra
  have : IsScalarTower k A (aux_decl_45 A s) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (⟨s, hs⟩ : A) (aux_decl_45 A s) := by
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · refine IsUnit.of_mul_eq_one ⟨s⁻¹, aux_mem_lem_1120 A s⟩ ?_
      apply Subtype.ext
      change s * s⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := (iff_of_subalgebra_lem_5 hs h0 x).1 hx
      refine ⟨e, ⟨s ^ e * x, he⟩, ?_⟩
      apply Subtype.ext
      change x * s ^ e = s ^ e * x
      ring
    · intro a b hab
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, one_mul]
      exact Subtype.ext (congrArg Subtype.val hab :)
  have : Algebra.FormallySmooth A (aux_decl_45 A s) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (⟨s, hs⟩ : A))
  exact Algebra.FormallySmooth.comp k A (aux_decl_45 A s)

private lemma kaehler_sum_eq_of_subalgebra_lem_2 {A : Subalgebra k K} {s : K} (hs : s ∈ A) {n : ℕ}
    {z : Fin n → K}
    (hA : ∀ w ∈ A, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i))
    (w : K) (hw : w ∈ aux_decl_45 A s) : ∃ c : Fin n → K, (∀ i, c i ∈ aux_decl_45 A s) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · obtain ⟨c, hc, hD⟩ := hA s hs
      refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => ?_, ?_⟩
      · exact Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.pow_mem _ (aux_mem_lem_1120 A s) _))
          (le_of_subalgebra_lem_3 A s (hc i))
      · rw [Derivation.leibniz_inv, hD, Finset.smul_sum]
        simp only [smul_smul]
    · obtain ⟨c, hc, hD⟩ := hA x hx
      exact ⟨c, fun i => le_of_subalgebra_lem_3 A s (hc i), hD⟩
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨c + c', fun i => Subalgebra.add_mem _ (hc i) (hc' i), ?_⟩
    rw [map_add, hD, hD', ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, add_smul]
  | mul x y hxm h_step_50446 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun i => x * c' i + y * c i, fun i => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' i)) (Subalgebra.mul_mem _ h_step_50446 (hc i)), ?_⟩
    rw [Derivation.leibniz, hD, hD', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

private lemma of_subalgebra_lem_30 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) {n d : ℕ}
    {y : Fin d → K} {z : Fin n → K} {a : Fin n → ℕ} (h : KaehlerFinsetSumStruct k y A z a) :
    KaehlerFinsetSumStruct k y (aux_decl_45 A s) z a where
  mem i := ⟨le_of_subalgebra_lem_3 A s (h.mem i).1, (h.mem i).2⟩
  span w hw := kaehler_sum_eq_of_subalgebra_lem_2 hs h.span w hw
  coprime i w hw hwz := by
    obtain ⟨e, he⟩ := (iff_of_subalgebra_lem_5 hs h0 w).1 hw
    obtain ⟨f, hf⟩ := (iff_of_subalgebra_lem_5 hs h0 _).1 hwz
    have h1 : s ^ (e + f) * w ∈ A := aux_mem_lem_2236 hs (by omega) he
    have h2 := aux_mem_lem_2236 hs (show f ≤ e + f by omega) hf
    have h3 := h.coprime i _ h1 (by
      have e1 : s ^ (e + f) * w * (∏ j ∈ Finset.univ.erase i, z j) / z i =
          s ^ (e + f) * ((w * ∏ j ∈ Finset.univ.erase i, z j) / z i) := by ring
      rw [e1]
      exact h2)
    exact (iff_of_subalgebra_lem_5 hs h0 _).2 ⟨e + f, by rwa [mul_div_assoc] at h3⟩
  monomial := by
    obtain ⟨l, hl, h1, h2, h3⟩ := h.monomial
    exact ⟨l, hl, fun j => le_of_subalgebra_lem_3 A s (h1 j), le_of_subalgebra_lem_3 A s h2, le_of_subalgebra_lem_3 A s h3⟩

theorem aux_lem_14925 : subalgebraDef_9 := by
  intro k K _ _ _ A s hs h0
  refine ⟨iff_of_subalgebra_lem_5 hs h0, fun hA => ?_, fun n d y z a h => of_subalgebra_lem_30 hs h0 h⟩
  have := hA
  exact aux_lem_17422 hs h0

end aux_sym_5167.aux_sym_7962.aux_sym_279
