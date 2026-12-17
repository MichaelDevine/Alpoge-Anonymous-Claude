import Proofs.Derivation.DerivationAlgHom2
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEqZero2

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4238
open AuxNs6291 AuxNs3716
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)
include L

theorem aux_le_lem_9854 {E E' : AuxNs84 k K} (h : ∀ P, E P ≤ E' P) : aux_sym_2217 k E ≤ aux_sym_2217 k E' := by
  intro f hf
  rw [L.aux_sym_3971 k K] at hf ⊢
  exact fun P => aux_lem_27824 L (hf P) (by linarith [h P])

theorem finrank_le_lem_4 {E E' : AuxNs84 k K} (h : aux_sym_2217 k E ≤ aux_sym_2217 k E') :
    Module.finrank k (aux_sym_2217 k E) ≤ Module.finrank k (aux_sym_2217 k E') := by
  haveI := L.fld_1753 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem submodule_eq_lem_46 : aux_sym_2217 k (0 : AuxNs84 k K) = Submodule.span k {1} := by
  ext f
  rw [L.aux_sym_3971 k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.fld_1799 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using aux_sym_1816 L P c

theorem finrank_eq_lem_5 : Module.finrank k (aux_sym_2217 k (0 : AuxNs84 k K)) = 1 := by
  rw [submodule_eq_lem_46 L]; exact finrank_span_singleton one_ne_zero

theorem aux_lem_17868 : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : AuxNs699 k K).aux_sym_1031
  have aux_sym_6833 : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.aux_sym_4124 k K x aux_sym_6833
  exact ⟨⟨x, D, hD⟩⟩

theorem finrank_eq_lem_41 (X : Frame k K) : Module.finrank k (X.R 1 0) = aux_sym_2928 k K := by
  have h := L.aux_sym_3234 k K X X.K
  rw [sub_self, finrank_eq_lem_5 L, L.fld_1093 k K X] at h
  show Module.finrank k (aux_sym_2217 k ((1 : ℤ) • X.K + 0)) = aux_sym_2928 k K
  rw [one_smul, add_zero]
  omega

theorem aux_eq_lem_12198 (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.fld_949 k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨aux_sym_9368, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem aux_iff_lem_198 (P : aux_sym_9762 k K) :
    ∃ f : K, aux_sym_7568 k f ≤ aux_sym_2928 k K + 1 ∧ ∀ Q : aux_sym_9762 k K, Q.aux_decl_218 1 f ↔ Q = P := by
  obtain ⟨X⟩ := aux_lem_17868 (k := k) (K := K) L
  let E : AuxNs84 k K := Finsupp.single P ((aux_sym_2928 k K : ℤ) + 1)
  have aux_sym_8921 : E.aux_sym_377 = (aux_sym_2928 k K : ℤ) + 1 := by
    simp only [E, AuxNs84.aux_sym_377]; rw [Finsupp.sum_single_index rfl]
  have h_step_10213 := L.aux_sym_3234 k K X E
  rw [aux_sym_8921] at h_step_10213
  have hnot : ¬ aux_sym_2217 k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := finrank_le_lem_4 (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [submodule_eq_lem_46 (k := k) (K := K) L])
    rw [finrank_eq_lem_5 (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.aux_sym_61 h := by
    intro Q hQ
    have := (L.aux_sym_3971 k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 aux_sym_8602
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have h_step_52772 : P.aux_sym_61 h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.fld_1799 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [aux_eq_lem_3220 L]
    refine (aux_iff_lem_1273 L h (aux_sym_2928 k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [aux_sym_8921]; push_cast; exact le_refl _
  · rw [aux_iff_lem_627 L (inv_ne_zero aux_sym_8602), aux_eq_lem_15486 L aux_sym_8602]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem aux_le_lem_3135 (P : aux_sym_9762 k K) : ∃ u : K, aux_sym_7568 k u ≤ 2 * aux_sym_2928 k K + 1 ∧ P.aux_sym_61 u = 1 := by
  haveI : Infinite (aux_sym_9762 k K) := L.fld_2430 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : AuxNs84 k K := Finsupp.single Q (2 * (aux_sym_2928 k K : ℤ) + 1)
  let E : AuxNs84 k K := E' - Finsupp.single P 1
  have h_step_11403 : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have h_step_42209 : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have h_step_13311 : E'.aux_sym_377 = 2 * (aux_sym_2928 k K : ℤ) + 1 := by
    simp only [E', AuxNs84.aux_sym_377]; rw [Finsupp.sum_single_index rfl]
  have aux_sym_8921 : E.aux_sym_377 = 2 * (aux_sym_2928 k K : ℤ) := by
    simp only [E, AuxNs84.aux_sym_377]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.fld_2718 k K E P (by rw [aux_sym_8921])
  have hnot : ¬ aux_sym_2217 k E ≤ aux_sym_2217 k (E - Finsupp.single P 1) := by
    intro hle; have := finrank_le_lem_4 L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.aux_sym_61 u := by
    rcases (L.aux_sym_3971 k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [h_step_11403] at h; omega
  have h2 : P.aux_sym_61 u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.aux_sym_3971 k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, h_step_11403]; omega
    · have := (L.aux_sym_3971 k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (aux_iff_lem_1273 L u _).mpr ⟨E', ?_, ?_, aux_le_lem_9854 L h_step_42209 hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [h_step_13311]; push_cast; exact le_refl _

theorem aux_iff_lem_136 (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : aux_sym_9762 k K, ∃ u : K, P.aux_sym_61 u = 1 ∧ P.aux_decl_218 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : aux_sym_9762 k K) (u : K), P.aux_sym_61 u = 1 →
      (P.aux_decl_218 (-((w : ℤ) * X.K P)) φ ↔ P.aux_decl_218 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨aux_sym_574, h_step_32482⟩ := L.aux_sym_4124 k K u (alg_hom_ne_lem_9 L hu)
    have hsplit : X.D X.x = X.D u * aux_sym_574 X.x := by
      have h := L.fld_949 k K aux_sym_574 X.D u h_step_32482
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have aux_sym_8036 : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.fld_1197 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [aux_sym_9762.aux_decl_218]
    rw [aux_iff_lem_627 L h0, aux_iff_lem_627 L (div_ne_zero h0 (pow_ne_zero _ aux_sym_8036)),
      aux_eq_lem_10546 L h0 (pow_ne_zero _ aux_sym_8036), aux_lem_108 L aux_sym_8036, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ aux_sym_2217 k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.aux_sym_3971 k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.fld_1474 k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end aux_sym_5167.aux_sym_7037.AuxNs4238
