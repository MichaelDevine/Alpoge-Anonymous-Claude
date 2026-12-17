import Proofs.NumberField.NumberFieldPlaceValuation10

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
namespace AuxNs4876
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem mem_of_submodule_lem_22 (M0 M : Submodule (𝓞 E) K)
    (hfin : M0.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) (aux_sym_8036 : ¬ M ≤ M0) :
    ∃ m ∈ M, m ∉ M0 ∧ ∃ P : HeightOneSpectrum (𝓞 E), ∀ a ∈ P.asIdeal, a • m ∈ M0 := by
  obtain ⟨m0, h_step_3326, hm0⟩ := SetLike.not_le_iff_exists.mp aux_sym_8036
  set I : Ideal (𝓞 E) := M0.comap (LinearMap.toSpanSingleton (𝓞 E) K m0) with h_step_23368
  have hI : ∀ a, a ∈ I ↔ a • m0 ∈ M0 := fun a => by
    simp [h_step_23368, LinearMap.toSpanSingleton_apply]
  have h_step_24796 : I ≠ ⊤ := by
    intro h
    apply hm0
    have h1 : (1 : 𝓞 E) ∈ I := by rw [h]; exact Submodule.mem_top
    rwa [hI, one_smul] at h1
  have hk : ((M0.toAddSubgroup.relIndex M.toAddSubgroup : ℕ) : 𝓞 E) • m0 ∈ M0 := by
    have h1 : Nat.card (↥M ⧸ M0.comap M.subtype) •
        (Submodule.Quotient.mk ⟨m0, h_step_3326⟩ : ↥M ⧸ M0.comap M.subtype) = 0 := card_nsmul_eq_zero'
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
    rw [Nat.cast_smul_eq_nsmul]
    exact h1
  have h_step_29313 : I ≠ ⊥ := by
    intro h
    have h1 := (hI _).mpr hk
    rw [h, Ideal.mem_bot] at h1
    exact hfin (by exact_mod_cast h1)
  obtain ⟨P, h_step_2512, hIP⟩ := Ideal.exists_le_maximal I h_step_24796
  have hP0 : P ≠ ⊥ := fun h => h_step_29313 (le_bot_iff.mp (h ▸ hIP))
  obtain ⟨J, aux_sym_5952⟩ := Ideal.dvd_iff_le.mpr hIP
  have hJI : ¬ J ≤ I := by
    intro h_step_45966
    have hIJ : I ≤ J := by rw [aux_sym_5952]; exact Ideal.mul_le_inf.trans inf_le_right
    have h_step_33929 : J = I := le_antisymm h_step_45966 hIJ
    rw [h_step_33929] at aux_sym_5952
    have hI0 : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
    have h2 : I * P = I * 1 := by rw [mul_one, mul_comm]; exact aux_sym_5952.symm
    exact h_step_2512.ne_top (by rw [← Ideal.one_eq_top (R := 𝓞 E)]; exact mul_left_cancel₀ hI0 h2)
  obtain ⟨a, haJ, haI⟩ := SetLike.not_le_iff_exists.mp hJI
  refine ⟨a • m0, M.smul_mem a h_step_3326, fun h => haI ((hI a).mpr h), ⟨P, h_step_2512.isPrime, hP0⟩, ?_⟩
  intro b hb
  rw [smul_smul]
  apply (hI _).mp
  rw [aux_sym_5952]
  exact Ideal.mul_mem_mul hb haJ

theorem submodule_ideal_lem_2 (P : HeightOneSpectrum (𝓞 E)) (M0 : Submodule (𝓞 E) K) (m : K) (hm : m ∉ M0)
    (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    M0.toAddSubgroup.relIndex (M0 ⊔ Submodule.span (𝓞 E) {m}).toAddSubgroup =
      Ideal.absNorm P.asIdeal := by
  set aux_sym_1090 := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
  have hm1 : m ∈ aux_sym_1090 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)
  let f : 𝓞 E →ₗ[𝓞 E] ↥aux_sym_1090 ⧸ M0.comap aux_sym_1090.subtype :=
    (M0.comap aux_sym_1090.subtype).mkQ ∘ₗ LinearMap.toSpanSingleton (𝓞 E) aux_sym_1090 ⟨m, hm1⟩
  have hf : ∀ a, f a = 0 ↔ a • m ∈ M0 := by
    intro a; simp [f, Submodule.Quotient.mk_eq_zero]
  have aux_sym_5181 : LinearMap.ker f = P.asIdeal := by
    ext a
    rw [LinearMap.mem_ker, hf]
    constructor
    · intro ha
      by_contra hn
      obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hn
      apply hm
      have e : m = y • (a • m) + i • m := by rw [smul_smul, ← add_smul, hyi, one_smul]
      rw [e]; exact M0.add_mem (M0.smul_mem y ha) (hP i hi)
    · exact hP a
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨r, ?_⟩
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    convert M0.neg_mem hy using 1
    simp
  show Nat.card (↥aux_sym_1090 ⧸ M0.comap aux_sym_1090.subtype) = _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Submodule.quotEquivOfEq _ _ aux_sym_5181.symm).trans
    (f.quotKerEquivOfSurjective hsurj)).toEquiv).symm

theorem aux_ne_zero_lem_27 {n : ℕ} (s : Fin n → K) (M : Submodule (𝓞 E) K) (hfg : M.FG)
    (hMs : (M : Set K) ⊆ Submodule.span E (Set.range s)) :
    (Submodule.span (𝓞 E) (Set.range s)).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  obtain ⟨G, hG⟩ := hfg
  have h_step_36023 : ∀ g : G, ∃ e : Fin n → E, ∑ j, e j • s j = g := fun g =>
    (Submodule.mem_span_range_iff_exists_fun E).mp (hMs (hG ▸ Submodule.subset_span g.2))
  choose e he using h_step_36023
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 E))
    (Finset.univ : Finset (G × Fin n)) (fun q => e q.1 q.2)
  set d : 𝓞 E := (b : 𝓞 E) with hd
  have h_step_21523 : ∀ g ∈ G, d • g ∈ N := by
    intro g hg
    have aux_sym_1561 : g = ∑ j, e ⟨g, hg⟩ j • s j := (he ⟨g, hg⟩).symm
    rw [aux_sym_1561, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨a, ha⟩ := hb (⟨g, hg⟩, j) (Finset.mem_univ _)
    have e2 : d • (e ⟨g, hg⟩ j • s j) = a • s j := by
      rw [alg_hom_eq_lem_126, alg_hom_eq_lem_126, smul_smul, ← Algebra.smul_def]
      congr 1
      exact ha.symm
    rw [e2]
    exact N.smul_mem a (Submodule.subset_span ⟨j, rfl⟩)
  have h_step_53173 : ∀ x ∈ M, d • x ∈ N := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h_step_21523 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx
  have aux_sym_6653 : d ≠ 0 := nonZeroDivisors.ne_zero b.2
  set k : ℕ := Ideal.absNorm (Ideal.span {d}) with hk
  have aux_sym_6142 : k ≠ 0 := by
    rw [hk, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact aux_sym_6653
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {d}))
  have h_step_24474 : ∀ x ∈ M, (k : 𝓞 E) • x ∈ N := by
    intro x hx
    rw [hk, ← hc, mul_smul]
    exact N.smul_mem c (h_step_53173 x hx)
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.mpr ⟨G, hG⟩
  have : Module.Finite ℤ M := Module.Finite.trans (𝓞 E) M
  have h_step_30331 : Module.IsTorsion ℤ (↥M ⧸ N.comap M.subtype) := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast aux_sym_6142)⟩, ?_⟩
    show (k : ℤ) • (Submodule.Quotient.mk ⟨x, hx⟩ : ↥M ⧸ N.comap M.subtype) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    have h1 := h_step_24474 x hx
    rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul] at h1
    exact h1
  have := Module.finite_of_fg_torsion _ h_step_30331
  show Nat.card (↥M ⧸ N.comap M.subtype) ≠ 0
  exact Nat.card_ne_zero.mpr ⟨inferInstance, this⟩

end AuxNs4876
end aux_sym_5167.AuxNs6225.aux_sym_956
