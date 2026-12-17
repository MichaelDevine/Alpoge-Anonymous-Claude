import Mathlib
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.Polynomial.PolyMatrixSubmodule2
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep
import Proofs.Polynomial.PolyMatrixDetEqZero
import Proofs.Weierstrass.WeierstrassPolyMatrixEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4934

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

def linIndepComplexDef_11 (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem complex_iff_lem_79 (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with h_step_38171
  have h_step_50922 : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, aux_sym_6589, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp aux_sym_6589
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set aux_sym_4588 := linIndepComplexDef_11 L N hN
  have h_step_8232 : L.lattice ≤ S := le_sup_left
  have h_step_43860 : S ≤ aux_sym_4588.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [aux_sym_4588, linIndepComplexDef_11]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [aux_sym_4588, linIndepComplexDef_11]
      field_simp
      linear_combination h
  let aux_sym_1749 := Submodule.basisOfPidOfLE h_step_43860 aux_sym_4588.latticeBasis
  have aux_sym_3593 : Module.finrank ℤ S = aux_sym_1749.1 := by
    rw [Module.finrank_eq_card_basis aux_sym_1749.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis aux_sym_1749.2
  have h_step_22545 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono h_step_43860
    rwa [PeriodPair.finrank_lattice] at this
  have h_step_34679 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono h_step_8232
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : aux_sym_1749.1 = 2 := by omega
  let aux_sym_6691 : Module.Basis (Fin 2) ℤ S := aux_sym_1749.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((aux_sym_6691.repr s 0 : ℤ) : ℂ) * (aux_sym_6691 0 : ℂ) + ((aux_sym_6691.repr s 1 : ℤ) : ℂ) * (aux_sym_6691 1 : ℂ) := by
    intro s
    have e := aux_sym_6691.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have h_step_26873 : ⊤ ≤ Submodule.span ℝ (Set.range ![(aux_sym_6691 0 : ℂ), (aux_sym_6691 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(aux_sym_6691 0 : ℂ), (aux_sym_6691 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (h_step_8232 L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (h_step_8232 L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(aux_sym_6691 0 : ℂ), (aux_sym_6691 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_step_26873 (by simp)
  refine ⟨⟨(aux_sym_6691 0 : ℂ), (aux_sym_6691 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← h_step_50922]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (aux_sym_6691 0).2) (S.smul_mem n (aux_sym_6691 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨aux_sym_6691.repr ⟨z, hz⟩ 0, aux_sym_6691.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem eq_of_complex_lem_570 (l : ℂ) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (T : (aux_sym_7379 l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : AuxNs420 l, Λ.N = N ∧ Λ.aux_sym_3081 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, h_step_42627, h_step_23254⟩ := aux_sym_8266.aux_sym_6392.aux_lem_24018 l h_step_17229 aux_sym_2961
  obtain ⟨aux_sym_1264, aux_sym_5181, hsurj⟩ := aux_sym_8266.aux_sym_6392.AuxNs5462.complex_iff_lem_27 l L1 h_step_23254
  obtain ⟨z0, h_step_18726⟩ := hsurj T
  have h_step_12591 : ∀ k : ℤ, weierstrassComplexDef_20 L1 (aux_decl_67 l) (aux_sym_7379 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (aux_sym_8266.aux_sym_6392.AuxNs5462.auxDef_6574 l L1 aux_sym_1264) k z0
    rw [zsmul_eq_mul] at this
    rw [← h_step_18726]
    exact this
  have h_step_43267 : ∀ k : ℕ, weierstrassComplexDef_20 L1 (aux_decl_67 l) (aux_sym_7379 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := h_step_12591 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have h_step_55697 : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← aux_sym_5181, h_step_43267, ← hT, addOrderOf_nsmul_eq_zero]
  have h_step_26621 : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk h_step_49685
    rw [← aux_sym_5181, h_step_43267] at h_step_49685
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h_step_49685)
  obtain ⟨L', hL'⟩ := complex_iff_lem_79 L1 z0 N (by omega) h_step_55697
  obtain ⟨L2, h_step_52500, h_step_22113⟩ := aux_sym_8266.aux_sym_6392.aux_lem_9459 L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [h_step_52500]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have h_step_5657 : weierstrassComplexDef_26 L1 L2 (aux_decl_67 l) (aux_sym_7379 l) = AddSubgroup.zmultiples T := by
    rw [aux_sym_8266.aux_sym_6392.AuxNs5462.eq_of_complex_lem_51 l L1 L2 aux_sym_1264]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = weierstrassComplexDef_20 L1 (aux_decl_67 l) (aux_sym_7379 l) z
      rw [e1, aux_sym_1264, (aux_sym_5181 _).2 hk, zero_add, h_step_12591]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, h_step_12591 k⟩
  obtain ⟨_, _, h_step_12704, h_step_30477, h_step_26202⟩ := aux_sym_8266.aux_sym_6392.aux_lem_23957
  have aux_sym_6395 : M.det.natAbs = N := by
    rw [← h_step_30477 l L1 L2 M h_step_23254 h0 h1, h_step_5657, aux_sym_61, Nat.card_zmultiples, hT]
  have hprim := h_step_26202 L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk h_step_49685 => aux_sym_6395 ▸ h_step_26621 k hk h_step_49685⟩
  refine ⟨⟨L1, L2, M, h_step_42627, h_step_22113, h0, h1, hprim, h_step_23254⟩, aux_sym_6395, ?_⟩
  show aux_sym_1134 (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (aux_decl_67 l) = _
  rw [if_neg (by decide), h_step_12704 l L1 L2 h_step_23254 hle, h_step_5657]

end

end aux_sym_8266.aux_sym_6392.AuxNs4934
