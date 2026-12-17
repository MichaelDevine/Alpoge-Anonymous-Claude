import Proofs.Derivation.DerivationLaurentFinrankEq

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module WithZero DerivationLaurentNs5
open scoped Classical LaurentSeries

namespace DerivationLaurentNs
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L}

theorem aux_lem_8118 (h : AuxStruct115) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q) (ht : ν.AuxNs627) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (aux_sym_5952 : AuxNs562 (Q i) (aux_sym_2999 (Q i) f) J) {d : Derivation K L L} {C : aux_sym_4569 K L} (hd : d ≠ 0)
    (hC : AuxNs5102 d C) {n : ℕ} (hn : 2 * aux_sym_2928 K L ≤ n + 1) {φ : L} (hφ : φ ∈ aux_sym_2217 C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, aux_sym_838, aux_sym_2364, -⟩ := h.fld_699 K L W hW f m Q ν ht i
  have aux_sym_1305 := aux_ne_zero_lem_975 hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.aux_sym_6215 i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, aux_sym_1305] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have aux_sym_7014 : (ν.aux_sym_6215 i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have aux_sym_6809 : z ∈ aux_sym_2217 (C + aux_sym_3308 K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine aux_mem_lem_1376 hφ ((aux_iff_lem_1617 (inv_ne_zero aux_sym_1305)).2 ?_)
    rw [← aux_lem_28156 (inv_ne_zero aux_sym_1305) aux_sym_1305, inv_mul_cancel₀ aux_sym_1305, alg_hom_iff_lem_55.2 ⟨1, map_one _⟩]
  have aux_sym_1531 : ∀ P, auxDef_12769 ν i P → (C + aux_sym_3308 K (d f)) P = 0 := fun P hP => by
    have := (ne_zero_of_derivation_lem_38 hd P (aux_sym_2364 P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, aux_eq_lem_1001, aux_sym_360.aux_sym_61, aux_sym_360.aux_sym_61, this, neg_add_cancel]
  have c := h.fld_1731 K L W hW f m Q ν ht i _ z aux_sym_6809 aux_sym_7014 aux_sym_1531
  rw [map_add, aux_lem_19154, (hC.aux_decl_273 hd).aux_sym_377.1] at c
  have r : ∀ P, auxDef_12769 ν i P → P.1 z ≤ exp 0 := fun P hP => aux_sym_1531 P hP ▸ exp_iff_lem_10.1 aux_sym_6809 P
  obtain ⟨c1, c2⟩ := h.fld_2747 K L W hW f m Q ν ht i J aux_sym_5952 z
    ((aux_sym_838 z).2 ⟨((ν.aux_sym_6215 i).1.V.valuation_le_one_iff z).1 aux_sym_7014.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, aux_sym_360.aux_eq_lem_12141 _ ((ν.aux_sym_6215 i).1.aux_iff_lem_786.2 aux_sym_7014), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := this
  have aux_sym_3336 : 0 ≤ j := by
    by_contra t
    rw [(((h.fld_1796 K L _ _).2 J aux_sym_5952 z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at aux_sym_4350
    simp at aux_sym_4350
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, coeff_eq_of_laurent_alg_hom_lem, coeff_eq_of_laurent_alg_hom_lem, map_mul, map_mul, Int.toNat_of_nonneg aux_sym_3336]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans aux_sym_4350) _

end DerivationLaurentNs

theorem aux_lem_24369 (h : AuxStruct115) : AuxNs4949.AuxNs157 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J aux_sym_5952 k hk
  rcases k with _ | n
  · refine ⟨1, exp_iff_lem_10.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := aux_lem_1681 (k := K) (F := L)
  obtain ⟨d, d1⟩ := derivation_eq_lem_39 t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := exists_of_derivation_lem_6 hd
  obtain ⟨a, a1, a2⟩ := h.fld_2895 K (aux_sym_2217 C) W n (aux_decl_138 J (d f) C n) (fun j => aux_decl_138 J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((DerivationLaurentNs.aux_lem_8118 h hW ν ht i aux_sym_5952 hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := h.fld_237 K L _ _ J aux_sym_5952 d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, coeff_eq_lem_92, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have aux_sym_2634 : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [aux_sym_619]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem aux_sym_7014 (exp_iff_lem_10.2 fun P => (alg_hom_le_lem_19 P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : aux_sym_4569 K L) ≤ _) P
  · have := aux_sym_619 (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, laurent_alg_hom_lem_5, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, laurent_alg_hom_lem_5, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.fld_1796 K L _ _).2 J aux_sym_5952 z).1 _).1 (by simpa using exp_iff_lem_10.1 aux_sym_7014 (Q i)) l t]
      exact W.zero_mem
    · have := aux_sym_2634 ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end aux_sym_5167.AuxNs99.AuxNs4949
