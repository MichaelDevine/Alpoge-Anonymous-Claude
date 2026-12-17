import Proofs.Derivation.DerivationLaurentFinrankEq

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module WithZero DerivationLaurentNs5
open scoped Classical LaurentSeries

theorem aux_lem_1033 (h : AuxStruct236) : AuxNs4949.aux_sym_72 := by
  intro K L _ _ _ _ _ _ x u J aux_sym_5952 d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.fld_1796 K L x u
  have hu := e1.2 ⟨J, aux_sym_5952⟩
  have e := fun z => (e2 J aux_sym_5952 z).1
  let T : aux_sym_2217 (k • aux_sym_283 x) →ₗ[K] (Fin k → K) := .pi fun i => aux_decl_138 J 1 _ (-i - 1)
  let S : aux_sym_2217 C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (aux_decl_138 J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, coeff_eq_lem_92]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, coeff_eq_lem_92, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : aux_sym_2217 (k • aux_sym_283 x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : aux_sym_2217 C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((aux_lem_621 hd hC hu φ 0).2 (by simpa using φ.2 x))
  have aux_sym_5336 : finrank K T.ker ≤ aux_sym_284 (0 : aux_sym_4569 K L) := finrank_le_lem _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using exp_iff_lem_10.1 z.2 P
  have aux_sym_5555 : finrank K S.ker ≤ aux_sym_284 (C - k • aux_sym_283 x) := finrank_le_lem _ fun φ hφ => exp_iff_lem_10.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (aux_lem_621 hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using exp_iff_lem_10.1 φ.2 P
  have c := hC.aux_decl_273 hd
  obtain ⟨z, hz⟩ := aux_lem_425 T S (fun z φ => by
    have := h.fld_1385 K L x u J aux_sym_5952 d C hd hC (z * φ) fun P ne => by
      simpa [ne] using exp_iff_lem_10.1 (aux_mem_lem_1376 z.2 φ.2) P
    rw [mul_div_assoc, map_mul, coeff_lem k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • aux_sym_283 x)
      have c2 := c.aux_sym_377.2
      have aux_sym_10146 : (k • aux_sym_283 x).degree = k := by simp
      rw [aux_eq_lem_10696] at aux_sym_5336
      rw [finrank_fin_fun]
      change _ ≤ aux_sym_284 (k • aux_sym_283 x) + aux_sym_284 C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end aux_sym_5167.AuxNs99.AuxNs4949
