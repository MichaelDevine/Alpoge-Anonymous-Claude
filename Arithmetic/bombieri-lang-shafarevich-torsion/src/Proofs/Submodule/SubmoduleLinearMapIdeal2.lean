module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

private def idealDef_90 (A L : Type) [CommRing A] [Field L] [Algebra A L] (z : L) :
    Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A L z) (LinearMap.range (Algebra.linearMap A L))

private theorem alg_hom_iff_lem_21 {A L : Type} [CommRing A] [Field L] [Algebra A L] {z : L}
    {r : A} : r ∈ idealDef_90 A L z ↔ ∃ w, algebraMap A L r * z = algebraMap A L w := by
  simp [idealDef_90, Algebra.smul_def, eq_comm]

theorem aux_lem_20113 : auxDef_1376 := by
  intro h_step_26873 R K _ _ _ g F k _ ρ L _ _ _ z hz
  set J := idealDef_90 ρ.Red L z
  have aux_sym_8200 : ∀ i E, ρ.red (F.den i) * ρ.red (F.minor E) ∈ J.radical := by
    intro i E
    by_cases hE : ρ.red (F.minor E) = 0
    · simp [hE]
    obtain ⟨n, w, hw⟩ := hz i E hE
    exact ⟨n, alg_hom_iff_lem_21.2 ⟨w, by simpa [map_pow] using hw⟩⟩
  have hden : ∀ i, ∃ N, ρ.red (F.den i) ^ N ∈ J := by
    intro i
    obtain ⟨m, hm⟩ := h_step_26873 R K g F i
    have hmul : ∀ x ∈ Ideal.span (Set.range F.minor), ρ.red (F.den i) * ρ.red x ∈ J.radical := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨E, rfl⟩ := hx
        exact aux_sym_8200 i E
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
      | smul a x _ hx =>
        simpa [mul_left_comm] using J.radical.mul_mem_left (ρ.red a) hx
    have key := hmul _ hm
    rw [map_pow, ← pow_succ'] at key
    obtain ⟨N, hN⟩ := key
    exact ⟨(m + 1) * N, by rwa [pow_mul]⟩
  obtain ⟨u, v, aux_sym_6589, rfl⟩ := IsFractionRing.div_surjective (A := ρ.Red) z
  have aux_sym_10642 : v ≠ 0 := nonZeroDivisors.ne_zero aux_sym_6589
  have h_step_14786 : algebraMap ρ.Red L v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors aux_sym_6589
  obtain ⟨c, rfl⟩ : v ∣ u := by
    refine ρ.aux_sym_871 u v aux_sym_10642 fun i => ?_
    obtain ⟨N, hN⟩ := hden i
    obtain ⟨w, hw⟩ := alg_hom_iff_lem_21.1 hN
    refine ⟨N, w, IsFractionRing.injective ρ.Red L ?_⟩
    rw [map_mul, map_mul, ← hw]
    field_simp
  exact ⟨c, by rw [map_mul]; field_simp⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
