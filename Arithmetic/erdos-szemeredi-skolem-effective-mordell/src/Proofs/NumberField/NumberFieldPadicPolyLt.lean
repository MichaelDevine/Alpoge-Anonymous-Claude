import Proofs.NumberField.NumberFieldPadicFinrankNonempty

namespace AuxNs372.AuxNs4347

open NumberField AuxNs1944
variable {K : AuxStruct297} [NumberField K]

theorem norm_lt_lem_30 {c : aux_sym_4014} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : AuxNs5604 K | ∃ E : AuxNs79 w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 aux_sym_4014, (x : aux_sym_4014) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := aux_lem_5192 (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.aux_iff_lem_249, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← AuxNs5077.norm_lem_9,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 aux_sym_4014) aux_sym_4014), ← eq_intCast (algebraMap ℤ (𝓞 aux_sym_4014)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (AuxNs5077.aux_sym_3266 E.e d)

theorem aux_ne_lem_100 (z : aux_sym_4014) : {w : AuxNs5604 K | ∃ g, auxDef_11916 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : aux_sym_4014 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite aux_sym_4014).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    norm_lt_lem_30 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : aux_sym_4014 →+* aux_sym_4014).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (AuxNs5077.norm_le_lem_314 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : aux_sym_4014 →+* aux_sym_4014).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem aux_lem_20938 {N : Subgroup (AuxNs181 K)} (ho : subgroupFinsetDef_9 N) :
    {w : AuxNs5604 K | ∃ g, auxDef_11916 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => aux_ne_lem_100 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end AuxNs372.AuxNs4347
