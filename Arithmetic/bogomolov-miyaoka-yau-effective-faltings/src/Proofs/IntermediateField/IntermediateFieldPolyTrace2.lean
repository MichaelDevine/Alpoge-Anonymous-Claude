import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_24244 : AuxNs5005 := by
  intro cl va aux_sym_5955 re k K _ _ _ _ X s b hb z w hz φ hφ h0
  have := AuxNs699.fld_2218 (k := k) K
  have : CharZero k⟮X.x⟯ := algebraRat.charZero _
  obtain ⟨-, _, -, fin, -⟩ := va.aux_sym_3699 k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  have hP : {y : aux_sym_9762 k K | ∃ j, ¬y.aux_decl_218 0 (z j)}.Finite := by
    rw [Set.setOf_exists]
    refine Set.finite_iUnion fun j => ?_
    by_cases h : z j = 0
    · simp [h, aux_sym_9762.aux_decl_218]
    · exact (cl.fld_2726 k K _ h).subset fun y hy e => hy (.inr e.ge)
  let T : Finset k := hP.toFinset.image fun y => y.val X.x
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (y : aux_sym_9762 k K) j, y.aux_decl_218 (-N) (z j) := by
    obtain ⟨N, hN⟩ := ((hP.prod (Set.finite_univ (α := Fin 2))).image fun t => (t.1.aux_sym_61 (z t.2)).natAbs).bddAbove
    refine ⟨N, fun y j => ?_⟩
    by_cases h : y.aux_decl_218 0 (z j)
    · exact y.aux_lem_27824 (by omega) h
    · have : (y.aux_sym_61 (z j)).natAbs ≤ N := hN ⟨(y, j), ⟨⟨j, h⟩, trivial⟩, rfl⟩
      exact .inr (by omega)
  let m : K := (∏ c ∈ T, (X.x - algebraMap k K c)) ^ N
  have hm (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) (U : Finset k) :=
    AuxNs346.aux_decl_100 cl U fun c _ => AuxNs346.aux_sym_60 cl ⟨hy, rfl⟩ (.const cl c)
  have off (y : aux_sym_9762 k K) (h : y.val X.x ∉ T) (j) : y.aux_decl_218 0 (z j) :=
    by_contra fun h' => h (Finset.mem_image.mpr ⟨y, hP.mem_toFinset.mpr ⟨j, h'⟩, rfl⟩)
  have reg (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) (j) : AuxNs346 y (z j * m) (y.val (z j * m)) := by
    refine ⟨?_, rfl⟩
    by_cases h : y.val X.x ∈ T
    · have := y.aux_sym_1014 cl.aux_sym_7194 (cl.aux_sym_7926 k K y _ hy) (hm y hy (T.erase (y.val X.x))).1
      rw [Finset.mul_prod_erase T (fun c => X.x - algebraMap k K c) h] at this
      simpa using y.aux_sym_1014 cl.aux_sym_7194 (hN y j) (aux_lem_32906 cl this N)
    · exact (AuxNs346.mul cl ⟨off y h j, rfl⟩ ((hm y hy T).pow cl N)).1
  have mon (a a' : ℕ) : Algebra.trace k⟮X.x⟯ K (φ * aux_sym_310 X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) = 0 := by
    have h1 (y : aux_sym_9762 k K) (hy : y.aux_decl_218 0 X.x) :=
      (AuxNs346.mul cl ⟨r1 y hy, rfl⟩ (((reg y hy 0).pow cl a).mul cl ((reg y hy 1).pow cl a'))).1
    rw [← (va.aux_sym_8915 k K X _ h1).1, Polynomial.eq_zero_of_infinite_isRoot (aux_sym_79 X _), map_zero]
    refine (((Set.infinite_range_of_injective (Nat.cast_injective (R := k))).diff (Set.finite_range b)).diff
      T.finite_toSet).mono ?_
    rintro _ ⟨⟨⟨n, rfl⟩, n1⟩, aux_sym_6544⟩
    have h2 : ∑ y ∈ (fin n).toFinset, y.val φ * y.val (z 0) ^ a * y.val (z 1) ^ a' = 0 :=
      (finsum_mem_eq_finite_toFinset_sum _ (fin n)).symm.trans (h0 (n, a, a') n1)
    refine (aux_sym_5955 k K X s b hb _ h1 n n1).trans ((finsum_mem_eq_finite_toFinset_sum _ (fin n)).trans ?_)
    rw [← mul_zero ((∏ i, (n - b i)) ^ w * ((∏ c ∈ T, ((n : k) - c)) ^ N) ^ (a + a')), ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hx := AuxNs346.aux_sym_4252 cl ((fin _).mem_toFinset.mp hy)
    have h3 (j) := AuxNs346.mul cl ⟨off y (hx.2 ▸ aux_sym_6544) j, rfl⟩ ((hm y hx.1 T).pow cl N)
    rw [((AuxNs346.mul cl ⟨(r2 y hx.1 (hx.2 ▸ n1)).1, rfl⟩ ((hx.aux_sym_310 cl b).pow cl w)).mul cl
      (((h3 0).pow cl a).mul cl ((h3 1).pow cl a'))).2, hx.2]
    ring
  have ne (c) : X.x - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (alg_hom_ne_lem_3 X c)
  have m0 : m ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun c _ => ne c)
  have m1 : m ∈ k⟮X.x⟯ := pow_mem (prod_mem fun c _ => sub_mem (mem_adjoin_simple_self k X.x) (k⟮X.x⟯.algebraMap_mem c)) N
  have top (f : K) : f ∈ adjoin k⟮X.x⟯ {z 0 * m, z 1 * m} := by
    have : adjoin k (Set.range z) ≤ (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).restrictScalars k := by
      refine adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => ?_)
      rw [← mul_div_cancel_right₀ (z j) m0]
      refine (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).div_mem (subset_adjoin _ _ ?_)
        ((adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).algebraMap_mem ⟨m, m1⟩)
      fin_cases j <;> simp
    exact this (hz ▸ IntermediateField.mem_top)
  have : φ * aux_sym_310 X b ^ w = 0 := (traceForm_nondegenerate k⟮X.x⟯ K).1 _ fun f => by
    have h1 : f ∈ Subalgebra.toSubmodule (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).toSubalgebra := top f
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span] at h1
    refine (Submodule.span_le (p := LinearMap.ker (Algebra.traceForm k⟮X.x⟯ K (φ * aux_sym_310 X b ^ w)))).mpr ?_ h1
    intro g hg
    obtain ⟨a, a', rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hg
    exact mon a a'
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ne _))

end aux_sym_5167.AuxNs6225.AuxStruct29
