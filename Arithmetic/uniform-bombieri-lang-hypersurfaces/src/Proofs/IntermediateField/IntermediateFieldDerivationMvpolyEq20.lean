import Proofs.IntermediateField.IntermediateFieldMatrixDetEq3
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203.AuxNs1424
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem aux_decl_33 [Algebra K K'] [aux_sym_9773 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ aux_sym_4713 W' a = ∑ i, aux_sym_4713 W (b.repr a i) • aux_sym_4713 W' (b i) := by
  have c := aux_sym_271 b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← sum_eq_lem_562 b li _ _ c, b.sum_repr]⟩
theorem aux_sym_79 [Algebra K K'] [aux_sym_9773 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (aux_sym_5292 W) (aux_sym_4713 W' ∘ b)) :
    finrank (aux_sym_5292 W) (aux_sym_5292 W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (aux_sym_5292 W) _ (aux_sym_4713 W' a) = aux_sym_4713 W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (aux_sym_5292 W) (aux_sym_5292 W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := aux_lem_27184 x
    rw [(aux_decl_33 b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = aux_sym_4713 W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (aux_sym_4713 W' a) i = aux_sym_4713 W (b.repr a i) := fun a h i => by
    rw [(aux_decl_33 b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (aux_mem_lem_1365 b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (aux_decl_33 b li (m i)).1 i, ?_⟩
  rw [sum_eq_lem_433 _ _ fun i _ => (aux_decl_33 b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← aux_eq_lem_8291 h (aux_mem_lem_1365 b li i), r _ (m i)]

theorem aux_sym_288 [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [aux_sym_9773 V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [aux_sym_9773 U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (aux_sym_5292 U) (aux_sym_4713 W ∘ b))
    (aux_sym_5436 : AlgebraicIndependent (aux_sym_5292 V) (aux_sym_4713 W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : aux_sym_4713 W (n.factorial : ℕ) ≠ 0) :
    ∃ D', aux_sym_2504 (k := aux_sym_5292 V) (aux_sym_4713 W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (aux_sym_4713 W a) = aux_sym_4713 W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ aux_sym_4713 W a ∈ adjoin (aux_sym_5292 V) (Set.range (aux_sym_4713 W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [aux_eq_lem_8291 x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [aux_eq_lem_8509]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [aux_eq_lem_9732 x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [aux_lem_12473]; exact zero_mem _⟩ }
  have aux_sym_1296 : ∀ j, z j ∈ W := fun j => aux_mem_lem_1476 (aux_sym_5436.linearIndependent.ne_zero j)
  have h_step_56103 : ∀ j, z j ∈ S := fun j => ⟨aux_sym_1296 j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨aux_lem_29707.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← alg_hom_eq_lem_127 (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have aux_sym_6936 : ∀ u ∈ S, aux_sym_4713 W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨aux_mem_lem_711 r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (aux_mem_lem_711 r) 2)) (h.2.1 i), by rw [aux_eq_lem_12961 r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (aux_sym_5292 V) (aux_sym_4713 W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (aux_sym_5292 V)).linearIndependent.map' (MvPolynomial.aeval (aux_sym_4713 W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 aux_sym_5436)
    convert this using 1
    funext m
    rw [Function.comp_apply, prod_eq_lem_56 _ _ fun j _ => pow_mem (aux_sym_1296 j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, aux_eq_lem_10324 (aux_sym_1296 _)]
  have aux_sym_6979 : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, aux_sym_4713 W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := aux_sym_168 _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [aux_eq_lem_8509]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (h_step_56103 j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, aux_sym_4713 W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := aux_sym_6979 P
    obtain ⟨q', u', h', r', x'⟩ := aux_sym_6979 Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (aux_sym_6936 _ h' r'), ?_, e.trans ?_⟩
    · rw [aux_eq_lem_8291 h.1 (aux_mem_lem_711 r'), aux_eq_lem_12961 r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have aux_sym_5059 : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((aux_lem_29707 (W' := W)).2 h) (aux_mem_lem_711 r)
    rw [e, mul_inv_cancel_right₀ (aux_ne_zero_lem_319 r)] at this
    rw [e]
    exact mul_mem (cS q (aux_lem_29707.1 this)) m
  have aux_sym_4428 : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := aux_sym_5059 _ ((aux_decl_33 b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (aux_mem_lem_1365 b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have aux_sym_10448 : ∀ i, ∀ a ∈ W, aux_sym_4713 W a = 0 → aux_sym_4713 W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := aux_sym_168 b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, aux_lem_12473]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [aux_iff_lem_1340 h, e, map_mul, map_mul, aux_eq_lem_4817 u, aux_eq_lem_4817 r', mul_one, mul_one] at r
    rw [aux_iff_lem_1340 (aux_sym_4428 i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (aux_sym_4428 i _ (mul_mem m.1 (aux_mem_lem_1476 u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (aux_sym_5292 V) (aux_sym_5292 W) (aux_sym_5292 W), ∀ a ∈ W, D' (aux_sym_4713 W a) = aux_sym_4713 W (D i a) := fun i => by
    obtain ⟨T, t⟩ := aux_decl_209 (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (aux_sym_4428 i) (aux_sym_10448 i)
    replace t : ∀ a ∈ W, T (aux_sym_4713 W a) = aux_sym_4713 W (D i a) := t
    have t1 : ∀ (c : aux_sym_5292 V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := aux_lem_27184 c
      obtain ⟨x, hx, rfl⟩ := aux_lem_27184 x
      rw [← aux_eq_lem_14947 hc hx, t _ (smul_mem' hc hx), t _ hx, ← aux_eq_lem_14947 hc (aux_sym_4428 i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := aux_lem_27184 x
      obtain ⟨y, hy, rfl⟩ := aux_lem_27184 y
      rw [← aux_eq_lem_8291 hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, aux_eq_lem_9732 (mul_mem hx (aux_sym_4428 i y hy)) (mul_mem hy (aux_sym_4428 i x hx)),
        aux_eq_lem_8291 hx (aux_sym_4428 i y hy), aux_eq_lem_8291 hy (aux_sym_4428 i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (aux_sym_5292 V) (Set.range (aux_sym_4713 W ∘ z))) (Set.range (aux_sym_4713 W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := aux_lem_27184 x
    rw [(aux_decl_33 b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, alg_hom_eq_lem_127]
    exact Submodule.smul_mem _ (⟨_, (aux_sym_5059 _ ((aux_decl_33 b li h).1 j)).2.2⟩ : adjoin (aux_sym_5292 V) (Set.range (aux_sym_4713 W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (aux_sym_5292 V) (Set.range (aux_sym_4713 W ∘ z))) (aux_sym_5292 W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, aux_sym_5436, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨aux_sym_4428 i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (aux_sym_1296 j), du]
    split_ifs
    exacts [aux_eq_lem_8509, aux_lem_12473]
  · have e := Algebra.trace_algebraMap (S := aux_sym_5292 W) (1 : adjoin (aux_sym_5292 V) (Set.range (aux_sym_4713 W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (aux_sym_5292 W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [aux_eq_lem_12946, y, Nat.cast_mul, ← e', zero_mul]

theorem aux_lem_24298 [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] [Finite σ] (z : σ → K) : aux_sym_7723 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (aux_sym_7723.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end AuxNs5267.aux_sym_9203.AuxNs1424
namespace AuxNs5267.aux_sym_9203
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open AuxNs1424 Filter IntermediateField
theorem aux_sym_6815 : traceFinrankEventuallyDef 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => aux_sym_79 _ h, fun σ _ _ z D f => ?_⟩
  haveI := aux_lem_24298 (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.aux_sym_5818 K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    eventually_ne_zero_lem_12 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := exists_of_ring_hom_comap_lem_2 (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : aux_sym_9773 (W _ p) (W K p) := ⟨β, e⟩
  exact aux_sym_288 z D f.dual _ _ b h1 h2 h4 h5
end AuxNs5267.aux_sym_9203
