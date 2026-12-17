module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq4
public import Proofs.Polynomial.PolyTraceRingHomEq2
public import Proofs.NumberField.NumberFieldPolyLocalization
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe18
public import Proofs.NumberField.NumberFieldPolyRingHom6

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : AuxNs3029 κ (AuxNs2579 F J)}
  {η : ∀ o, Frame (F o) (K o)}

open AuxNs2579


private theorem trace_alg_hom_eq_of_intermediate_field_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem aeval_eq_lem_131 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : AuxNs3029 κ k}
    (hL : L'.AuxNs1637 n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.aux_sym_271 x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.aux_sym_271 x₀ = algebraMap k K L'.fld_1836 * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem trace_aeval_of_poly_lem {k K : Type} [Field k] [Field K] [Algebra k K] {L' : AuxNs3029 κ k}
    {x₀ y₀ : K} (hL : L'.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m) (h : AuxNs2547 x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.aux_sym_271 x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((polyDef_28 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← aeval_eq_lem_131 hL x₀, ← h.trace_alg_hom_of_poly_lem hL.fld_362 hn hm hL.fld_672]
  exact trace_alg_hom_eq_of_intermediate_field_lem_2 (hL.aux_eq_lem_16309 x₀) _

private theorem eq_of_poly_lem_296 {k K : Type} [Field k] [Field K] [Algebra k K] {L' : AuxNs3029 κ k}
    {x₀ y₀ : K} (hL : L'.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m) (h : AuxNs2547 x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.aux_sym_271 x₀) :
    ζ.polyTraceDef (aevalAeval x₀ y₀ P) = (polyDef_28 n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.eq_of_poly_trace_lem (trace_aeval_of_poly_lem hL hn hm h P hζ)

private theorem trace_aeval_eq_lem_3 {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.AuxNs19 w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.polyTraceDef w) := by
  subst hζ
  exact hw.aux_sym_4869

private theorem aeval_lem_31 (o : Ω) (p : (AuxNs2579 F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.aux_sym_4650)).map (mapRingHom (aux_sym_42 o))) =
      aeval ((L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) (p.map (aux_sym_42 o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← AuxNs3029.eq_of_ring_hom_lem_328]
  rfl

private theorem aux_eq_lem_8992 (hn : 0 < n) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (L.ringHomDef_94 (aux_sym_42 o)).G)
    (hη : ∀ o, (η o).T = (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) {u : ∀ o, K o} (hu : u ∈ AuxNs1696 F J x y)
    (hreg : ∀ o, (η o).AuxNs19 (u o)) :
    ∃ q : (AuxNs2579 F J)[X], ∀ o, q.map (aux_sym_42 o) = (η o).polyTraceDef (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := aux_ne_zero_lem_630 hn hm (G := L.G) hL.fld_362 hxy hL.fld_672 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine aux_lem_5079 D ((polyDef_28 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (aux_sym_42 o))) = 0 := (hxy o).aeval_eq_zero
  have h_step_54591 := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (aux_sym_42 o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at h_step_54591
  rw [show C L.fld_1836 * (L.π - C L.b) = L.aux_sym_4650 from rfl, aeval_lem_31, sub_eq_zero] at h_step_54591
  have hmul : aeval ((η o).T) (D.map (aux_sym_42 o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (aux_sym_42 o))) := by
    have h2 := (hPQ o).2
    rw [aux_eq_lem_9822, aux_eq_lem_9822] at h2
    rw [hη o, ← h_step_54591, Polynomial.map_mul, map_mul, ← h2]
    ring
  have aux_sym_6778 := Frame.aeval_eq_of_poly_lem_8 (hreg o) (D.map (aux_sym_42 o))
  rw [hmul, eq_of_poly_lem_296 (hL.map (aux_sym_42 o)) hn hm (hxy o) _ (hη o)] at aux_sym_6778
  rw [mul_comm, ← aux_sym_6778, Polynomial.map_comp, ← eq_of_poly_ring_hom_lem_44 (aux_sym_42 o) hm hL.fld_362.aux_decl_332 hL.fld_672]
  simp [AuxNs3029.ringHomDef_94]

theorem coeff_mem_lem_50 (hn : 0 < n) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (L.ringHomDef_94 (aux_sym_42 o)).G)
    (hη : ∀ o, (η o).T = (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) {u : ∀ o, K o} (hu : u ∈ AuxNs1696 F J x y)
    (hreg : ∀ o, (η o).AuxNs19 (u o)) (i : ℕ) :
    (fun o => ((η o).polyTraceDef (u o)).coeff i) ∈ AuxNs2579 F J := by
  obtain ⟨q, hq⟩ := aux_eq_lem_8992 hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, aux_eq_lem_5229]
  exact (q.coeff i).2

private theorem aux_eq_lem_6499 (hn : 0 < n) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (L.ringHomDef_94 (aux_sym_42 o)).G)
    (hη : ∀ o, (η o).T = (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) (o : Ω) : (η o).aux_sym_327 = n * m := by
  rw [Frame.aux_sym_327, hη o]
  exact (hL.map (aux_sym_42 o)).finrank_eq_lem_55 hn hm (hxy o)

theorem aux_eq_lem_9160 (hn : 0 < n) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (L.ringHomDef_94 (aux_sym_42 o)).G)
    (hη : ∀ o, (η o).T = (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) {u : ∀ o, K o} (hu : u ∈ AuxNs1696 F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).AuxNs314 D (u o)) :
    ∃ χ : (AuxNs2579 F J)[X][Y], ∀ o, χ.map (mapRingHom (aux_sym_42 o)) = (η o).polyFinsetCoeffDef (u o) := by
  have aux_sym_8921 := aux_eq_lem_6499 hn hm hL hxy hη
  have hc := Frame.coeff_mem_of_number_field_lem η aux_sym_8921 (fun o => (hreg o).1) fun j _ i =>
    coeff_mem_lem_50 hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := poly_coeff_le_lem_73 (fun o => (η o).polyFinsetCoeffDef (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.poly_eq_lem_191, aux_sym_8921 o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).poly_coeff_le_lem_28 j).trans (by
      rw [aux_sym_8921 o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem aux_sym_1144 (c : κ) :
    (fun o => (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c) ∈ AuxNs1696 F J x y := by
  have h : (fun o => (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c) = fun o =>
      ringHomAlgHomDef_58 x y o (L.num c) / ringHomAlgHomDef_58 x y o (C (L.D.comp L.aux_sym_4650)) ^ L.wt c := by
    funext o
    rw [aux_eq_lem_9822, aux_eq_lem_9822, aeval_lem_31]
    rfl
  rw [h]
  exact AuxNs1696.aux_lem_535 (AuxNs1696.aux_lem_80 _) (pow_mem (AuxNs1696.aux_lem_80 _) _)

theorem prod_eq_lem_118 [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (hxy : ∀ o, AuxNs2547 (x o) (y o) (L.ringHomDef_94 (aux_sym_42 o)).G) (hD : ∀ o, (L.ringHomDef_94 (aux_sym_42 o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_271 (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).AuxNs314 D ((L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c)) :
    ∃ t : AuxNs1363 κ N (AuxNs2579 F J), ∀ o, (t.ringHomDef_94 (aux_sym_42 o)).AuxNs545 (L.ringHomDef_94 (aux_sym_42 o)) n m ∧
      (∀ c, (t.ringHomDef_94 (aux_sym_42 o)).χ c = (η o).polyFinsetCoeffDef ((L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c)) ∧
      ∀ γ, (t.ringHomDef_94 (aux_sym_42 o)).τ γ =
        (η o).polyTraceDef (∏ c, (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => aux_eq_lem_9160 hn hm hL hxy hη (aux_sym_1144 c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c ^ (γ c : ℕ)) ∈
      AuxNs1696 F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c) ^ (γ c : ℕ)) ∈
        AuxNs1696 F J x y := prod_mem fun c _ => pow_mem (aux_sym_1144 c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have aux_sym_8200 : ∀ (γ : κ → Fin N) o,
      (η o).AuxNs19 (∏ c, (L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => aux_eq_lem_8992 hn hm hL hxy hη (hmem γ) (aux_sym_8200 γ)
  have aux_sym_8921 := aux_eq_lem_6499 hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have h_step_16576 : ∀ c, AuxNs5820 (n * m) ((η o).polyFinsetCoeffDef ((L.ringHomDef_94 (aux_sym_42 o)).aux_sym_42 (x o) (y o) c)) := fun c =>
    of_poly_lem_180 (Frame.poly_lem_139 _) (by rw [Frame.poly_eq_lem_191, aux_sym_8921 o])
  refine (AuxNs1363.aux_iff_lem_2034 (hL.map (aux_sym_42 o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show AuxNs5820 _ ((χ c).map (mapRingHom (aux_sym_42 o)))
    rw [hχ c o]
    exact h_step_16576 c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (aux_sym_42 o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.aux_eq_zero_lem_331
  · show _ = aeval _ ((τ γ).map (aux_sym_42 o))
    rw [hτ γ o]
    exact trace_aeval_eq_lem_3 (hη o) (aux_sym_8200 γ o)

end aux_sym_5167.aux_sym_3096
