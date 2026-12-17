import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

theorem prod_of_card_multiset_lem {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, aux_sym_4240 T (f x) D B) (hn : s.card ≤ n) : aux_sym_4240 T (s.map f).prod (n * D) (B ^ n) := by
  refine aux_sym_4240.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (aux_sym_4240.aux_sym_62 : aux_sym_4240 T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem aux_lem_10816 (h3 : aux_sym_5587) (h4 : aux_sym_9345) : auxDef_11107 := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (AuxNs187 T) L := aux_lem_24799
  have hi : IsIntegral (AuxNs187 T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, aux_sym_9551, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (AuxNs187 T) u).map (algebraMap (AuxNs187 T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have aux_sym_6279 : P.natDegree = aux_sym_377 T u := by rw [hP, natDegree_map]; rfl
  have aux_sym_8100 : P.roots.card ≤ aux_sym_377 T u := aux_sym_6279 ▸ card_roots' P
  have h_step_39805 : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have aux_sym_9599 : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, aux_sym_4240 T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := AuxNs187 T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.aux_decl_416 g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, aux_sym_4240 T (P.derivative.eval x) (aux_sym_377 T u * D) ((2 * B) ^ aux_sym_377 T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact prod_of_card_multiset_lem h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).aux_sym_60 (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans aux_sym_8100)
  have h_step_14960 : aux_sym_3635 T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, aux_sym_4240 T (s.map P.derivative.eval).prod (aux_sym_377 T u ^ 2 * D) ((2 * B) ^ aux_sym_377 T u ^ 2) := by
    intro s hs
    have := prod_of_card_multiset_lem (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans aux_sym_8100)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : aux_sym_1037 T (resultant p p.derivative (aux_sym_377 T u) (aux_sym_377 T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (aux_sym_377 T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, aux_sym_6279] at this
    rw [← resultant_map_map, ← derivative_map, aux_sym_9551, ← hP, this]
  refine ⟨h_step_14960 ▸ hd u aux_sym_9599, resultant p p.derivative (aux_sym_377 T u) (aux_sym_377 T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact h_step_39805.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aux_sym_8037 (AuxNs187 T) (aux_sym_2301 T) _) (hm _ le_rfl)
    rwa [← aux_injective_lem_138 hT.1 (e.trans hΔ.symm)]
  · rw [h_step_14960]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) aux_sym_9599).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (aux_injective_lem_138 hT.1) (hq.trans aux_sym_9551.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ aux_sym_377 T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end aux_sym_9078.aux_sym_3096
